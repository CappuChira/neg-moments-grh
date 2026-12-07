#!/usr/bin/env python3
"""Author: Anon. Local source and kernel-dependency verification for MertensRH and Conjectures."""
from pathlib import Path
import json
import re
import sys

root = Path(__file__).resolve().parents[1]
core_files = sorted((root / "MertensRH").glob("*.lean")) + [root / "MertensRH.lean", root / "AxiomsAudit.lean"]
conjecture_files = sorted((root / "Conjectures").rglob("*.lean"))
neg_moment_files = sorted((root / "Conjectures" / "NegMoments").glob("*.lean"))

forbidden = [
    r"\bsorry\b",
    r"\badmit\b",
    r"\bnative_decide\b",
    r"\bFloat\b",
    r"\bunsafe\b",
    r"@\[implemented_by\b",
    r"set_option\s+backward\.",
    r"(?m)^\s*axiom\s",
    r"\bgrh_show_term\b",
]

issues = []
theorems = []
declaration_pattern = r"^(?:theorem|lemma)\s+([A-Za-z_][A-Za-z_0-9]*)"
helper_modules = {
    "ReciprocalSums": root / "MertensRH/ReciprocalSums.lean",
    "ExceptionalModuliDensity": root / "Conjectures/NegMoments/ExceptionalModuliDensity.lean",
    "ExceptionalModuli": root / "Conjectures/NegMoments/ExceptionalModuliSharpCount.lean",
}
expected_helpers = {"SingleModulusHybrid.q_div_primSet_le_odd_prime_product"}
for namespace, path in helper_modules.items():
    block = re.search(
        rf"^namespace {namespace}\n(.*?)^end {namespace}$",
        path.read_text(encoding="utf-8"), re.M | re.S,
    )
    if not block:
        issues.append(f"Missing helper namespace {namespace}")
        continue
    expected_helpers.update(
        f"{namespace}.{name}" for name in re.findall(declaration_pattern, block[1], re.M)
    )

core_line_counts = {}
for path in core_files:
    source = path.read_text(encoding="utf-8")
    rel = path.relative_to(root).as_posix()
    lines = len(source.splitlines())
    core_line_counts[rel] = lines
    if lines > 450:
        issues.append(f"Core file exceeds 450 lines: {rel} ({lines})")
    for option in ("autoImplicit", "relaxedAutoImplicit", "Elab.async"):
        if f"set_option {option} false" not in source:
            issues.append(f"Missing option {option}: {rel}")
    for pattern in forbidden:
        if re.search(pattern, source):
            issues.append(f"Forbidden pattern {pattern}: {rel}")
    core_source = re.sub(r"^namespace ReciprocalSums\n.*?^end ReciprocalSums$", "", source, flags=re.M | re.S)
    theorems += re.findall(declaration_pattern, core_source, re.M)

conjecture_line_counts = {}
for path in conjecture_files:
    source = path.read_text(encoding="utf-8")
    rel = path.relative_to(root).as_posix()
    conjecture_line_counts[rel] = len(source.splitlines())
    for pattern in forbidden:
        if re.search(pattern, source):
            issues.append(f"Forbidden pattern {pattern}: {rel}")

audit_src = (root / "AxiomsAudit.lean").read_text(encoding="utf-8")
audit_mertens = re.findall(r"^#print axioms MertensRH\.([A-Za-z_][A-Za-z_0-9]*)", audit_src, re.M)
if sorted(theorems) != sorted(audit_mertens):
    issues.append(
        f"MertensRH theorem inventory differs from AxiomsAudit: "
        f"missing={sorted(set(theorems) - set(audit_mertens))}, "
        f"extra={sorted(set(audit_mertens) - set(theorems))}"
    )

expected_neg_targets = sorted(p.stem for p in neg_moment_files)
audit_neg_targets = sorted(
    re.findall(r"^#print axioms Conjectures\.NegMoments\.([A-Za-z_][A-Za-z_0-9]*)", audit_src, re.M)
)
if expected_neg_targets != audit_neg_targets:
    issues.append(
        f"Conjectures.NegMoments inventory differs from AxiomsAudit: "
        f"missing={sorted(set(expected_neg_targets) - set(audit_neg_targets))}, "
        f"extra={sorted(set(audit_neg_targets) - set(expected_neg_targets))}"
    )

log = (root / "reports/build.log").read_text(encoding="utf-8")
if re.search(r"\berror:", log, re.I):
    issues.append("Build log contains an error")
core_warnings = [
    line for line in log.splitlines()
    if re.search(
        r"(?:warning:\s*(?:MertensRH/|MertensRH\.lean|AxiomsAudit\.lean)|"
        r"^(?:MertensRH/.*?|MertensRH\.lean|AxiomsAudit\.lean):\d+:\d+: warning:)",
        line,
    )
]
if core_warnings:
    issues.append(f"Build log contains MertensRH/AxiomsAudit warnings: {core_warnings[:5]}")
if "Build completed successfully" not in log:
    issues.append("No successful build completion in log")

allowed = {"propext", "Classical.choice", "Quot.sound"}

mertens_outputs = re.findall(
    r"'MertensRH\.([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
    log,
)
seen_mertens = {}
for name, dependencies in mertens_outputs:
    deps = sorted(x.strip() for x in dependencies.split(",") if x.strip())
    if set(deps) - allowed:
        issues.append(f"Unapproved dependency in MertensRH.{name}: {deps}")
    seen_mertens[name] = deps
if set(seen_mertens) != set(theorems):
    issues.append(f"Missing or extra printed MertensRH dependencies: {sorted(set(theorems) ^ set(seen_mertens))}")

neg_outputs = re.findall(
    r"'Conjectures\.NegMoments\.([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
    log,
)
seen_neg = {}
for name, dependencies in neg_outputs:
    deps = sorted(x.strip() for x in dependencies.split(",") if x.strip())
    if set(deps) - allowed:
        issues.append(f"Unapproved dependency in Conjectures.NegMoments.{name}: {deps}")
    seen_neg[name] = deps
if set(seen_neg) != set(expected_neg_targets):
    issues.append(
        f"Missing or extra printed Conjectures.NegMoments dependencies: "
        f"{sorted(set(expected_neg_targets) ^ set(seen_neg))}"
    )

known_names = {f"MertensRH.{name}" for name in theorems}
known_names.update(f"Conjectures.NegMoments.{name}" for name in expected_neg_targets)
audit_helpers = re.findall(r"^#print axioms (\S+)$", audit_src, re.M)
audit_helpers = [name for name in audit_helpers if name not in known_names]
if sorted(audit_helpers) != sorted(expected_helpers):
    issues.append(f"Helper source and axioms-audit inventories differ: {sorted(set(audit_helpers) ^ expected_helpers)}")
seen_helpers = {}
for name, dependencies in re.findall(
    r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log
):
    if name in known_names:
        continue
    deps = sorted(x.strip() for x in dependencies.split(",") if x.strip())
    if set(deps) - allowed:
        issues.append(f"Unapproved dependency in {name}: {deps}")
    seen_helpers[name] = deps
if set(seen_helpers) != expected_helpers:
    issues.append(f"Missing or extra printed helper dependencies: {sorted(set(seen_helpers) ^ expected_helpers)}")

result = {
    "status": "PASS" if not issues else "FAIL",
    "mertensrh_file_count": len(core_files),
    "mertensrh_theorem_count": len(theorems),
    "mertensrh_max_file_lines": max(core_line_counts.values()),
    "conjectures_file_count": len(conjecture_files),
    "conjectures_neg_moments_targets": len(expected_neg_targets),
    "conjectures_total_lines": sum(conjecture_line_counts.values()),
    "total_lean_file_count": len(core_files) + len(conjecture_files),
    "total_audited_theorems": len(seen_mertens) + len(seen_neg) + len(seen_helpers),
    "errors": 0 if not re.search(r"\berror:", log, re.I) else "present",
    "mertensrh_warnings": len(core_warnings),
    "forbidden_source_patterns": "none" if not any("Forbidden pattern" in x for x in issues) else "present",
    "allowed_axioms": sorted(allowed),
    "axioms_by_mertensrh_theorem": seen_mertens,
    "axioms_by_conjectures_target": seen_neg,
    "axioms_by_helper": seen_helpers,
    "core_line_counts": core_line_counts,
    "conjecture_line_counts": conjecture_line_counts,
    "issues": issues,
}
(root / "reports/audit.json").write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
summary_skip = {"axioms_by_mertensrh_theorem", "axioms_by_conjectures_target", "axioms_by_helper", "core_line_counts", "conjecture_line_counts"}
print(json.dumps({k: v for k, v in result.items() if k not in summary_skip}, ensure_ascii=False, indent=2))
sys.exit(bool(issues))
