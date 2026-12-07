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
core_line_counts = {}
for path in core_files:
    source = path.read_text()
    rel = str(path.relative_to(root))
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
    theorems += re.findall(r"^(?:theorem|lemma)\s+([A-Za-z_][A-Za-z_0-9]*)", source, re.M)

conjecture_line_counts = {}
for path in conjecture_files:
    source = path.read_text()
    rel = str(path.relative_to(root))
    conjecture_line_counts[rel] = len(source.splitlines())
    for pattern in forbidden:
        if re.search(pattern, source):
            issues.append(f"Forbidden pattern {pattern}: {rel}")

audit_src = (root / "AxiomsAudit.lean").read_text()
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

log = (root / "reports/build.log").read_text()
if re.search(r"\berror:", log, re.I):
    issues.append("Build log contains an error")
core_warnings = [
    line for line in log.splitlines()
    if re.search(r"warning:\s*(?:MertensRH/|MertensRH\.lean|AxiomsAudit\.lean)", line)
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

result = {
    "status": "PASS" if not issues else "FAIL",
    "mertensrh_file_count": len(core_files),
    "mertensrh_theorem_count": len(theorems),
    "mertensrh_max_file_lines": max(core_line_counts.values()),
    "conjectures_file_count": len(conjecture_files),
    "conjectures_neg_moments_targets": len(expected_neg_targets),
    "conjectures_total_lines": sum(conjecture_line_counts.values()),
    "total_lean_file_count": len(core_files) + len(conjecture_files),
    "total_audited_theorems": len(seen_mertens) + len(seen_neg),
    "errors": 0 if not re.search(r"\berror:", log, re.I) else "present",
    "mertensrh_warnings": len(core_warnings),
    "forbidden_source_patterns": "none" if not any("Forbidden pattern" in x for x in issues) else "present",
    "allowed_axioms": sorted(allowed),
    "axioms_by_mertensrh_theorem": seen_mertens,
    "axioms_by_conjectures_target": seen_neg,
    "core_line_counts": core_line_counts,
    "conjecture_line_counts": conjecture_line_counts,
    "issues": issues,
}
(root / "reports/audit.json").write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n")
summary_skip = {"axioms_by_mertensrh_theorem", "axioms_by_conjectures_target", "core_line_counts", "conjecture_line_counts"}
print(json.dumps({k: v for k, v in result.items() if k not in summary_skip}, ensure_ascii=False, indent=2))
sys.exit(bool(issues))
