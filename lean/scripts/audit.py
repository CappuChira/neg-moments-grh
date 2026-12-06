#!/usr/bin/env python3
"""Author: Anon. Local source and kernel-dependency verification."""
from pathlib import Path
import json
import re
import sys

root = Path(__file__).resolve().parents[1]
files = sorted((root / "MertensRH").glob("*.lean")) + [root / "MertensRH.lean", root / "AxiomsAudit.lean"]
forbidden = [r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b", r"\bFloat\b", r"\bunsafe\b",
             r"@\[implemented_by\b", r"set_option\s+backward\.", r"(?m)^\s*axiom\s"]
issues = []
theorems = []
line_counts = {}
for path in files:
    source = path.read_text()
    line_counts[str(path.relative_to(root))] = len(source.splitlines())
    if len(source.splitlines()) > 450:
        issues.append(f"File exceeds 450 lines: {path.name}")
    for option in ("autoImplicit", "relaxedAutoImplicit", "Elab.async"):
        if f"set_option {option} false" not in source:
            issues.append(f"Missing option {option}: {path.name}")
    for pattern in forbidden:
        if re.search(pattern, source):
            issues.append(f"Forbidden pattern {pattern}: {path.name}")
    theorems += re.findall(r"^(?:theorem|lemma)\s+([A-Za-z_][A-Za-z_0-9]*)", source, re.M)
audit_names = re.findall(r"^#print axioms MertensRH\.([A-Za-z_][A-Za-z_0-9]*)", (root / "AxiomsAudit.lean").read_text(), re.M)
if sorted(theorems) != sorted(audit_names):
    issues.append("Theorem inventory differs from standalone audit inventory")
log = (root / "reports/build.log").read_text()
if re.search(r"\b(?:warning|error):", log, re.I):
    issues.append("Build log contains an error or warning")
if "Build completed successfully" not in log:
    issues.append("No successful build completion in log")
outputs = re.findall(r"'MertensRH\.([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log)
allowed = {"propext", "Classical.choice", "Quot.sound"}
seen = {}
for name, dependencies in outputs:
    deps = sorted(x.strip() for x in dependencies.split(",") if x.strip())
    if set(deps) - allowed:
        issues.append(f"Unapproved dependency: {name}: {deps}")
    seen[name] = deps
if set(seen) != set(theorems):
    issues.append(f"Missing or extra printed dependencies: {sorted(set(theorems) ^ set(seen))}")
result = {"status": "PASS" if not issues else "FAIL", "theorem_count": len(theorems),
          "lean_file_count": len(files), "maximum_file_lines": max(line_counts.values()),
          "errors": 0 if not re.search(r"\berror:", log, re.I) else "present",
          "warnings": 0 if not re.search(r"\bwarning:", log, re.I) else "present",
          "forbidden_source_patterns": "none" if not any("Forbidden pattern" in x for x in issues) else "present",
          "allowed_axioms": sorted(allowed), "axioms_by_theorem": seen,
          "line_counts": line_counts, "issues": issues}
(root / "reports/audit.json").write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n")
print(json.dumps({k: v for k, v in result.items() if k not in ("axioms_by_theorem", "line_counts")}, ensure_ascii=False, indent=2))
sys.exit(bool(issues))
