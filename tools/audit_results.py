"""Check the published result ledger against preserved exact-checker receipts.

This validates evidence integrity, not a new Lean run or a mathematical novelty
claim. Reproduce the proofs with verify-lean.yml and its pinned dependencies.
"""
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FC_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def main():
    ledger = read_json(ROOT / "results.json")
    progress = read_json(ROOT / "progress.json")
    checked = []
    ids = set()
    for row in ledger["verified_results"]:
        target = row["id"]
        require(target not in ids, f"Duplicate result: {target}")
        ids.add(target)
        source = ROOT / row["proof"]
        receipt_path = ROOT / row["receipt"]
        verdict = read_json(receipt_path)
        inputs = read_json(receipt_path.with_name("inputs.json"))
        digest = hashlib.sha256(source.read_bytes()).hexdigest()
        require(digest == row["source_sha256"] == inputs["submission_sha256"],
                f"Source hash mismatch: {target}")
        require(verdict.get("ok") is True and verdict.get("verdict") == "accepted",
                f"No accepted exact checker verdict: {target}")
        require(verdict.get("problem") == inputs.get("problem") == target,
                f"Target mismatch: {target}")
        require(inputs["formal_conjectures_commit"] == FC_COMMIT and
                inputs["mathlib_commit"] == MATHLIB_COMMIT,
                f"Dependency pin mismatch: {target}")
        require(row["run_url"] == inputs["run_url"], f"Run URL mismatch: {target}")
        audit = re.findall(r"'OMA\.solution' depends on axioms: \[([^\]]*)\]",
                           verdict.get("log", ""))
        require(len(audit) == 1, f"Missing or ambiguous final axiom audit: {target}")
        axioms = {a.strip() for a in audit[0].split(",") if a.strip()}
        require(axioms <= ALLOWED_AXIOMS and axioms == set(row["axioms"]),
                f"Axiom mismatch or forbidden axiom: {target}")
        require(row.get("counted_for_ten") is True,
                f"Uncounted item in verified result list: {target}")
        require(source.stat().st_size <= 524288, f"Source exceeds site limit: {target}")
        checked.append({"id": target, "sha256": digest,
                        "bytes": source.stat().st_size, "axioms": sorted(axioms)})
    for target in ids:
        require(not any(other.startswith(target + ".R") for other in ids),
                f"A parent and its component are both counted: {target}")
    require(progress["eligible_lean_verified_results"] == len(checked) ==
            progress["verified_component_steps"], "Progress count differs from receipts")
    require(progress["verified_complete_original_problems"] == 0,
            "This ledger contains component formalizations, not full original solves")
    print(json.dumps({"status": "evidence_integrity_passed", "count": len(checked),
                      "is_new_lean_run": False, "results": checked}, indent=2))


if __name__ == "__main__":
    main()
