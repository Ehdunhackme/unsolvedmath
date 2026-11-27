# Closed H1 standalone audit

The complete standalone audit passed Lean 4.33.1 in **658.27 seconds**, with no remaining finite-certificate assumptions. Its final theorem has only `propext`, `Classical.choice`, and `Quot.sound` as axioms. The successful output and source-correspondence check are retained here.

The theorem uses an exact copy of the published H1 definition. The official submission imports the original reduction instead; that final official import audit is still required before this project adds the component to its count. The submission passes official lint and is 455,567 bytes after LF normalization, with SHA256 `1633b2f040cc1603991facfafa03b526037ff7279b4040a706ce63b6fb06411d`.

The audit closes 1,310 shared permutations, 35 representative K4 counts, 2,093 deletion-cover cases, and the placement coverage for both hosts. These establish the common eight-vertex graph's edge bound; they do not solve the full original Erdős1182 problem.

The first independent candidate was published in commit `d034a655846e7e0e27e52f1bd4de07f60ecfa3dc` at 2026-11-27 20:14:12 UTC. A later independent submission, [PR12188 by dasante78](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/12188), was created at 21:12:18 UTC and reports a successful local official check. We have not independently verified that claim or copied its proof. No first-solver claim is made.
