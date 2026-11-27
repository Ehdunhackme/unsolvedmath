# Compact search-certificate assembly

These are **verified supporting lemmas**, not additional counted site results. The helper replaces explicit case-by-case branch proofs with a list of certified child states and a Boolean coverage check. Missing child states must pass the actual branch check; no native generator is trusted.

`CompactBranches.lean` passed Lean in14.17seconds. Both new helper declarations use only `propext` and `Quot.sound`. `CompactSearch72.lean` then passed the complete real graph nonembedding regression in15.10seconds, with only the three permitted axioms. Logs, source hashes and exit codes are preserved alongside the sources.

The generated proof body for case72 shrank from11,758 to7,267bytes. An unverified conversion of the larger case56 shrank from104,273 to56,062bytes; that estimate is not a new validation claim. The frozen order10 submission was left unchanged. This helper is intended for larger future certificates that approach the site’s file-size limit.
