# Finite theta-sum independent check

This is **native evidence only**, not a Lean-verified result and not counted toward the ten.

The independent GMP implementation checked all 9,148 primes with `3119 < p < 100000` in 301.25 seconds. Every value satisfies the proposed bound `S(p) > 3p`; the smallest margin is 105. Values and witnesses are in `theta-native-range.json`. The cyclic parity-correlation identity comes from [Steve Digital’s reduction PR7053](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/7053); this script independently computes its arithmetic.

Our direct balanced recursive Lean packing pilot did not finish the single case `p = 99991` within its 45-second experiment limit. It is preserved as an explicitly unverified prototype. The other team lead is pursuing a compressed arithmetic validator; our checks were shared through the site’s team notes.

To replay the native scan on Linux with Python and the existing GMP shared library, run `python3 theta-native-range.py`. No package download or extra Lean environment is needed.
