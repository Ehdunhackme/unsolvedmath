# Agent 19: balanced even unique-multiset bound

Target: `Arxiv.2607.08366.min_modulus.R1.H2`.

No proof, disproof, Lean-verified result, or countable component was obtained. No compiler was used and no packages were installed.

## Eligibility and difficulty

A fresh broad GitHub search for `2607.08366` found only [PR7753](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/7753), the parent reduction. Its author explicitly calls H1, H2, and H3 open, and reports exhaustive native evidence through n=8. The exact H2 is therefore a substantive open mathematical component, not a routine missing formalization. The parent reduction is accepted; that acceptance does not establish any of its hypotheses.

The [primary paper](https://arxiv.org/html/2607.08366v1) proves optimality only for the particular super-increasing set. Its conjecture over arbitrary sets remains open. No result from that paper supplies the requested balanced-even bound.

## Necessary condition derived on paper

Translation preserves validity because every admissible multiplicity vector has the same total size. Translate one element to0 and write B=A\{0}. For every subset T of B, its sum has exactly one representation by a multiset over B of size at most |T|+1: the indicator multiset of T.

Indeed, given another such multiset m with total size k, add one copy of each element of B\T and |T|+1−k copies of0. This produces an n-element multiset with the same sum as A. Validity forces the new multiplicities all to equal1. It follows that m is exactly T.

In particular, all2^(n−1) subset sums of B are distinct: orient any hypothetical collision so that the representing subset has smaller cardinality and apply the preceding condition. This proves the weaker mathematical bound2^(n−1)≤N.

When B contains an odd residue and N is even, toggling that element pairs subsets of opposite sum parity. There are2^(n−2) subset sums in each parity class, each of which has N/2 residues. This again yields only2^(n−1)≤N. Thus basic subset injection and parity counting do not supply the additional factor2 needed by H2. A proof would need to control repeated-element representations or another additional structure.

These arguments are mathematical derivations only; they were not translated into Lean and must not be labelled kernel-verified.

## Small census

`work/problem19/small-census.py` exhaustively considers translated sets containing0, with at least2 elements of each parity, for n=4 and n=5 and all positive even moduli N<2^n. It first rejects repeated subset sums, then explicitly tests every nonnegative multiplicity vector of length n−1 and total at most n against the full target sum. Omitting0 from those vectors is sound because the omitted multiplicity fills the remaining size.

Results in `small-census.json`:

- n=4:266 balanced candidates,72 survived subset injection, no valid counterexample.
- n=5:52,780 balanced candidates,8,176 survived subset injection, no valid counterexample.

This is exploratory Python evidence only. It adds no new range beyond the parent author's reported n≤8 census, and cannot prove the universal H2.

## Handoff

The strongest potential route found is to exploit the unique representation of every translated subset by multisets of size up to one greater. The ordinary counting consequence is too weak by a factor2. No compact finite certificate can settle arbitrary n directly. Continue only with a new structural argument; repeating the small census would not advance the exact target.
