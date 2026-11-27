# Problem 01: robust sumset eligibility audit

Target considered: `ManickamMiklosSinghiConjecture.manickam_miklos_singhi_conjecture.variants.pokrovskiy.R1.H2.R1.H1`.

Excluded before coding. Live GitHub search on 2026-11-28 found [merged reduction PR 9013](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/9013), whose body explicitly reports a complete Lean proof of H1 using real skew-symmetric convolution in desk notes 44312, 44810, 44811, and 44812. It reports that the combined proof passes a local kernel and axiom check. This is stronger evidence than the earlier empty exact-title proof-PR search. The parent component also has pending proof PR 10058. No new-result claim or submission should be made for this target.

An independently derived argument (not implemented or checked here) was:

1. Give each element of A weight u(x) in {0,1,2}, with u(x)=0 outside A, u(x)=1 when both x and -x belong to A, and u(x)=2 otherwise. Then u(x)+u(-x)=2 and sum u=k. Similarly define v for B.
2. Let f=u-1 and g=v-1. These are odd functions with absolute value at most 1 and zero sum. The convolution R=u*v equals k+h where h=f*g.
3. The circulant matrix F(x,y)=f(x-y) is real skew-symmetric and h=Fg. The finite Cauchy-Schwarz inequality gives 2||Fg||^2 <= ||F||_F^2 ||g||^2. This follows without spectral theory: g dot h=0; set W(x,y)=h(x)g(y)-g(x)h(y); then sum F W=2||h||^2 and sum W^2=2||h||^2||g||^2, and cancel after applying Cauchy-Schwarz.
4. Thus 2 sum h^2 <= k^3 and 2 sum R^2 <= 3k^3.
5. If D pairs are removed, each has weight at most 4, so surviving weighted mass is at least k^2-4D >= (2499/2500)k^2. This mass is supported on the restricted sumset C. A second Cauchy-Schwarz inequality gives |C| >= (2/3)(2499/2500)^2 k > 3k/5.

The known source for the target is Pokrovskiy's Claim 5.10, arXiv:1308.2176. The existing published formal proof uses the same finite skew-symmetric route, so this note records only independent mathematical reasoning and the reason work stopped.

Other screened candidates: the Fejer finite-root propagation component is covered by the pending complete Fejer proof [PR 7003](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/7003); CatchUp H1/H2 currently have only reduction PR 1154 and correction PR 2295, but no complete general strategy was obtained here. No Lean files or check results have been created for these candidates.
