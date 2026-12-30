[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Finite-width internal area in the actually sewn four-cell EPRL amplitude

Remove the one-spin selection of #154. Hold all 24 outer face labels, the intrinsic face directions and the classical Regge glues fixed. For h/n=x in any compact [a,b] inside (0,infinity) select at the four inner tetrahedra the normalized compact coherent intertwiner built from the SAME geometric directions and the CURRENT representation h; keep the same twelve external unit states. Thus only the interior quantum area changes, not the marked geometry or the number of simplices. This remains a specified shape readout rather than a sum over all intertwiner outputs.

Write W_n(h) for the four signed sewn vertices INCLUDING the usual 2h+1 inner face weight. Uniformly for these O(n) physically allowed integer spins,
 |W_n(h)| = (2h+1) n^-71 (log n)^4 [C(x)+o(1)],     C(x)>0 .
Explicitly set s_i=sqrt(1+y_i²)/2, t=U_i, L=L_i as in #154 and
  D_i(x)=s_i s_(i+1)+(s_i+s_(i+1))x,
  Z_i(x)=[c_B c_V c_W]^(1/2)/(2L_i),
  c_B=1/[2U_i sqrt(pi(s_i+s_(i+1)))],
  c_V=1/sqrt(pi(s_(i+1)+x)), c_W=1/sqrt(pi(s_i+x)).
Then C(x) is the product over all four true cells of
  [2atan(gamma)/gamma] 4/[(1+gamma²)^5 (4U_i L_i)^2 D_i(x) Z_i(x)] .
For example C(1/2)=0.0002029260691071 at gamma=4/3. The h-dependent projected internal states exist throughout these bands: their Gauss norm-squares have the above positive asymptotic factors. They need not solve exact real-vector closure at every off-geometric h. These are actual quantum area preparations, not a covert change of the original classical tetrahedron lengths.

**Uniformity rather than summing a single-spin equivalent.** All seven heavy labels are unchanged by h. The three middle edge spins in each cell divided by n tend to s_i,s_(i+1),x, bounded uniformly above and away from zero on [a,b]. Every actual light axis is fixed and the two nonparallel light currents at a middle vertex cannot cancel uniformly on a compact positive x range. The matrix lock, shell summability, moving-plateau L1 proof and compact norm calculation of #148--152 therefore work for EVERY sequence h_n/n→x in [a,b]. Their determinants and the final normalized coefficient depend continuously on x through the displayed expressions. Compactness/sequential contradiction implies the uniform little-o estimate. The inner spin h can run far beyond this band in the unrestricted state sum (#147); none of this treats that range as already under control.

**Measured source strength, without assuming unknown spin phases.** Couple an angular source theta to the true interior face label, i.e. multiply the h term by exp(i h theta). This is Fourier weighting of the physical spin, not varying a virtual magnetic or booster cutoff. Orthogonality of integer characters proves the exact Parseval identity at each n. Consequently the full angular mean-square response in this band has the certified asymptotic
  (1/2pi)∫_0^(2pi) |sum_{an<=h<=bn} exp(i h theta) W_n(h)|² dtheta
     ~ n^-139 (log n)^8 ∫_a^b 4x² C(x)² dx .
This is already positive for a whole band of O(n) internal spins after all four full Lorentz vertices have been integrated. Even if the physical sum is extended to every admissible h with any fixed prescriptions on other h, the angular mean square is at least this much by Parseval. This does not itself imply a lower bound at theta=0 for the ordinary unweighted state sum. The orthogonal area readout also gives the same positive sum of squared transition coefficients if h is measured rather than coherently postselected. There is no claim of normalized transition probabilities without a separately specified boundary norm/physical measure.
