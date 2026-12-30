[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# General LTB energy: the correct curvature-action boundary term, the bounded-energy criterion, and a counterexample to universal 8π

The previous 8π trapped-sphere Ricci budget is exact for flat (marginally bound) proper slices. Here we test its most natural extension on genuine curved Einstein–dust geometries. It does NOT extend as a universal number: smooth ordinary open FLRW dust can trap a shell of fixed compactness P_f>1 from P_i→0 with Ricci-squared spacetime action tending to zero. There is a positive replacement under a uniform control of shell energy. This is an audit of our own marginal-slice result, not a new flaw attributed to a paper.

**True general energy and clock.** On the monotonically collapsing regular part of an arbitrary spherical positive LTB solution, let e(r)=2E(r)>−1 and M(r)>0 be the conserved geometric shell energy parameter and mass. For a regular centre, no shell crossings, R'>0, unit material time,
    ds²=−dt²+R'² dr²/(1+e)+R²dΩ²,   v=−Rdot=sqrt(P+e),   P=2M/R,
    8πρ=2M'/(R²R'),   w(r)=(1+e(r))^(−1/2).
All quantities below allow spatial variation and both signs of e subject to a regular collapsing branch. The purely electric Weyl invariant remains 48[M/R³−4πρ/3]². These field equations and local scalars may be checked against [Sussman, arXiv:1102.2663 §§2–3](https://arxiv.org/pdf/1102.2663). The proper mass is ∫w dM, not in general M. Future radial null expansions have the signs −v±sqrt(1+e), with R<2M still the trapping condition.

At fixed t the previous unweighted radial identity is unchanged, but true dV now carries w. Put B(P,e)=(P−2e)sqrt(P+e)=v³−3ev. Along a single collapsing shell vdot=M/R² and dB/dt=6M²/R³. With Δ denoting the difference at the endpoint times T and t₀ of each *same material shell*, one obtains the exact spacetime balance by integrating by parts:
 ∫[ℛ²−(3/4)C²]dVol₄ =
   8π { w(r_s) ΔB(r_s) − ∫₀ʳˢ w'(r) ΔB(r)dr }.
This entire interval is before a centre singularity or shell crossing; regularity removes the centre boundary. Both the extra bulk w' term and the e-dependent material clock are necessary. If e is outward nondecreasing, w'≤0 and ΔB≥0, so the true Ricci-squared action is bounded below by 8π w_s ΔB_s. In particular if a shell starts untrapped and ends with outward null areal velocity −u<0 (normalization ∂t+sqrt(1+e)∂R), the change from the first horizon crossing alone is 3u+3sqrt(1+e_s)u²+u³. The Ricci action is then ≥24πu² under this monotone energy condition. This controls a bounded negative *normalized expansion speed*, not just compactness P−1.

**Without assuming monotone energy.** If e≤e_max throughout the material ball, w≥1/sqrt(1+e_max). On each slice 4π∫ρ R²dR=M_s even though this unweighted quantity is not the total proper rest mass. Cauchy–Schwarz in the latter areal integration gives
    ∫ℛ² dV ≥ [1/sqrt(1+e_max)] 48π M_s²/R_s³.
If P_i≤p<1 and P_f≥1, this implies, e_max≥0 for a regular centred hyperbolic envelope,
   ∫ℛ² dVol₄ ≥ (8π/sqrt(1+e_max)) [B(1,e_max)−B(p,e_max)]
               ≥ 6π(1−p²)/(1+e_max).
Indeed dB/dP=3P/[2sqrt(P+e)] and the right integrand is smallest at the largest admissible e; for p≤P≤1 it is ≥3P/[2sqrt(1+e_max)]. The sharper first expression reduces to 8π(1−p^(3/2)) at zero energy. No restriction on w' or the interior density gradient is used. The constant for general bounded e need not be optimal.

**An exact open-FLRW test showing the dependence on energy is necessary.** Take the material ball r≤1 in
  R=a(t)r,   2M=r³,   e(r)=b r²,   adot=−sqrt(1/a+b),   b→∞.
It is regular smooth ordinary homogeneous dust, with Weyl zero, spacetime Ricci scalar 3/a³ and outer P=1/a. Its true proper volume is 4πa³ I_b, with I_b=∫₀¹r²/sqrt(1+b r²)dr. Choose a_i=sqrt(b) at launch and a_f=1/p_f at the endpoint for fixed p_f>1. Then P_i→0 and P_f=p_f is strictly trapped. The exact proper curvature cost is
   A_b=24π I_b [B(p_f,b)−B(b^(−1/2),b)].
Elementary dominated convergence gives sqrt(b) I_b→1/2 and sqrt(b) ΔB→3p_f²/4, hence b A_b→9πp_f². This realizes the 1/e_max decay order of the lower estimate. Initially the extrinsic Hubble magnitude tends to one, intrinsic spatial curvature tends to −1 in sectional units, and spacetime Ricci tends to zero; the proper duration tends to one. The outgoing normalized areal velocity at the end approaches zero from below, since v_f−sqrt(1+b)=(p_f−1)/(sqrt(b+p_f)+sqrt(1+b)). Thus this exact example does not violate the independent fixed-u bound. Its material rest mass is (3/2)I_b→0 while its outer Misner–Sharp mass is 1/2. Conflating these masses would give a spurious universal action barrier.

This unboosted/bounded-energy versus ultrahyperbolic distinction delimits a physically meaningful Einstein–Brown curvature test; it does not claim the open-FLRW ball is the earlier flat-T³ graph-invisibility construction. The finite kernel checks the exact nonzero-energy clock, velocity and radial-weight inequality; the proper integral and asymptotics are analytical.
