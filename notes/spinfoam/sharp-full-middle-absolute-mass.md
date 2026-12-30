[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Sharp fully unrestricted absolute middle-vertex mass, and a same-order signed invariant filter

For the actual exactly saturated middle-spin boundary and normalized five axial intertwiners selected by either flagged curved column, let F_J(N_A,N_X,N_Y,N_Z) be its genuine compact-fiber-contracted magnetic kernel, root B fixed. There are nine strictly comparable nonzero spins j_e≈J s_e and one true magnetic-spin-zero scalar link YZ. Integrate over **all four H³ normals without any cutoff or marker**. Then

    c J^(−11/2) ≤ ∫_(H³)^4 |F_J(N)| dN ≤ C J^(−11/2).

This is a SHARP full-domain absolute mass on this actual labeled K5 vertex. It is stronger than a local polynomial lower or a cutoff bound with an uncontrolled loss, but NOT |∫F_J|≥cJ^(−11/2). We additionally construct one bounded, rotationally invariant positive filter independent of all spinor frame choices such that the real part of ∫filter×F_J reaches this same order. The unrestricted signed amplitude can still cancel. Its absolute high-rapidity tail at this normalization is ≤C J^(−11/2) poly(1+R) exp(−c'R) beyond diameter R uniformly for large J. Thus no ball with radii diverging with J is needed for the leading unrestricted ABSOLUTE power.

## Upper bound: exploit the actual nine-bond graph, not eight independent high-spin guesses

Every normalized maximal-spin split/join tensor has the exact coherent resolution sqrt(d_Wv)∫ |out,n><in,n| dΩ_v/(4π). Substitute all five in the real vertex and bound its absolute value. On each of its nine macroscopic edges the remaining integrand is the genuine coherent overlap L_e=|<E_y |j,n_w>, E_x |j,n_v>>| in the appropriate directed convention. The tenth factor remains the true φ(d_YZ), bounded by one, so dropping it is allowed for the UPPER bound only. The common prefactor is ∏_v sqrt(d_Wv)≈J^(5/2). It is essential to pay this normalization.

Number cores A,B,X by 0,1,2 and satellites by 3,4. On the nine high bonds (all but 34), take a 2:1 mixture of the two spanning trees {01,03,23,14} and {01,12,03,24}, then symmetrize by S3 on cores and S2 on satellites. Every physical macro edge occurs in exactly 16 of the 36 equally weighted trees, probability 4/9. The two orbits have respectively one and two internal-core bonds; this gives 4/3 expected internal core bonds in total and 8/3 core-satellite ones. The source checks connectivity, size and each actual edge multiplicity.

Hölder with these trees bounds the global absolute coherent integral by the weighted product of TREE integrals, each with one factor L_e^(9/4) along each of its four edges. For the squared factor use the true normalized SU(2) resolution at a leaf, then the isotropic axis average about its parent. On the unit-tangent bundle P=(N,n), the complete leaf integral at fixed relative radius r has row mass

    4π sinh²r ||T_j(r)||_HS² / (2j+1)² dr

independent of the parent. This follows by first integrating the leaf spin-coherent frame to the normalized identity and then using Schur on its relative geodesic direction to take the parent magnetic trace. It is also valid for a reversed edge. The unspent quarter power L_e^(1/4) is at most C exp(−r/4) for large r; for bounded r it is at most one. The true magnetic bounds give sinh²r ||T_j(r)||_HS²≤C(1+r)²: the sharper polar bound even removes the polynomial for these large spins, although that is unnecessary. Thus a whole tree edge row integrates to ≤C/d_j² with an exponentially decaying tail, including r near zero by the known Hilbert-Schmidt bound. The strict 9/4>2 is what permits this estimate on the full infinite Lorentz domain without an artificial log-J proof ball. Remove the four leaves successively, keeping B as the fixed root (its compact n integration is normalized). Each tree integral costs O(J^(−8)), so Hölder and the actual five-tensor prefactor give O(J^(−11/2)). The estimate already bounds the absolute of the true magnetic contraction before the four real normal integrals.

If the diameter exceeds R then EVERY tree contains an edge of length ≥R/4 by its spanning path. In each tree union-bound over four such edges, using the retained quarter power at that edge. Hölder then gives the same J^(−11/2) prefactor times a polynomial in R times an exponentially decreasing factor. There is no assumption of independent physical Lorentz distances.

## Lower bound: rotational freedom recovers the full leading power

For the true middle tensors, all-rapidity-geodesic-middle-tube.md proved a strictly positive real tube integral of order J^(−13/2) for four proper transverse radii c/√J about ONE fixed geodesic through B, every axial height integrated, c small. That proof supplies an integrable majorant C(1+|z|^(−2))e^(−c'|z|) for the axial-height integrand after the dimension normalization. Choose fixed 0<r₀<R₁ so the positive coefficient is retained when r₀<max d(B,N_v)<R₁. The omitted tiny four-axial-height ball and distant tail have small absolute integral by that bound; within the transverse tubes d(B,N_v) differs from |z_v| by ≤c/√J. This gives a fixed compact shell with a positive real lower c₁ J^(−13/2) for EACH orientation of the geodesic. It is a result of the integrated signed transport, not of pointwise positivity.

For a tuple in that shell, let m_J(N) be the fraction of unoriented axes through B for which ALL four normals belong to their proper b=c/√J tube. At least one radius r≥r₀. Its angle θ relative to the axis satisfies sinh(d_perp)=sinh r |sin θ|; consequently the measure of possible axes is ≤C(r₀,c)/J. This is the two-real-dimensional direction measure; contributions near the root do not invalidate it because of the shell condition. Common spatial rotations leave the actual compact-contracted F_J invariant. Integrating the known positive real fixed-axis lower over all axes with normalized measure therefore gives

    c₁ J^(−13/2) ≤ Re ∫_shell m_J F_J
                   ≤ (C/J) ∫_shell |F_J|.

This matches the upper power globally. In fact the filter χ_J=(J/C)·1_shell·m_J satisfies 0≤χ_J≤1 and is rotationally invariant. Its signed real integral is ≥c₂ J^(−11/2), with the same power upper from the fully unmarked absolute bound. This filter is a genuine bounded normal readout, not a choice of the pointwise sign of F_J. It can replace the narrower middle filter in the earlier marked three-cell transfer and improve that particular projected column to order J^(−155)(log J)^4, without implying positivity of the full graph.

FullMiddleAbsoluteMass.lean checks the exact physical tree cover and fractional margin; middle-nine-edge-tree-cover.py independently replays its connectivity. The uncut absolute and marked signed asymptotics use separate analytic group arguments. The word “uncut” on the first displayed integral refers to the complete domain of the selected middle simplex, not to summing all exterior spin states or proving the unmarked 72-cell amplitude.
