[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Full unmarked SIGNED middle simplex at physical |γ|≤1

The result here is for the same real saturated middle K5 state with nine positive spins scaling in fixed positive ratios and the one ordinary j=0 Lorentz link. It upgrades the earlier ∫|F| bound to the UNRESTRICTED signed four-normal integral itself, for a substantial range of real Immirzi parameters. Choose the same phase convention as the positive coincident kernel. Then

    V_J(γ)=∫_(H³)^4 F_J(N) dN = J^(−11/2)[C(s,γ)+o(1)],
    Re C(s,γ)>0 for −1≤γ≤1.

There is NO restriction on any of the four normal lengths, directions, ambient axial tube or compact fibers. In particular the conventional example γ=19/80 is included. Even though two physical compact J^(−1/2)-scale patches have opposite signs, their presence does not cancel the leading unmarked coefficient. For other fixed real γ the coefficient representation below still holds; it is analytic in a complex neighborhood of the real axis and is not identically zero, hence possible coefficient zeros are isolated. That last fact alone does NOT certify any particular untested γ, e.g. 1.2. No universal polynomial lower for the full 72-cell amplitude follows. At |γ|≤1 the selected three-cell cap-to-cap transfer can now retain its two earlier terminal domain restrictions but leave the middle simplex COMPLETELY unmarked, with modulus comparable to J^(−155)(log J)^4.

## 1. Genuine stationary manifold and transverse Hessian

Represent the five normalized invariant tensors exactly by their common coherent direction at each node, with factor sqrt(d_Wv) each. Represent each of the nine true nontrivial minimal-K overlaps by its normalized homogeneous CP¹ integral, with factor d_je; keep the tenth scalar φ(d_YZ) exactly as a smooth positive amplitude. In total there are 40 real integration variables: 12 normal coordinates after fixing B, ten node directions, eighteen edge rays. The prefactor grows as J^(23/2). This is the true compact-spinor representation of the physical unmarked vertex, not a truncated expansion in the virtual spins.

In positive directed-flow convention, let H_v=g_v g_v† and a_v(z)=z†H_v z. At a vertex every incident edge compares its ray g_v†z_e/||g_v†z_e|| with the SAME node spinor; the incidence is Hermitian-conjugated for the opposite direction. Thus Re S≤0, and Re S=0 forces all nine z_e to be a common ray z, with the node spinor at v then uniquely g_v†z up to projective phase. On this set every vertex's compact and γ log phases cancel by total-flow equality. The actual horizontal z_e stationary equations are (Im±γ Re) applied to the difference at its two endpoints of z†H_v/a_v acting on arbitrary horizontal dz_e; variations include i dz_e so the full complex horizontal difference must vanish. Since the graph is connected and H_B=I, all H_v have z as eigenray. Conversely these and the saturated area laws annihilate all first variations. The stationary set is the sphere of the common ray and four signed axial heights r_v (r_B=0). Its dimension is six. Even when some or all normals coincide, the stationary manifold in the FULL ray/node variables is smooth: z remains a recorded edge variable. The two polar descriptions of the same geometric line are not being subtracted by hand.

To audit the Hessian choose one edge e₀ as the common-ray chart, rotate it to north and fix its transverse variable u_e₀=0. Write the other eight edge variables u_e and all five node-direction variables v_v as complex affine coordinates. Choose a triangular normal lift g_v†=[[sqrt(a_v),sqrt(a_v)b_v],[0,1/sqrt(a_v)]] with a_v=e^(r_v)>0, b_B=0. Set t_v=e^(−r_v), h_v=t_v². At b=0 a nearby edge ray maps to projective t_v u_e to first order. Write p_e=2j_e/J (using its positive limit in formulas). The real quadratic action is

    −(1/2) Σ_v Σ_incident p_e |v_v−t_v u_e|².

The four transverse complex normals b_v enter only via imaginary bilinear terms
    i Σ_(v≠B) (Im±γRe)[b_v · div_v(pu)]
with div=Σ_out−Σ_in. In addition there are terms i t_v Im(conj(v_v) div_v(pu)) and ±iγ h_v Σ_incident ε_ve p_e |u_e|²/2, up to the common conjugate convention. These identities follow directly by expanding arg(1+b_v u_e), log a_v(z_e), and log<node,normalized g_v† z_e>. Terms in the edge-ray norm itself cancel between the two endpoints. There is no b² term hidden in the real Hessian.

The real-null u,v variables have to vanish since u_e₀=0 and the graph is connected. In that nullspace the remaining imaginary Hessian has no null b: the four incidence rows on the eight variable edges have full rank after removing e₀, since the remaining graph still connects the five nodes and b_B=0. Therefore the complex transverse Hessian is nonsingular. Clean stationary phase on a compact relative-normal cutoff gives J^(−34/2) before the prefactor, hence exactly J^(−11/2) after it. Off the clean stationary set one may split away nonmaximal-real or nonstationary phases. Roundings of admissible labels by O(1) preserve the exact flow law, and this calculation is uniform on compact sets of positive limiting ratios.

## 2. The actual four-complex-dimensional cycle form

Fourier integrating the four complex b variables gives the four independent delta constraints div_v(pu)=0 with a POSITIVE Jacobian proportional to (1+γ²)^(−4), up to constant incidence normalization. This is equivalently the regulated ordinary Gaussian/Fourier evaluation of the nonsingular transverse Hessian. The v-current Berry terms vanish upon imposing div=0. Next complete the five ordinary complex Gaussians in v. On the resulting four-complex-dimensional space of conserved edge currents modulo common translation, define

    m_v = (Σ_in p_e u_e)/(Σ_in p_e) = (Σ_out p_e u_e)/(Σ_out p_e),
    I_v = Σ_in p_e |u_e−m_v|²,       O_v = Σ_out p_e |u_e−m_v|².

These are nonnegative Hermitian forms in actual loop coordinates, not independent Hessian fitting parameters. Σ I_v=Σ O_v because every edge appears on each side once. Their common sum is positive definite modulo the common ray. Up to positive constants independent of r, the stationary coefficient is the integral over the four independent r_v of

    φ(r_Y−r_Z) · [∏_v h_v^((d_v−2)/2)] /
      det {Σ_v h_v [(1+iγ) I_v+(1−iγ) O_v]} .

Here d_v refers to the number of NONZERO magnetic incidences, equal to 4 on A,B,X and 3 on Y,Z. It is not an SU(2) representation dimension in this formula. Indeed the CP¹ measures supply a_v^(−d_v), and the H³ volume in triangular coordinates supplies a_v da_v d²b_v, giving the indicated powers. The constrained v integrations add only positive fixed constants since the v quadratic diagonal depends on the fixed sums p_e, not h_v. The isolated scalar Lorentz wedge remains φ.

The uniform exponentially decreasing tail at J^(−11/2) scale from sharp-full-middle-absolute-mass.md permits exhaustion of compact normal cutoffs. Moreover the γ=0 displayed integrand is strictly positive. Its integral is therefore finite by the same uniform bound and increasing compact cutoffs. For real γ the absolute inverse determinant is bounded by the γ=0 inverse real determinant, because |det(R+iγD)|=det(R)∏|1+iγλ|≥det R for Hermitian λ. This justifies both exhaustion and the absolute rearrangements below; the identical positive γ=0 majorant appears before the final loop Gaussian integration. For complex γ with |Im γ| strictly less than one, the real part is bounded below by a positive multiple of the γ=0 quadratic form. Thus the integral coefficient is holomorphic in that strip with the elementary nonsingular factors restored (or locally at each real γ).

## 3. Exact cancellation of the pure split/merge phases removes the small-γ ambiguity

Writing the inverse determinant as the Gaussian over C⁴, pass to u=t ω with ω∈S⁷. Replace all five positive heights by l_v=t²h_v, including l_B=t². Since Σ(d_v−2)=8 and d⁸u=t⁷ dt dω, the radial t supplies exactly the independent measure dl_B/(2l_B). The other four dr_v are positive logarithmic measures up to fixed powers of two. The spectator φ of a height difference is unchanged. We can therefore integrate ALL FIVE positive heights independently, for almost every ω (the two satellite heights remain coupled only by the true scalar φ). Absolute Fubini follows from the integrable γ=0 Gaussian majorant above.

The in/out ranks in the actual order A,B,X,Y,Z are [1,1,2,0,0] and [1,1,0,1,1]. The rank lists can also be read off the nine conserved oriented edges; the exact finite script verifies them for three nontrivial physical half-spin fixtures. In particular:
* X is purely incoming variance and degree four. Its positive height integral gives 1/[(1+iγ)I_X].
* Y,Z each have purely outgoing rank one and degree three. Put l_Y=q exp(w), l_Z=q exp(−w). Their scalar φ is φ(w), and their weight times dl_Y dl_Z is 2 dq dw. The q integral gives 2/(1−iγ) times the positive real function ∫φ(w)/[exp(w) O_Y+exp(−w) O_Z]dw.
* These pure split and merge phases cancel to the positive factor 1/(1+γ²). Only A and B remain. Each has exponent-one height integral, yielding 1/[(I_v+O_v)+iγ(I_v−O_v)].

The sign of the remaining real numerator after multiplying by conjugate denominators at A,B is therefore the sign of

    (1−γ²)(I_A I_B+O_A O_B)+(1+γ²)(I_A O_B+O_A I_B).

For |γ|≤1 this is strictly positive almost everywhere. None of the relevant variance forms is identically zero: already the directed current on B→Y→A→B distinguishes the two incoming and two outgoing edge values at A,B, and the analogous routes through X,Y,Z give the remaining witnesses. Shifting u by a common constant to fix e₀ does not change any variance. Lower-rank zero sets consequently have zero spherical measure. All other factors are nonnegative and nontrivial. This proves strict positivity of the real unmarked leading coefficient without equating a restricted positive chart to the unmarked integral. At |γ|>1 the displayed numerator may change sign; absence of a γ-specific cancellation requires another argument.

UnmarkedMiddleStationary.lean checks the real sign identity, variance completion and exact Hessian dimension count. unmarked-middle-cycle-audit.py verifies the genuine graph incidence, loop dimension and split/merge ranks. The CP¹ stationary phase, noncompact exhaustion and sign conclusion are analytic proofs supplied for independent audit; they are not claimed as a complete Lean derivation of the Lorentz amplitude.
