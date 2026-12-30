[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact radial null focusing across the published AOS transition, including both exterior tails

Use the actual Ashtekar–Olmedo–Singh effective Hamiltonian solution, [arXiv:1806.02406v4 (2026-12-17)](https://arxiv.org/html/1806.02406v4), Eqs.(2.17),(2.21)–(2.27) for the interior, Eqs.(5.13)–(5.18) for the exterior, and the published leading large-m area-gap choice (4.6). Equations refer to the explicit effective spacetime, not the full quantum constraint of LQG. This calculation does not assume asymptotic flatness or a conventional ADM normalization at infinity. It uses a single radial null geodesic crossing the actual smooth matched black-hole/white-hole branch with its affine parameter normalized at a finite exterior observer.

**Results.** Both radial null directions have exactly one connected open interval of effective null-energy-condition violation, including **the entire trapped/antitrapped interior and both horizons**, and extending a small but nonzero amount into each exterior. Outside those two unique sign-change surfaces the radial null Ricci contraction is positive, although the complete radial null geodesic has strictly negative averaged effective null energy. Its ANEC integral can be evaluated as a single exact quadrature; using the original AOS macroscopic area scaling the magnitude is proportional to m^(−1/3) for a fixed finite-observer energy normalization. With that same normalization the radial NEC-violating exterior layer has areal depth proportional to m^(−1) at each end. No actual matter stress tensor from a quantum state or semiclassical energy inequality is substituted for the geometry; here the effective T_ab=G_ab/(8πG) as defined in the paper.

## 1. One algebraic continuation of the actual metric

Put
    d=γ²δ_b²>0,  b₀=√(1+d),  q=γL₀δ_c/(8m)>0,
    w(T)=b₀T/2+atanh(1/b₀),  C=b₀ tanh w,  D=b₀²−C²>0,
    r²=p_c=4m²(e^(2T)+q²e^(−2T)).
The actual interior (2.22),(2.23) and exterior (5.14),(5.15) share these functions, with C=cos δ_b b inside and C=cosh δ_b b̃ at the black exterior; at the white exterior take the negative branch of C. The squared sin/sinh coefficients in (2.25),(5.17) give the same analytic metric coefficients
    ds²=−F(T) dx²+G(T)dT²+r²dΩ²,
    F=4m² d(C²−1)/(r²D²),       G=d r²/(C²−1).
Both F,G are negative in the interior and positive in the exterior. Their product is strictly positive and smooth:
    √(FG)=2m d/D .
The BH horizon is T=0 (C=1), WH horizon T_W=−4 atan h(1/b₀)/b₀ (C=−1). The two simple zeros of F are ordinary removable horizon chart singularities: introducing v=x+∫√(FG)/F dT locally gives ds²=−F dv²+2√(FG)dv dT+r²dΩ². The Jacobian determinant of the radial metric is finite and nonzero there, so radial geodesics crossing either chosen branch have a common signed conserved momentum E=F dx/dλ, inherited from the same Killing field ∂_x. This combines the paper's explicit smooth matching with a local coordinate verification. Changing the affine scale rescales E; we use E>0 for its magnitude and choose T increasing without loss of generality for the focusing sign calculation. T decreasing gives the same integrated current magnitude, as expected by reversal.

For a radial null geodesic with nonzero E the exact affine laws are
    dT/dλ=E D/(2m d)=a(T),       D'=-C D,      a'/a=-C,
    h(T):=r'/r in T derivative = tanh[2(T−T_*)],    T_*=(log q)/2 .
The last derivative symbol r'/r here refers to d(log r)/dT, not to λ. It obeys h'=2(1−h²). The area transition is at h=0, inside the two horizons whenever e^(2T_W)<q<1, including the macroscopic AOS choice. The affine coordinate is explicitly
    λ(T)−λ(T₀)= m d/(E b₀²)·[T−T₀+(sinh 2w(T)−sinh 2w(T₀))/b₀] .
Thus λ→±∞ as T→±∞. This proves affine completeness of these specified radial null geodesics across the matched branch, independent of global spacetime diagrams or exceptional E=0 horizon generators. The areal radius tends to infinity at both ends; a finite reference static observer in the black exterior can normalize E without defining a time translation at infinity.

## 2. Exact local null convergence signs

For a spherical warped product and radial affine null vector k^a, the two-dimensional Ricci part is proportional to its metric, so its null contraction vanishes, and the warped-sphere identity gives R_ab k^a k^b=−2(d²r/dλ²)/r. Equivalently this is the shear-free radial null Raychaudhuri equation, since the expansion is 2(d r/dλ)/r. Substitution of the actual functions yields
    R_kk = −2 a² [2−h²−C h] .
The relevant bracket B(T)=2−h²−Ch is smooth across the horizons. At the transition h=0 it equals 2. At either horizon C=±1 and |h|<1, so B>0, and everywhere |C|≤1 the inequality follows from h²+|h|<2. Thus the effective radial null energy T_kk=R_kk/(8πG) is strictly **negative throughout both interior regions and both horizons**, not merely at the central transition. This is invariant under the affine rescaling and holds for both radial null families wherever E≠0. At the far ends h→±1,C→±b₀, so B→1−b₀<0; radial null convergence is therefore positive there (its magnitude decays to zero).

Exactly two sign-change surfaces exist. Both h(T),C(T) are strictly increasing, each with one zero. Between their zero locations Ch≤0 and B≥1. In the right region where both h,C≥0 the derivative B'=−2h h'−C' h−C h' is strictly negative (except possibly at an endpoint). In the left region where both ≤0 it is strictly positive. Hence by the end signs exactly one simple zero on each side and no others. Since B>0 at both horizons, these are in the **exterior** charts on either side of the smooth matched branch. There is therefore no subtle sign ambiguity from changing static and Kantowski–Sachs signatures or normalizing k differently inside. The full radial averaged sign computed next is not inferred just from the pointwise transition behavior.

## 3. Affine-integrated null energy and the macroscopic limit

On the complete radial null geodesic the expansion tends to zero at both affine ends: (log r)_λ'=a h, with D→0 exponentially and bounded h. It follows exactly by integrating r''/r=(r'/r)'+(r'/r)² that
    ∫_(−∞)^∞ R_kk dλ
        = −2∫ a² h² dλ
        = −E/(m d) ∫_(−∞)^∞ D h² dT <0 .
There are no boundary terms at either horizon in the regular coordinates above. Every integral converges absolutely by exponential decay of D and bounded bracket. Multiplying by 1/(8πG) gives the corresponding effective ANEC budget. This is an actual affinely normalized complete geodesic average, not an integral over the paper's coordinate T mistaken for affine time. Rescaling the affine parameter multiplies both sides consistently. For a finite radial static observer on the black exterior where r≈4m (T≈ln2), normalization k·u=−1 gives E≈1/√2 at large mass because F→1/2 there; the small γδ_b corrections do not alter the limit.

The leading macroscopic area-gap prescription (4.6) gives
    d = γ^(2/3) Δ^(1/3)/[(2π)^(1/3)m^(2/3)],     q=d²/16 .
These equalities are for the analytic leading prescription; any exact area-law solution asymptotic to it has q/(d²/16)→1. The center of D is T_c=−2 atanh(1/b₀)/b₀=log[d/(b₀+1)²]/b₀. Then T_*−T_c→0 as d→0. Shift u=T−T_c. Pointwise D→sech²(u/2), h→tanh(2u), and uniform exponential domination for d sufficiently small makes the complete integral converge to
    I₀ = ∫ sech²(u/2) tanh²(2u) du = 2∫_(−1)^1 [4z(1+z²)/(1+6z²+z⁴)]² dz,
    3<I₀<4 .
The strict lower bound follows by writing ∫sech²(u/2)=4 and ∫sech²(u/2)sech²(2u)<∫sech²(2u)=1. For orientation only its numerical value is approximately 3.0454635073 (the positivity and bound do not depend on this quadrature). Thus
    ∫T_kk dλ ∼ − E I₀ (2π)^(1/3) /[8πG γ^(2/3) Δ^(1/3) m^(1/3)] .
This is the actual finite-observer-normalized averaged effective null budget for large black holes, not a dimensionless local invariant curvature scale. In particular its decrease with m is consistent with a mass-independent central curvature invariant: the affinely measured component depends on the prescribed Killing energy and geodesic redshift. The unweighted sign remains exact for all admissible parameters, including those not area-gap matched.

## 4. Quantify the exterior radial NEC layer rather than assuming compact Planck support

For T≥0 write h=(1−q² e^(−4T))/(1+q² e^(−4T)). At T=0,
    h=1−2q²+O(q⁴),     C=1,   B(0)=6q²+O(q⁴).
Also C'(0)=d/2 exactly, so B'(0)=−d/2+O(dq²+q²). On the macroscopic family q~d²/16, for T in |T|≤M q²/d the same estimates B'(T)=−d/2(1+o(1)) hold uniformly, by the explicit smooth differential equations and bounded h'. Thus its unique exterior zero is
    T_+ = (12q²/d)(1+o(1)).
There are no additional farther sign changes by §2. Since (log r)'=h→1 uniformly in that short interval and r(0)∼2m,
    r(T_+)−r(0) ∼ 24m q²/d ∼ (3/32) m d³
                          = 3γ² Δ/(64π m).
This depth is an original spherical areal-radius difference, not an arbitrary coordinate radius or proper distance at a coordinate-singular horizon.

On the other end use U=T_W−T≥0. Then the analogous small deformation parameter is q_W=e^(2T_W)/q; the local formulas are the same under C→−C,h→−h, with classical comparison r(T_W)∼2m (since e^(2T_W)~d⁴/256 and q~d²/16). We have q_W~d²/16 and the same depth asymptote
    r(T_W−U_−)−r(T_W) ∼ 3γ²Δ/(64π m).
The two exterior layers thus become very thin for macroscopic holes, but are strictly nonzero for every finite nonzero d,q with the regular branch. This clarifies radial NEC violation extends beyond the interior without claiming a broad large-radius violation of that particular null component. Other energy conditions involve different Ricci contractions and are not settled by the radial condition.

Evidence split: AOSRadialNullFocusing stock-checks the finite metric-product identity, transition/horizon sign, affine focusing bracket and area-gap algebra. The geodesic extension, monotonicity, integral convergence and asymptotic exterior-layer estimates are analytic. The model is the chosen effective AOS solution; no general LQG or quantum energy inequality is being proved.
