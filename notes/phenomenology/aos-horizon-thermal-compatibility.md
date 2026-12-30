[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# AOS's two horizons have unequal surface gravities at finite macroscopic m; a stationary regular 2D conformal probe cannot cancel both

Use the actual smoothly matched AOS effective spacetime in [arXiv:1806.02406v4](https://arxiv.org/html/1806.02406v4), Eqs.(2.21)–(2.27), (5.13)–(5.18), and the analytic macroscopic area-gap parameter prescription Eq.(4.6) used in its main text. This is a precise finite-mass qualification of the same-horizon-energy **large-mass** limit, not a contradiction of that asymptotic result. The probe argument below is for a free two-dimensional conformal test field on the exact radial quotient, deliberately not a claimed solution of the four-dimensional semiclassical Einstein equation or the true LQG Hawking process.

* The two exact horizon surface gravities of the **same** Killing field are |κ_B|=m/r_B² and |κ_W|=m/r_W², despite their common Dirac mass m. Equality holds iff a specific relation between the two effective parameters is imposed. The analytic area-gap prescription gives unequal gravities for all sufficiently large but finite m, with fractional asymmetry ∼2 d log(4/d), d∝m^(-2/3). Thus no single inverse Killing temperature can make a regular equilibrium KMS probe at *both* nondegenerate bifurcate horizons.
* More generally, in the strictly radial **two-dimensional conformal** massless test-field model (central charge one), any stationary renormalized stress tensor regular on all bifurcate BH and WH horizon branches would require the same two chiral anomalous integration constants to equal two different surface-gravity squares. This is impossible for unequal radii even without assuming KMS. A choice regular on selected branches can have a small but nonzero steady flux and must sacrifice other branches; the unmatched affine component diverges quadratically in the corresponding horizon null coordinate. This is an exact probe consistency obstruction on the stated effective metric, not a generic four-dimensional Hawking instability theorem.
* The original generalized mass m/G and the original Hawking temperature κ_B/(2π) also do not obey the **unmodified** area first law at finite m on the fixed analytic area-gap family. The explicit derivative mismatch can be written as a small work term or, if one assumes no such term and adopts the generalized mass and temperature, a definite area-entropy correction. We do not infer a fundamental quantum gravity entropy from that conditional calculus.

## 1. Exact two-horizon geometric identities

Use d=γ²δ_b², b₀=√(1+d), q=γL₀δ_c/(8m), C(T)=b₀ tanh(b₀ T/2+atanh(1/b₀)), D=b₀²−C². On the joined AOS metric as derived before,
    F=4m² d(C²−1)/(r²D²), G=d r²/(C²−1), √(FG)=2m d/D,
    r²=4m²(e^(2T)+q²e^(−2T)).
The two Killing horizons are C=±1, with T_B=0 and T_W=−4 atanh(1/b₀)/b₀. Denote
    s=e^(2T_W)=[(b₀−1)/(b₀+1)]^(4/b₀),       0<s<1.
Then
    r_B²=4m²(1+q²),       r_W²=4m²(s+q²/s).
The areal radii agree iff s(1+q²)−s²−q²=(1−s)(s−q²)=0, i.e. iff s=q². This condition is nontrivial even with a common Dirac mass. It is not the same as C²=1, which independently holds at either horizon.

For ξ^a=∂_x in the regular Eddington-type coordinates the signed surface gravity is F_T/(2√(FG)) at each horizon. Since (C²−1)'=C D and D=d there, F_T=4m² C/r_h². Thus κ_B=m/r_B² and the opposite signed κ_W=−m/r_W² with this common Killing field; physically oriented exterior magnitudes are positive. Rescaling ξ by any common constant rescales both |κ|'s by the same factor and leaves their ratio invariant. One can equivalently recover these magnitudes from the local horizon regular coordinates and the standard linear zero of the metric lapse. No conventional unit normalization at infinity is assumed.

The analytic large-m area-gap functions themselves satisfy q=d²/16 exactly when the leading formula (4.6) is used as the parameter definition, and d∼m^(-2/3). For this prescribed family
    log(s/q²) = (4/b₀) log[d/(b₀+1)²]−4 log(d/4)
               = 2d[log(4/d)−1]+O(d² |log d|)>0
for every sufficiently small positive d. Here b₀=1+d/2+O(d²) and log[(b₀+1)²/4]=d/2+O(d²). Thus s>q², r_B²>r_W² and |κ_W|>|κ_B| on that true analytic-parameter family. More precisely s≈q² e^{δ} with δ=2d[log(4/d)−1]+..., so
    r_W²/(4m²)=e^(−δ)+q² e^δ,
    |κ_W|/κ_B = (1+q²)/(e^(−δ)+q² e^δ)
               =1+2d[log(4/d)−1]+O(d² log² d).
The ratio approaches one at large mass, preserving the published controlled limit. Its exact equality at finite m would require tuning q=e^{T_W}; the argument applies unchanged to any other parameter prescription failing that exact relation. We have not proved that the subleading numerically solved exact plaquette-area roots coincide with or differ from this relation; just knowing q∼d²/16 is insufficient to determine the sign at the displayed subleading order. This scope distinction is important.

## 2. A concrete no-common-stationary-regularity test for an actual 2D conformal probe

Take the two-dimensional radial quotient metric g₂=−F dx²+G dT² of the published solution, with no sphere area dilaton coupling. The usual 2D free massless conformal scalar of central charge c=1 is a definite test field on this metric; use its conserved renormalized stress tensor with trace R₂/(24π). This may be regarded as a new probe theory, not the literal dimensionally reduced 4D scalar with variable sphere area, so no claim of full 4D renormalized stress has been made. The local conformal stress anomaly/Schwarzian formula can be obtained from this trace and conservation (cf. the standard 2D conformal solution), and we use it below directly. 

Define a tortoise z by dz/dT=√(FG)/F on the interior interval (both F,G negative), and u=x−z, v=x+z. Then g₂=−F du dv, with Ω(T)=log|F|/2. The conformal stress equations from the trace/conservation integrate to
    <T_uu> = −(1/(12π))[(∂_u Ω)²−∂_u² Ω]+t_u(u),
    <T_vv> = −(1/(12π))[(∂_v Ω)²−∂_v² Ω]+t_v(v),
with mixed term fixed by the trace anomaly. The functions t_u,t_v encode the state; this expression is valid also in the sign-reversed conformal chart F<0 with log|F| (the product-sign does not change the two chiral conservation equations). Stationarity in the actual Killing coordinate x implies t_u',t_v'=0, hence two constants **on this connected interior chart**, since the geometric terms depend only on z and ∂_x=∂_u+∂_v. We need only this local connected interior, not a globally static spacetime or Euclidean construction.

Near a given horizon, write κ_s(T)=F_T/(2√(FG)), approaching the signed κ_s calculated above; Ω_z=κ_s(T), Ω_u=−κ_s/2, Ω_v=κ_s/2, Ω_uu=Ω_vv= (1/4) dκ_s/dz. Since κ_s is smooth through the original horizon in T, dκ_s/dz=κ_s'(T)F/√(FG). Thus the geometric part of each chiral component tends to −κ_h²/(48π). Furthermore its first-order term in T−T_h cancels: κ_s²=κ_h²+2κ_s,h κ'_s,h (T−T_h)+..., and κ_s'(T)F/√(FG)=2κ_s,h κ'_s,h (T−T_h)+..., so the remainder is O((T−T_h)²). Since F has a simple zero, this is O(F²). This precise cancellation is why matching the constant gives potentially finite null-frame stress there; we do not merely compare two finite coordinate components in divergent coordinates.

At BH, z→−∞, the two regular affine Kruskal-like horizon coordinates are U_B∝−exp(−κ_B u), V_B∝exp(κ_B v), with one or the other vanishing on its branch. At WH, z→+∞, use U_W∝exp(|κ_W|u), V_W∝−exp(−|κ_W|v). Local smoothness of the metric in these coordinates follows from F∼exp(2κ_s z) at each sign of κ_s, equivalently the nonsingular Eddington metric and nonzero surface gravity. For example at fixed finite complementary coordinate, a nonzero residual chiral constant gives
    <T_(U_h U_h)> ∼ [t_u−κ_h²/(48π)]/(κ_h² U_h²).
An actual regular state must make this residual vanish on its corresponding branch. The analogous constraint is necessary for V_h. This conclusion is about a coordinate-regular stress tensor; no assertion that satisfying these two constants automatically produces a global Hadamard state is needed.

Consequently being stationary and regular on **all branches of both bifurcate horizons** requires
    t_u=t_v=κ_B²/(48π)=|κ_W|²/(48π).
Absent the exact area equality in §1 this is impossible. If one chooses the BH two-branch regular constants t_u=t_v=κ_B²/(48π), at WH the regular affine null components diverge as
    [κ_B²−|κ_W|²]/[48π |κ_W|² U_W²]  (or V_W²).
On the analytic large-m family the coefficient (apart from U_W^-2) is
    −[d(log(4/d)−1)]/(12π)+O(d² log² d) .
Thus the coefficient becomes very small for macroscopic holes but the regular frame divergence at any finite unequal mass is not controlled by that smallness. Alternatively assign t_u=κ_B²/(48π), t_v=|κ_W|²/(48π); then the stress's selected U_B and V_W branches have matched constants, while the two other branches remain singular. The net chiral flux t_v−t_u=(|κ_W|²−κ_B²)/(48π) is nonzero, of order m^(-8/3)log m. These are exact local stress/regularity constraints; existence of such a stationary probe state with the prescribed values is not assumed. They preclude a global stationary regular thermal equilibrium, not time-dependent evaporating, incoming-radiation or generalized quantum states.

For the KMS interpretation specifically, the same nondegenerate horizon local Rindler scaling of a conformal scalar requires the inverse Killing temperature 2π/|κ_h| for regularity, equivalently the local flat-cone condition after imaginary Killing-time rotation. This also follows from matching the 2D chiral thermal constants t=π/(12β²) to the required κ²/(48π); both branches of a thermal state have the same t. Thus a single common-temperature KMS condition cannot meet both horizons. This is an observationally and physically sharper limitation than simply noting the two areas differ by an asymptotically tiny amount. It does not imply an obstruction for a nonstationary state, for tuned exactly equal radii, or necessarily for the full 4D dilaton-coupled field absent further derivations.

## 3. Conditional first-law audit with the authors' weighted energy

Use the finite lapse-weighted generalized energy E=m/G (as explicitly defined in [arXiv:2005.02309v3](https://arxiv.org/html/2005.02309v3) §IV.C); do not substitute the zero ordinary unit-lapse spatial charge. Keep γ,Δ fixed along the analytic parameter family, q=Q m^(-4/3) with Q constant. Then the actual BH area A_B=4π r_B²=16πm²(1+q²), and
    dA_B/dm=32πm(1−q²/3),      κ_B=m/r_B² .
Thus
    dE/dm − κ_B/(8πG)·dA_B/dm
         = 4q²/[3G(1+q²)] .
For finite m it is strictly positive. If one allows extra work terms associated with varying effective geometry, this can be exactly the corresponding correction; the calculation neither rules them out nor assumes their dynamics. If instead one postulates a first law with no extra work term, S required by dE=(κ_B/2π)dS must obey dS/dm=8π m(1+q²)/G, hence
    S(m)=4πm²/G−12πQ² m^(−2/3)/G+constant .
Its difference from A_B/(4G) is −16πQ² m^(−2/3)/G plus a constant. This is a conditional thermodynamic calibration of the specified family, not a microscopic entropy derivation nor a contradiction of the leading area law. The same point can be expressed directly as the exact work term above, which involves the actual varying δ_c. The primary new physical obstruction here remains the two-horizon thermal compatibility at finite m for the specified conformal probe.

Stock AOSHorizonTemperatureCompatibility checks the exact horizon-equality criterion, mass-dependent first-law finite algebra and incompatibility of unequal chiral constants. The geometry, expansion, anomalous stress conservation and affine regularity are analytical. The positive/negative small-m and exact nonlinear plaquette branches were not inferred.
