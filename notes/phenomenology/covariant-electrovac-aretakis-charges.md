[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual covariant electrovac effective LQG: quantum-corrected Aretakis horizon hair and a new internal de Sitter-type degenerate horizon

Primary [Yang, Zhang, Ma, arXiv:2503.15157v3](https://arxiv.org/html/2503.15157v3), 18 Sep 2025, Phys. Rev. D **112**, 064049, doi:[10.1103/rvm2-hwx9](https://doi.org/10.1103/rvm2-hwx9). We use the covariant effective electrovac Hamiltonian solution I (Eqs. (98)–(108)) and its real solution II with the stated choice of coupling functions X(μ)=Y(μ)=1 (Eqs. (114)–(131)). Both have actual reconstructed spacetime metric and electromagnetic potential and are distinct effective models. The source analyzes simple horizons in a large-mass/small-charge regime. Here select asymptotically flat Λ=0 and investigate exact degenerate-horizon scalar behavior, including the new quantum interior degenerate horizon of model I. These are independent physical tests of actual covariant LQG geometries, not another audit of the earlier EMG Hawking/QNM papers.

## 1. Actual geometries and invariant transverse normalization

Use m=GM, q²=GQ², quantum length ζ>0 and the source's
    f(r)=1−2m/r+q²/r², μ(r)=1+ζ² f(r)/r².
Its model I has ds²=−fμ dt²+dr²/(fμ)+r² dΩ² (107)/(108), and its model II with X=Y=1 has ds²=−f dt²+dr²/(fμ)+r² dΩ² (119)/(130)/(131). Both give the Coulomb potential Q/r; we consider a neutral minimally coupled massless *test* scalar, and do not assume the source has supplied its fully backreacted nonspherical effective constraint. The test field is defined by □_g φ=0 on these actual metrics. For RN extremality m=q>0 with r_H=m, f=(1−r_H/r)²≥0, μ≥1. Both exteriors r>r_H have timelike Killing ∂_t normalized at asymptotic infinity and degenerate outer horizon f=0.

To compare transverse derivatives invariantly, choose advanced Eddington–Finkelstein coordinates plus an affine radial null coordinate y, with y=0 at the horizon:
    model I: dv=dt+dr/(fμ), dy=dr;
    model II: dv=dt+dr/(f√μ), dy=dr/√μ .
Then both metrics take
    ds²=−A(y)dv²+2 dv dy+r(y)² dΩ² ,
where A_I=fμ, A_II=f. The vector ∂_y is null and affinely parametrized (Γ^a_yy=0) and g(∂_v,∂_y)=1, with ∂_v the asymptotically normalized Killing generator. This fixes its sign and scale invariantly once the outward radial orientation is chosen; additive y normalization is fixed at the horizon. Thus differences of charges below use identical physical transverse normalization, not arbitrary reparameterizations of areal radius. Use dimensionless η=y/r_H, τ=v/r_H, R(η)=r/r_H, k=ζ²/r_H². At the horizon R(0)=1, A(0)=A'(0)=0 with primes denoting η derivatives, and both models have A''(0)=2, R'(0)=1. Their leading near-horizon metric is the same AdS2×S² geometry with equal radius r_H. Higher transverse geometry differs.

For model I R=1+η exactly and
    A_I=η²−2η³+(3+k)η⁴−(4+6k)η⁵+O(η⁶).
For model II the exact affine coordinate ODE is
    R'=√(1+k (R−1)²/R⁴), R(0)=1 .
Solving the regular analytic Taylor equation gives
    R_II=1+η+(k/6)η³−(k/2)η⁴+(k+k²/120)η⁵+O(η⁶),
    A_II=η²−2η³+(3+k/3)η⁴−(4+2k)η⁵+O(η⁶).
These expansions follow exactly from the two original metrics, not an inferred horizon potential or replacement time coordinate.

## 2. Entire exact conserved angular hierarchy and first quantum-sensitive horizon charges

Let φ_lm be a separated spherical mode and ψ=r φ_lm. Direct evaluation of the curved-space test wave operator in the above null-affine coordinates yields
    2 ψ_{τη}+∂_η(A ψ_η)−U_l ψ=0,
    U_l=(A R')'/R + l(l+1)/R² .
For the horizon jets J_n(τ)=∂_η^n ψ(τ,0), write R_n[J] for the residual obtained by applying ∂_η^n to the spatial terms at η=0. Then
    2 dot J_{n+1}+R_n[J_0,...,J_n]=0,
    coefficient of J_n in R_n = n(n+1) A''(0)/2−l(l+1)/R(0)²
                              = n(n+1)−l(l+1) .
The coefficient follows by the product rule: the F ψ'' derivative contributes binom(n,2)A'' ψ_n, F'ψ' contributes n A'' ψ_n, and potential −U_l contributes −l(l+1)ψ_n at the horizon. All higher jets cancel because A=A'=0. In particular at n=l this highest coefficient is zero. For n=0,...,l−1 it is nonzero. Hence there is a unique conserved, time-independent, normalized linear combination of the form
    H_l=J_{l+1}+Σ_{j=1}^{l} c_j J_j
such that R_l+Σ_{j=1}^l c_j R_{j-1}=0. Existence and uniqueness follow by eliminating lower jet coefficients in descending order using the nonzero triangular diagonal. This gives the whole angular hierarchy for both exact covariant geometries, not merely a few computed charges. It realizes the geometric resonance condition identified in Aretakis, [arXiv:1206.6598](https://arxiv.org/abs/1206.6598), Proposition 3.2, A''=2K times the chosen scale; the new information here is the actual model-specific coefficients in the physical affine normalization.

For l=0,1,2 the exact normalized charges coincide in both models:
    H_0=J_1,
    H_1=J_2+J_1,
    H_2=J_3+2J_2.
At l=3 they first resolve the quantum geometry. The explicit derivative rows R_0,...,R_3 for l=3 are
    R_0=−12J_0,
    R_1=22J_0−10J_1,
    R_2=−56J_0+32J_1−6J_2,
    R_3(I) =(168−24k)J_0+(−96+24k)J_1+18J_2,
    R_3(II)=(168+4k)J_0+(−96+8k)J_1+18J_2.
Therefore
    H_3(I)=J_4+3J_3+(12k/5)J_2+(12k/5)J_1,
    H_3(II)=J_4+3J_3+(4k/5)J_2+(9k/5)J_1.
For l=4 the rows R_0,R_1,R_2 are −20J_0, 38J_0−18J_1, −104J_0+64J_1−14J_2 respectively; the remaining two are
    R_3(I) =(360−24k)J_0+(−240+24k)J_1+66J_2−8J_3,
    R_4(I) =(−1440+816k)J_0+(960−816k)J_1+(−264+120k)J_2+32J_3,
    R_3(II)=(360+20k)J_0+(−240+8k)J_1+66J_2−8J_3,
    R_4(II)=(−1440−272k)J_0+(960−160k)J_1+(−264+40k)J_2+32J_3.
Exact cancellation yields the further independent charges
    H_4(I)=J_5+4J_4+(60k/7)J_3−(200k/21)J_2−(80k/3)J_1,
    H_4(II)=J_5+4J_4+(20k/7)J_3+(64k/21)J_2−(56k/3)J_1.
In the classical k→0 limit they reduce to J_{l+1}+lJ_l as for extremal RN. The companion exact symbolic series script derives the rows rather than fitting numerical profiles. Lean checks the displayed finite cancellations. Their correction is physical in the specified normalized affine transverse derivative (equivalently the unique radial null geodesic direction normalized by the outer Killing generator). It distinguishes the actual model I and II even though the leading AdS2 radii, horizon areas and Coulomb potentials coincide. No claim is made that these horizon charges alone are externally measurable in a concrete astrophysical setting.

The conserved charges cannot all decay for smooth solutions with H_l≠0; this is an exact nondecay obstruction and the conservation law itself imposes no restriction on initial H_l. One may prescribe smooth characteristic data on a transverse null surface through the horizon with an arbitrary finite Taylor jet at its intersection; local linear hyperbolic characteristic existence and the derived horizon ODE then apply for the smooth evolved wave. The nonzero normalized leading functional is not identically zero on such data. For a solution with decay (or the weaker vanishing time-average needed below) of lower jets J_0,...,J_l and H_l≠0, the next differentiated equation n=l+1 gives
    2 dot J_{l+2}+2(l+1)J_{l+1}+lower terms=0,
    J_{l+2}/τ → −(l+1)H_l .
This follows by direct time integration: J_{l+1}=H_l−Σ c_jJ_j, and all lower terms have vanishing long-time averages under the stated condition. In particular l=0 has H_0 exactly conserved and J_2/τ→−H_0 if the time-average of ψ on the horizon vanishes. This is the Aretakis-type growth coefficient for the actual metrics, conditional on the lower-jet decay, not an independent theorem of Price-law decay for their entire black-hole spacetimes. Standard extremal-horizon theory guarantees the charge and nondecay alternative without such an exterior decay assumption; we do not claim generic full nonlinear backreaction or prove a global decay rate. This polynomial transverse horizon phenomenon is distinct from an exponentially growing exterior quasinormal mode.

## 3. New interior degenerate horizon from the actual model-I quantum factor

Now take 0<q<m (nonextremal RN charge and positive mass) in **model I**, not model II where a μ zero generally is a turning rather than Killing horizon. Its actual static metric F(r)=f(r)μ(r) has additional Killing horizons when μ(r)=0 and f≠0. Between RN horizons f<0. Write
    μ(r)=1+ζ² (r²−2mr+q²)/r⁴ .
The extrema satisfy
    μ_r=−2ζ²/r⁵ (r²−3mr+2q²).
Let r_c=(3m−√(9m²−8q²))/2. For 0<q<m this lies in (0,m); the critical identity 2q²=3mr_c−r_c² gives
    f(r_c)=(r_c−m)/(2r_c)<0 ,
so it lies strictly between the classical inner and outer horizons. The other stationary radius is outside this interval. At r_c, μ''=2ζ²(3m−2r_c)/r_c^5>0, a genuine minimum. Hence a new **double** quantum root occurs exactly at
    ζ_c²=2r_c³/(m−r_c)>0 .
For smaller ζ² there are no μ roots; for larger ζ² there are two μ roots in the trapped RN interval. This count follows from f/r² being positive outside the RN interval, zero at its ends, and having the unique negative minimum just found in it. At the threshold μ=μ'=0, and F=F'=0 while
    F''(r_c)=f(r_c) μ''(r_c)=−2(3m−2r_c)/r_c³<0 .
The advanced EF metric ds²=−F dv²+2dvdr+r²dΩ² is regular at this root and its Killing surface gravity F'/2 vanishes. Locally this is a degenerate Killing horizon, with F<0 on both sides nearby. The near-horizon scaling r=r_c+λρ, v=V/λ extracts the direct product of an r_c-radius two-sphere and
    ds²_2=+[(3m−2r_c)/r_c³]ρ² dV²+2dVdρ .
Its two-dimensional Ricci scalar is −F''(r_c)=2(3m−2r_c)/r_c³>0, so the local throat is **dS2**, radius L_dS²=r_c³/(3m−2r_c), not the ordinary extremal AdS2. In particular L_dS²<r_c². This follows from the exact metric and does not determine its global Penrose diagram or causal orientation, a separate issue.

The minimally coupled neutral scalar equation in this regular chart again has the horizon-jet hierarchy from §2, now with dimensionless η=(r−r_c)/r_c, τ=v/r_c, R=1+η and A''(0)=r_c² F''(r_c)=−2(3m−2r_c)/r_c. Consequently its highest residual coefficient becomes
    n(n+1) A''(0)/2−l(l+1)
      =−[(3m−2r_c)/r_c] n(n+1)−l(l+1).
For l>0 this is strictly negative at every n≥0, and for l=0 strictly negative for all n≥1. A time-independent finite linear pure-transverse-jet charge with top jet J_{n+1} would need this coefficient to vanish: its τ derivative has a nonzero J_n term and the lower jet derivatives cannot cancel it. An optional J_0 term cannot save this because the horizon characteristic equation does not eliminate dot J_0; its coefficient must vanish for an identity on all smooth solutions. Thus **no such higher multipole Aretakis-type finite conserved charge exists** at this new degenerate interior horizon; only the l=0 J_1 remains among this class. This contrasts directly with the exact integer resonance at the ordinary extremal outer horizon above. This is a local conservation-law result, not a proof that all perturbations are stable at the new horizon or that no other, nonlocal or time-dependent charges exist.

For the remaining l=0 monopole with H_0=J_1, if its lower jet has vanishing horizon time average then the next equation gives J_2/τ→[(3m−2r_c)/r_c] H_0: the signed leading polynomial transverse derivative reverses relative to the ordinary extremal horizon. This statement is along the chosen Killing generator orientation in the regular local EF chart and does not assume a global black-hole exterior decay theorem for an interior horizon. Existence of a regular local horizon and this charge is not a claim of globally accessible late-time data or complete interior extension.

## Proof status and scope

CovariantElectrovacAretakisCharges.lean checks finite exact cancellation of the ℓ=3 and 4 charges, root/curvature algebra and strict sign of the interior resonance obstruction. The exact symbolic script derives the source-metric Taylor series and rows. Affine coordinate construction, wave operator, triangular induction for all multipoles, root count, dS2 identification and conditional derivative growth are analytical. These are actual effective electrovac geometry and neutral test scalar results, not full quantum dynamics, all-matter Aretakis theorem or nonlinear stability proof. No external paper correction is alleged; the degenerate cases and explicit quantum-sensitive horizon observables extend the source's displayed metrics.
