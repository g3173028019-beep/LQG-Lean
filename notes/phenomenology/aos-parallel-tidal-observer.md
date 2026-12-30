[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# AOS's finite curvature scalars do not bound the actual tidal force of ordinary captured nonradial observers uniformly in mass

Use the actual AOS effective geometry [arXiv:1806.02406v4](https://arxiv.org/html/1806.02406v4), its actual matched exterior/interior solution and macroscopic area-gap parameters (4.6), notation as in aos-radial-null-energy-budget.md. This result is about a **parallel-propagated rest-frame curvature** measured along actual freely falling observers, not about a polynomial scalar invariant of the geometry. The published mass-independent upper bounds on those scalar invariants are not disputed. Instead, their interpretation as uniform bounds on all physically encountered tidal forces has a concrete limitation even for observers with uniformly bounded initial local velocities in the low-curvature exterior.

Choose specific Killing energy e=1 and angular momentum ℓ=η m with fixed η=1 (more generally a fixed sufficiently small nonzero η) at the finite exterior areal radius r₀=4m. These are actual capture trajectories in the macroscopic AOS metric, not observers given divergent local boosts at the transition. On crossing the actual transition sphere, the parallel-propagated screen component in the plane perpendicular to the equatorial geodesic obeys
    R_{n u n u}|_* ∼ −4η²/(N_*² d²),       d=γ²δ_b²∝m^(−2/3),
with N_*²→N₀²=γ²Δ/(4π)>0. Its magnitude thus grows as m^(4/3) in the family of freely falling macroscopic observers, while the scalar curvature scales remain bounded in the model. There is moreover a fixed coordinate-T window about the transition in which the accumulated signed screen curvature integral in the **observer's proper time** diverges negatively like d^(-1)∝m^(2/3). The window duration itself shrinks like d. This is a limitation of the effective transition model for nonradial infall, not a proof that any fixed m spacetime is singular, not a solution of the full geodesic-deviation equation, and not a prediction of injury or damage to an actual material object.

## 1. Original matched geometry, ordinary captured observers and parallel screen

In the interior write the actual metric as
    ds²=−N²(T)dT²+a²(T)dx²+r²(T)dΩ²,
where C,D,r are the explicit AOS functions (2.22),(2.23) already used, s²=1−C²>0, D=s²+d. Thus
    N²=d r²/s²,        a²=4m² d s²/(r² D²).
At T=T_*=(log q)/2, q=γL₀δ_c/(8m), the true minimum radius satisfies r_*²=8m² q. With the area-gap asymptotics q/d²→1/16 and m²d³=γ²Δ/(2π) at leading order, C(T_*)→0 (the center T_c of D differs from T_* by o(1)). Hence
    r_*²∼m²d²/2,       N_*²∼m²d³/2→N₀²=γ²Δ/(4π),       a_*²∼8/d.
These are consequences of the published choice of quantum parameters, not independent scaling assumptions.

Consider the exact equatorial timelike geodesic (θ=π/2) with e=|K·u| and ℓ=r² dϕ/ds (proper time s; in this paragraph s is proper time, not the prior s²=1−C²). The Schwarzschild comparison outside has F≈1−2m/r uniformly from the outer horizon to r=4m, since this is a fixed r/m compact set and original macroscopic metric converges there (or directly from F(T) with 0≤T≤ln2+o(1)). Its radial timelike normalization is (see aos-physical-mass-redshift-and-geodesics.md)
    (dr/ds)² = f[e²/F−1−ℓ²/r²] .
For e=1 and ℓ=m, the exterior effective potential F(1+ℓ²/r²) is strictly below one all the way down from r=4m to the horizon for sufficiently large m: on this band its Schwarzschild comparison is bounded above by (1/2)(1+1/4)=5/8 plus o(1). Thus capture is a strict open condition for those data. At r=4m the actual measured static-frame Lorentz factor approaches √2 and the angular-frame momentum ℓ/r=1/4; the radial-frame momentum is finite and determined by timelike normalization. This is a uniformly bounded local initial velocity and not an arbitrarily chosen transition-frame boost. The crossing uses the regular Eddington-type coordinate form of the actual original metric (the spherically symmetric observer has finite constants e,ℓ), so it is the same timelike geodesic in the trapped part. Inside its exact normalization in the local orthonormal coframe is
    u^{hat0}=√(1+e²/a²+ℓ²/r²),       |u^{hat x}|=e/a,
    u^{hatϕ}=ℓ/r,                   u^{hatθ}=0,
    |dT/ds|=u^{hat0}/N .
In particular dT/ds never vanishes on the open interior; it passes through T_* without radial turning.

At θ=π/2 the polar unit vector n=r⁻¹∂_θ is orthogonal to the observer and **parallel propagated along the whole equatorial timelike geodesic**. Indeed its radial/T derivative cancels precisely the warped-sphere Christoffel Γ^θ_(Tθ)=r_T/r; along φ terms involving cotθ vanish at the equator; x has no mixed angular connection. The same reasoning works in the regular exterior horizon charts. Thus R_{n a n b}u^a u^b is a component of physical tidal acceleration on a parallel-propagated observer screen. It is not a coordinate component of a singular static orthonormal frame, nor a tetrad chosen independently at each clock.

## 2. Exact transition tidal contraction

In the natural interior orthonormal frame, using the sign convention R_{hat0 hatθ hat0 hatθ}=−r¨/r (dots denote derivatives with respect to interior homogeneous normal proper time N dT), the independent relevant components of a Kantowski–Sachs warped product are
    R_{0θ0θ}=−r¨/r,
    R_{xθxθ}=(ȧ/a)(ṙ/r),
    R_{ϕθϕθ}=(1+ṙ²)/r² .
These follow either by the standard orthonormal connection for the warped factors or the two-dimensional base plus sphere curvature identities; the mixed components entering this contraction vanish because the metric is diagonal, homogeneous and depends only on T. At the area transition h=(log r)'=0, h'=2, so ṙ=0 and r¨/r=2/N_*² exactly, independently of C. The radial mixed curvature therefore vanishes there, and the angular spatial component equals 1/r_*². Contracting with the actual u and parallel n yields precisely
    R_{nunu}|_* = −(2/N_*²)(1+e²/a_*²+ℓ²/r_*²)+ℓ²/r_*⁴ .
This is an exact local statement for all admissible mass/parameters and all equatorial observers reaching the transition. For the just constructed capture family ℓ=η m,
    ℓ²/r_*² ∼2η²/d²,        ℓ²/r_*⁴ divided by (ℓ²/r_*²)(2/N_*²) →0.
The latter ratio is N_*²/(2r_*²)→0, and e²/a_*²→0. It follows that
    d² R_{nunu}|_* → −4η²/N₀² = −16π η²/(γ²Δ) .
In the ordinary Riemann sign convention geodesic deviation on that screen is −R_{nunu}, i.e. a stretching sign for an initially aligned separation. In Planck units the observer-frame component diverges even though the frame-independent polynomial contractions of Riemann studied in AOS have fixed bounds in the macroscopic family. The mechanism is the dynamically acquired angular Lorentz factor ℓ/r_* ∼√2η/d: the conserved angular momentum of an ordinary captured ray scales with the horizon radius m, but the effective transition radius is only of order m^(1/3). This is a physical nonradial observation not addressed by bounding invariant scalars. Radial observers with ℓ=0 do not show the same enhancement.

## 3. A genuine short proper-time tidal pulse, rather than a pointwise large value

To assess the finite window, set ξ=T−T_* and consider fixed small |ξ|. Original functions converge uniformly with their finite derivatives on any such compact interval to the following scaled profiles:
    C→c=tanh(ξ/2),       h=tanh(2ξ),       N²→N₀² cosh(2ξ) cosh²(ξ/2),
    r²/(m²d²)→(1/2)cosh(2ξ),            d a²→8/[cosh(2ξ) sech²(ξ/2)].
The last expression also follows directly by substituting the limiting D=s²=sech²(ξ/2) into a². The exact radial derivative of the lapse is N_T/N=h+C D/(2s²)→h+c/2. Consequently
    R_{0θ0θ} = −[h²+h'−h N_T/N]/N²,
    R_{ϕθϕθ}=r^-2+h²/N².
The contribution from the x component u^{hat x}=e/a is asymptotically negligible in d² R_{nunu}: the radial mixed curvature stays bounded on this transition window from the same finite derivative formulas, while e²/a²=O(d). The bounded normal component with no ℓ factor is negligible too. Using the true u^{hatϕ} and u^{hat0} from normalization gives the complete leading profile
    d² R_{nunu}(ξ) →
      (2η²/cosh(2ξ)) · [3 tanh²(2ξ)−2+(1/2)tanh(2ξ)tanh(ξ/2)]
            / [N₀² cosh(2ξ) cosh²(ξ/2)] .
All quantities are uniform on fixed compact ξ ranges along the actual geodesic, not expansions at a single proper time with no neighborhood control. In particular on |ξ|≤1/8 we have |h|≤1/4, |c|≤1/16 and the bracket is <−3/2; thus the limiting profile is uniformly strictly negative there. The physical proper-time rate is
    d⁻¹ |ds/dξ| = N/(d u^{hat0}) →
                    N₀ cosh(2ξ) cosh(ξ/2)/(√2 |η|).
This follows from u^{hat0}∼|ℓ|/r and the displayed scaled radius/lapse. Its limiting profile is finite and strictly positive. Integrating over the actual geodesic segment with |ξ|≤1/8 yields a proper-time duration asymptotic to a positive constant times d, and a signed curvature integral
    d ∫_(segment) R_{nunu} ds → I_sc <0 ,
where I_sc is the ordinary finite integral of the two explicitly given limiting profiles. No issue of cancellation with the remote parts of the geodesic is involved; this is a specified bounded transition window, not a claim about integrated tidal sign over the entire worldline. Its magnitude is ≥c/d for large m by the strict sign. A full account of an initially given extended geodesic-separation vector would require solving the accompanying Jacobi equation (large curvature amplitude over shrinking duration may interact nontrivially); that has not been assumed here.

Finite stock AOSParallelTidalObserver checks the actual observer contraction, lapse derivative/curvature bracket, scale identity and explicit short-window negative margin. The geometric components, geodesic capture, screen parallel propagation, actual observer normalization and uniform limiting proper-time pulse are analytical.
