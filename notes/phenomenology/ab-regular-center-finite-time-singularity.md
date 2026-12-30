[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A locally naked finite-time central curvature singularity in the 2025 covariant dust model, even for regular marginally bound no-crossing clouds

Use exactly the Alonso-Bardaji local anomaly-free spherical Hamiltonian (5),(11),(12) of [arXiv:2410.20529v2](https://arxiv.org/html/2410.20529v2), published PRD 111,084023, the model's own matching-motivated conformal factor Ω²=1−2\barλm/r (35), and the invariant marginally bound κ=0 collapsing solution (36)–(39). Previous notes ab-local-dust-shell-crossing.md and ab-local-dust-energy-crossing.md showed possible shell crossings of initially regular clouds, which the author explicitly leaves open. Here there is **no shell crossing whatsoever**: take the simplest smooth mass profile m=L a x³ (initial true density described precisely below; §4 also treats exactly uniform physical density). Nevertheless the center develops a genuine scalar curvature singularity in finite dust proper time and an actual outward radial null geodesic has a finite-affine singular past endpoint there while staying locally untrapped. The issue is nonuniformity as m(x)→0: each fixed positive-mass shell reaches its nonsingular limiting radius only at infinite time, but this does not imply a regular **central worldline** for the whole spacetime. This directly limits a blanket statement of geodesic completeness or regularity of collapsing stars in this effective model. No claim is made about the full theory of quantum gravity, a strictly positive-mass punctured radial domain, or a complete global event-horizon visibility analysis.

## 1. Original Hamiltonian solution for a truly regular dust center

Take b=\barλ∈(0,1), c=1−b fixed, m(x)=L a x³ with a>0, r(0,x)=L x on a compact comoving interval 0≤x≤x_s. L is a physical length scale, x dimensionless. Choose 2a x_s²<1, so the initial cloud is untrapped. Set κ=0. These are genuine smooth constraint data as verified in the preceding marginal note: E^x=r², E^φ=r r'/√(1−2bm/r), sin²(λK_φ)=b c/(y−b²), y=r/(2m)>b, the collapsing sine branch, K_x from the diffeomorphism constraint and P_φ=√c m'. Initial E^x∼x², E^φ∼x, Kφ=O(x), Kx=O(1), Pφ=O(x²), with smooth ordinary polar center. The initial density from the original matter constraint is
    ρ(0,x)=3a√c L^-2 (1−2ba x²)^(3/2),
strictly positive and nonincreasing with x (it is **not exactly spatially uniform** because Q varies radially for this mass/initial-radius choice). Thus it is a homogeneous **mass profile relative to initial areal radius**, with density homogeneous to leading order near the regular center and smooth everywhere. The exact uniform-density extension in §4 has the same singularity and strict no-crossing property. The example does not depend on a large initial density gradient or energy variation: its p=xm'/m=3, K=0, and the exact criterion already proved implies r'>0 at every finite proper time of every nonzero shell. The boundary is comoving, κ=0, and can be matched to the same published vacuum model with m=L a x_s³ via the accepted conditions (28),(33)–(35). No thin shell or different spacetime constraint family is introduced. L can be arbitrarily macroscopic, making all initial curvature scales small.

The exact massless-pressure dust evolution in the paper is
    ṙ=−√c (1−2bm/r)√(2m/r),     ṁ=0,
    ds²=−dτ² + (r')²(1−2bm/r)^(-3) dx²+r²dΩ² .
With y=r/(2m)>b, integrate it exactly as in Eq.(38):
    τ₀(x)−τ=(2La x³/√c) I(y),
    I(y)=(2/3)y^(3/2)+2b√y+b^(3/2) log[(√y−√b)/(√y+√b)] .
The initial y₀=(2a x²)^(-1) diverges at the center. The integration function has the expansion, with differentiated remainders from this explicit elementary expression,
    τ₀(x)=(2La x³/√c) I(y₀)
           =τ_c + A x²+O(x⁴),
    τ_c=2L/[3√(2a c)]>0,      A=4La b/√(2a c)>0 .
Every positive shell takes infinite τ to approach y=b, but small shells have τ₀(x) tending to the **finite** center time τ_c (the integration function is not that individual infinite arrival time). The positive coefficient A is decisive for the causal ordering near the central event.

## 2. Invariant curvature on the initially regular center worldline, at and after τ_c

Use the **actual** spacetime scalar from the PDF Eq.(40) at κ=0, independently derived directly from the metric in ab_dust_crossing_replay.py:
    R=6bm²/r⁴(3+b−16bm/(3r))
       +(m'/r²r')[2+10b−12z(1+3b−4z)],      z=bm/r .
Its label b is the same constant as in the exact original scalar-sector Hamiltonian, not a rescaled Planck regularization. 

For every fixed 0≤τ<τ_c, since τ₀−τ tends to a fixed positive constant, I(y)~const·x^-3; using I=(2/3)y^(3/2)(1+O(1/y)) and differentiating its inverse yields
    r(τ,x)=L S(τ) x [1+O(x²)],    r'(τ,x)=L S(τ)[1+O(x²)],
    S(τ)=[(τ_c−τ)/τ_c]^(2/3).
This is an ordinary smooth polar center at each such time: Q=1−O(x²), metric area and proper radial derivatives agree at x=0, dust density finite. It is not initially singular. The central Ricci limit obtained from the actual scalar is
    R(τ,0) = 6a(1+5b)/(L² S(τ)^3)
            = 4(1+5b)/[3c(τ_c−τ)²].
Indeed the first vacuumlike term vanishes as x², z→0, and m'/r²r'→3a/(L²S³). The spatial metric has holonomy-dependent O(x²) corrections, so one must not set the curvature at the center by using only the leading spatial line element or an assumed flat homogeneous Friedmann scalar. The displayed value comes from the true metric scalar. The central comoving timelike curve (the fixed point of the rotations, extend in local regular Cartesian coordinates for τ<τ_c) is a geodesic because N=1, zero shift, and ∂τ is geodesic. Its proper time to τ_c is finite and a scalar diverges along it. Thus it cannot have a smooth C² extension through its endpoint. This alone is a central curvature singularity despite the nonsingular limiting surface of every **positive** shell.

There is an independent spatial approach to the same event, useful for its causal nature. At exactly τ=τ_c,
    I(y) = [2b/√(2a)] x^-1 [1+O(x²)] ,
so
    y∼Y x^(-2/3),     Y=(3b/√(2a))^(2/3),
    r∼C x^(7/3),       r'∼(7/3) C x^(4/3),     C=2La Y .
The derivative is obtained directly from I' y' and the explicit expansion of τ₀, not merely differentiation of an unqualified little-o. Consequently
    m'/r²r' ∼ (9La/(7C³)) x^-4 ,
while m²/r⁴=O(x^(-10/3)), z=O(x^(2/3)). Hence
    R(τ_c,x) ∼ [18 La(1+5b)/(7 C³)] x^-4 .
The true dust density similarly diverges as √c times the above gradient ratio, since Q→1. At the same time y→∞, so all sufficiently near but noncentral shells are **untrapped** at this event. Their areal collapse is still far from their own limiting radius y=b. There has been no shell crossing: in this example the already-proved p=3 criterion holds strictly.

For fixed τ>τ_c and x→0, I(y) instead tends to negative infinity of order x^-3. The explicit near-b behavior I(y)=b^(3/2) log(y−b)+const+O(y−b) implies y−b=O(exp(−c₁/x³)) for some c₁>0; differentiated errors remain exponentially small times powers of x. Then r∼2bm, r'∼2bm', and the actual scalar gives
    R(τ,x) ∼ (9−5b)/(8 b³ m(x)²) ∝ x^-6 .
This agrees with the source's limiting Eq.(41) for each individual shell, but here the limit is towards the center across shells at a **finite fixed τ**, not τ→∞ at fixed positive mass. The actual dust density tends to zero because of the exponential Q^(3/2) factor even though the effective geometric scalar diverges. These different limiting operations explain why the per-shell singularity removal does not establish regularity of the full central spacetime.

## 3. Locally outward radial null geodesic with singular finite-affine past endpoint

The apparent horizon y=1 on a given positive shell is reached at
    τ_H(x)=τ₀(x)−(2La x³/√c) I(1)=τ_c+A x²+O(x³).
Thus the singular central time occurs strictly before its near-center trapping horizon; that alone does not prove local nakedness, so construct the actual outward null branch. Let
    a_rad(τ,x)=r'/(1−2bm/r)^(3/2)>0 .
In this synchronous comoving chart an outgoing radial null curve solves dτ/dx=a_rad(τ,x). Seek a curve from (τ_c,0) in a wedge 0≤τ−τ_c≤M x^(7/3), where M>C is fixed. Uniformly in that wedge (for each small x),
    τ₀(x)−τ=A x² [1+O_M(x^(1/3))]>0,
    I(y)= [2b/√(2a)] x^-1[1+O_M(x^(1/3))],
    r=C x^(7/3)[1+O_M(x^(1/3))],   r'=(7/3)C x^(4/3)[1+O_M(x^(1/3))].
For the last derivative use the exact relation at fixed τ:
    I'(y)y'=(√c/(2La))[τ₀' x^-3−3(τ₀−τ)x^-4],
which has leading term −[2b/√(2a)] x^-2 uniformly on the wedge; I'~√Y x^-1/3. Thus Q=1+O(x^(2/3)) and a_rad=(7/3)C x^(4/3)[1+O_M(x^(1/3))], all for the true local dust geometry. 

For any decreasing sequence x_j→0 start the smooth outgoing solution at τ(x_j)=τ_c and integrate outward. For sufficiently small fixed x upper bound, the derivative of the upper barrier τ_c+M x^(7/3) is strictly greater than a_rad on it; the solutions remain below that barrier by first-contact comparison and above τ_c because a_rad>0. The bound a_rad=O(x^(4/3)) gives equicontinuity when extending each solution as τ=τ_c for x≤x_j. By compactness choose a uniformly convergent subsequence; on compact x>0 the metric coefficients are smooth (no shell crossing), and dominated convergence of the integral equation proves the limit solves the actual null equation. The uniform leading coefficient then gives
    τ(x)−τ_c ∼ C x^(7/3) >0 .
Since x^(7/3)=o(x²), this entire small outgoing segment lies before τ_H(x) and remains in the untrapped region. The geometric scalar along it has the same leading x^-4 divergence by the uniform estimates above. 

This null curve is a radial pregeodesic because the radial Lorentzian two-metric has a one-dimensional null direction and the angular coordinates are constant. It also has a finite **affine** past endpoint. To show this rather than relying on comoving coordinate time, k^τ=dτ/dλ for an affine parametrization solves
    d log k^τ/dx = −∂τ a_rad
from the τ geodesic equation Γ^τ_xx=a_rad ∂τ a_rad and k^x=k^τ/a_rad. In the entire wedge along the outgoing solution, use exact ṙ=f(r,m)=−√(2cm/r) Q. With m∼x³ and r∼x^(7/3),
    f=O(x^(1/3)),     f_r=O(x^-2),     f_m=O(x^(-8/3)),
    ṙ'=f_r r'+f_m m'=O(x^(-2/3)).
Also Q̇=2bm ṙ/r²=O(x^(-4/3)). Therefore ∂τ a_rad=ṙ' Q^-3/2−(3/2)r' Q^-5/2 Q̇=O(x^-2/3), integrable towards x=0. For any fixed positive normalization, k^τ has a finite nonzero limit there. The affine-parameter distance is ∫_0^{x_*} a_rad/k^τ dx<∞. The diverging scalar forbids a C² regular extension of this past endpoint.

We call this a **locally naked** central singularity: a future outgoing null ray with finite affine past endpoint at the singularity enters a regular untrapped neighborhood. No claim is made that it escapes to a far external observer or bypasses the global event horizon of the completed star, which would require a separate global integration and choice of matching domain. This is already a genuine physical failure of blanket regularity/completeness for allowed smooth center data of the local effective dust theory. It is not the ordinary shell-crossing restriction expressly left open by the authors, and it is compatible with their per-shell infinite-time approach and curvature bounds at fixed positive m. The paper's Eq.(41) itself depends on m^-2 and therefore must not be interpreted as uniform when the actual inhomogeneous mass function tends to zero at a regular center. Our counterexample controls precisely that missing double limit.

Stock ABCentralFocusObstruction checks finite powers and scalar coefficient algebra; the regular-center reconstruction, implicit asymptotic and differentiated bounds, null barrier/compactness argument and affine-geodesic continuation are analytical. No modification of the source's actual Hamiltonian, arbitrary singular initial center, or finite-box simulation is used.

## 4. Independent 3+1 central scalar computation and strictly constant physical-density example

Neither Eq.(40) nor the earlier warped-product derivation is needed for a separate curvature check on the central geodesic. At fixed τ<τ_c the regular polar expansions from the exact ODE are
    r=L S x+O(x³),     Q=1−2ba x²/S+O(x⁴),
    dℓ=(r'/Q^(3/2)) dx,   dr/dℓ=Q^(3/2) .
Thus the spatial scalar curvature of the warped spatial metric dℓ²+r²dΩ² is
    R₃=2(1−Q³)/r²−4 r_{ℓℓ}/r,
    r_{ℓℓ}=(3/2) Q² dQ/dr .
At the center 1−Q³=6ba x²/S+O(x⁴), dQ/dr=−4ba x/(L S²)+O(x³). Therefore
    R₃(τ,0)=36ba/(L² S³) .
The lapse is one and shift zero. The exact regular extrinsic curvature becomes isotropic with eigenvalues −Ṡ/S (conventional sign) at the center, and the spatial derivatives of the lapse vanish. The 3+1 scalar identity thus adds 6(S̈/S+Ṡ²/S²), not the scalar of a presumed spatially flat spacetime. Since S=[(τ_c−τ)/τ_c]^(2/3), the temporal contribution is 4/[3(τ_c−τ)²], while the spatial one is 8b/[c(τ_c−τ)²]. Their sum agrees independently with
    R₄(τ,0)=4(1+5b)/[3(1−b)(τ_c−τ)²] .
In particular the true regular center is not lost by the chosen coordinate transformation. The central geodesic has finite proper time and the scalar obstruction to a C² extension follows without using the paper's formula for Ricci.

The same result also holds for an **initially exactly uniform physical dust density**, with strictly ordered shells throughout. Use the exact profile construction of the corrected ab-local-dust-energy-crossing.md with b=1/2, and choose any one of the positive D in its contraction interval; it is enough to take a sufficiently small but fixed positive star radius x_s where the following analytic asymptotics control the whole interior. Put K=0 everywhere (no velocity variation). Write
    m=L x³ P(x),   P(x)=a+d x²+O(x⁴),   a=D/3>0 .
Uniform actual density fixes both leading coefficients directly:
    D=(3P+xP') (1−2b x²P)^(3/2)
      =3a+(5d−9ba²)x²+O(x⁴) ,
so d=9ba²/5. Initial y₀=[2x² P(x)]^-1 and
    p=xm'/m=3+(18/5)ba x²+O(x⁴).
From the exact previous marginal criterion (ab-local-dust-shell-crossing.md),
    p_crit(y₀)= y₀/[F(y₀)(J(y₀)−J(3b))] .
Using J(y)=y^(3/2)/3−b√y+O(y^-1/2), y/F(y)=y^(3/2)+b√y+O(y^-1/2), one obtains p_crit=3+12b/y₀+O(y₀^-3/2)=3+24ba x²+O(x³). Hence for all sufficiently small x>0, p<p_crit by a strict order-x² margin. Take x_s inside this range with 2m/r₀<1. Then every shell of this finite cloud has r'>0 at every finite proper time, and the same exact matching applies at x_s. L is independent of this dimensionless choice and may be made arbitrarily large; the finite initial curvature scales with L^-2. This is a genuinely uniform-density, regular, constraint-satisfying star with no shell crossing.

The exact integral time profile for its m(x) becomes
    τ₀(x)=τ_c + A_* x²+O(x⁴),
    τ_c=2L/[3√(2ac)],    A_*=(51/10)ab τ_c>0 .
To see this, substitute P(x) into Eq.(38): the leading constant factor is τ_c(P(x))=2L/[3√(2cP(x))], while the subleading holonomy term relative to it is 6bP(x)x². The uniform density correction changes the net coefficient to 6ba−d/(2a)=(51/10)ba. All remainder estimates and their derivatives follow from the convergent analytic P and explicit primitive I. The key positive x² time offset is therefore **not** caused by a nonuniform initial physical density. The proof of §§2–3 uses only m=L a x³[1+O(x²)] with differentiable analytic remainder and a positive A in the time offset. Substituting A_* gives the same central geodesic R₄(τ,0), the same critical and ray exponents r∼C_* x^(7/3), R₄∼constant·x^-4, the same affine estimate ∂τ a_rad=O(x^-2/3), and the same untrapped local outgoing null ray. Explicitly use Y_*=[3√c A_*/(4La)]^(2/3), C_*=2La Y_* in place of Y,C, and the exact derivative of I=√c(τ₀−τ)/(2m) adds only lower-order terms from P'. For τ>τ_c fixed, I tends to −∞ of order x^-3 as before and the geometric scalar behaves as x^-6. This proves the stronger statement with exact physical uniformity, not just a coordinate mass density.

## 5. Exact source-claim scope and independent Darmois junction check

The primary version is [arXiv:2410.20529v2, 04 June 2025](https://arxiv.org/html/2410.20529v2), [PDF](https://arxiv.org/pdf/2410.20529v2), the published PRD 111,084023 article. The Introduction describes a complete collapsing star and calls the resulting spacetime geodesically complete. §III.3 following Eq.(35) explicitly repeats geodesic completeness. §IV.1 computes the finite per-shell boundary curvature in Eqs.(40)–(41), then requires ordinary GR regularity of the center at least on a finite interval in the past and sets aside shell crossing. §VII describes the complete regular star plus vacuum and resolution of the GR singularities. The explicit radial geodesic analysis in §V.1 is for the **vacuum exterior** of the star, and the infinite time Eq.(38) calculation is for fixed positive-mass matter layers. These local results remain exactly valid here. What fails is the broader implication that regular past center plus the proposed conformal-factor choice and matching ensure a wholly nonsingular or complete collapse spacetime. A punctured domain with x>0 that excludes the center has a different completeness problem; our regular positive-density stellar initial data explicitly include the ordinary center for τ<τ_c and exhibit an invariant finite-parameter obstruction. No prior error about the positive-mass boundary or vacuum geodesics is required.

For independent junction verification in the actual model, the exterior diagonal Eq.(15) with Ω²=Q has metric coefficients F_v=(1−2m/r)/Q, G_v=1/[Q²(1−2m/r)], and F_v G_v=Q^-3. In the initially untrapped region a normalized inward radial vacuum geodesic with Killing energy E=1 satisfies
    ṙ²=(1/F_v−1)/G_v=Q² (1−b) 2m/r,
exactly the interior comoving matter boundary evolution. The appropriate nondiagonal exterior Eq.(53) extends the same geodesic across the trapping horizon; our central obstruction is local and does not require going through that horizon. The first fundamental forms agree, as do the time-directed second fundamental forms, both zero because these are geodesics. The outward unit normal derivative on the exterior at the boundary is the positive square root of (∇r)²+ṙ²=Q³. On the no-crossing interior it is exactly r'/a_rad=Q^(3/2). Thus the angular second fundamental forms agree as well, reproducing Eq.(34). There is no distributional thin shell, altered exterior theory, or free infalling trajectory parameter hidden in this counterexample. A finite density jump to vacuum is allowed by these junction conditions (the finite curvature discontinuities are stated in §III.3).

The two finite-parameter failures are distinct: the regular central timelike geodesic cannot be future C²-extended, while the outgoing actual radial null geodesic has a singular finite-affine past endpoint (only local nakedness, no global escape claimed). Both are established without encountering r'=0 on a nonzero shell. In these specific source solutions the no-crossing condition and stated past regular center thus do not rescue the complete-star claim. All continuous estimates, analytic fixed-point/expansion, warped geometry, matching and geodesic existence are analytical; the added Lean lemmas verify finite coefficient and rational inequalities only.
