[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact proper-time benchmark for the original Gaussian and Brown HLL continuum clocks: same transverse ruler, different invariant central Ricci histories

At Λ=0 take the smooth plane-symmetric data already used in the central Ricci wake: initially Euclidean three-metric, K_ij=−H(x)δ_ij, reflection about x=0, b=H(0)>0, a=H''(0). Put g=8πG, initial energy E=3H²/g, momentum j=2H'/g, and require |j|<E in the chosen domain. The reference fields and physical generative clocks are the original ones in [Han–Li–Liu, sec. 2](https://arxiv.org/html/2005.00883v3#S2.SS2). This note solves the continuum central observables on their smooth interval, not just at zero time. It requires neither a new Hamiltonian nor a changed matter stress law. Regular proper-time results below refer to actual continuum Einstein developments, not all-time convergence of graph quantum evolution.

Mark the center by the reflection plane and use proper time τ on its normal worldline, initially τ=0. Homogeneous transverse translations identify points on that plane. Write D(τ) for either transverse length per fixed initial marking. Write A_G,A_B for longitudinal material length per initial label at that center. In either model the observer has zero momentum at the center, hence measures the invariant four-dimensional Ricci scalar R=gE. Sideways matter flows need not vanish away from the plane. Our dimensionless slope parameter is α=a/b³; define s=∂_x(j/E)|₀=2a/(3b²).

## Shared transverse solution and exact Brown radial ruler

In synchronous plane variables ds²=−dτ²+A²dr²+B²(dy²+dz²), define W=B_r/A, dot=proper time derivative and prime=label derivative. Direct warped-product Einstein components give
    G^r_r=−(2 B̈/B + (Ḃ/B)² − (W/B)²),
    G_τr=−2(Ḃ'−ȦB'/A)/B,
    G^y_y=−Ä/A−B̈/B−ȦḂ/(AB)+W'/(AB).
Choose the synchronous normal of Gaussian material (spatial stress zero) or the local orthogonal comoving normal of irrotational Brown dust (spatial stress zero there). Plane symmetry makes the Brown timelike geodesics hypersurface-orthogonal locally: if their unit dual is f dt+h dx, Frobenius is automatic and the orthogonal time can be chosen proper by geodesicity. In both frames W=0 at r=0 while D(0)=1, Ḋ(0)=b. Therefore the *entire* transverse evolution is identical on their regular future intervals:
    D=(1+3bτ/2)^(2/3),  h=Ḋ/D=b/D^(3/2).
This comparison uses separate appropriate synchronous coordinates but a geometrically identical initial plane and initial proper-time normalization.

For Brown write v=j/E and Γ=(1−v²)^(-1/2) on the initial slice. In orthogonal comoving coordinates that slice is τ=T₀(r), with the initial proper radial coordinate r=x. Let n and e be the old normal and unit radial vector. The new normal and unit radius are Γ(n+ve) and Γ(vn+e). Since eB=0, nB=H initially, it follows that
    T₀'=-Γv,   A(T₀(r),r)=Γ,   W(r)=ΓvH,    Ḃ(T₀(r),r)=ΓH .
G_τr=0 makes W time-independent; G^r_r=0 makes m=B(Ḃ²−W²)/2 time-independent. These identities extend across W=0 without dividing the field equations by W. The initial formula gives m(r)=H(r)²/2. Equivalently this is the expanding planar pressureless branch Ḃ²=2m/B+W²; [Hellaby–Krasiński](https://arxiv.org/abs/0710.2171) give related planar dust geometry, but the matching to the originally tilted initial slice and the marked observable are derived here.

At the center m''=ba, W'=bs and T₀''=−s. Differentiate B(T₀(r),r)=1 twice: B₂(0)=bs for B₂=B_rr(τ,0). For s≠0 the identity B_r=AW gives A_B=B₂/(bs). Twice differentiating the true energy equation and changing time to D gives
    ∂_D B₂+B₂/(2D)=a/b+s²D .
Integration fixes the exact central Brown ruler. Conservation of rest mass, Γ=1 at the center, gives its exact scalar:
    A_B=D+[2s/(5b)](D²−D^(−1/2)),
    R_B=3b²/(D² A_B).
Synchronizing the comoving time differently on different Brown lines does not change the normal spatial length AT the center: the synchronization gradient vanishes there by reflection. At s=0 the formula follows by smooth dependence or directly from the linear case of the field equations, not by dividing by bs. For s<0 the central expression is regular only up to its first zero, if the development persists that far. It is a local worldline expression, not a global first-caustic assertion.

## An exact autonomous central Gaussian flow, rather than an unclosed Taylor hierarchy

In normal Gaussian material coordinates the spatial stress vanishes but there is a conserved momentum density. The x component of stress conservation is
    ∂_τ(AB²j_x)=0,   j_x=2H'(r)/(g A B²).
Thus G_τr=−g j_x yields Ẇ=H'/(A²B). Differentiating ONCE radially and using reflection gives, with U=W'(τ,0),
    U̇=a/(A_G²D),    U(0)=0.
The center equation G^y_y=0 is now just Ä_G+h Ȧ_G−h²A_G/2=U/D. Put A_G=D y(D), Z=U/b²; from the common initial metric and extrinsic curvature,
    (D^(5/2)y')'=D^(3/2) Z,   Z'=α D^(−5/2)y^(−2),
    y(1)=1,   y'(1)=0,  Z(1)=0.                         (1)
Primes in (1) are derivatives IN D. No spatial derivative of H beyond a is missing: U and the first expression for Ẇ exactly close the radial equations on this marked plane. Local smooth existence and uniqueness follow for y>0 by the ordinary differential equation; these equations hold in every regular plane Einstein development with the stated data. Neither a boundary PDE ansatz nor a slowly varying H is used here.

The energy flux through nearby rods cannot be discarded by setting j(0)=0 too early. Energy conservation at the center instead gives ∂_τ[g E A_GD²]=−2a/A_G². Thus
    R_G=3b²/(D³y) [1−(2α/3)∫₁ᴰ z^(−3/2)y(z)^(−2) dz].   (2)
As an independent Hamiltonian-constraint check, the same scalar is
    3b²/D³ + (2b²/D²)(y'−Z)/y .
Differentiate this expression multiplied by D³y with (1); it has the derivative and launch value of (2). For α=0 both developments reduce on the center to the shared ruler and R=3b²/D³. The homogeneous comparison cannot diagnose what physically distinguishes the two HLL matter prescriptions.

## Positive invariant difference over regular finite epochs at weak inhomogeneity

Choose any fixed 1<D_max<∞. Smooth parameter dependence of the regular analytic ODE (1) ensures a uniform expansion for all D∈[1,D_max] when |α| is sufficiently small; the unperturbed y is identically one. The comparison is at the SAME central proper time (equivalently the same continuously observed transverse scale), not at fixed trace of extrinsic curvature or at two unrelated values of the lapse.

Set x=√D. Write y_B=A_B/D=1+α B₁, y=1+αY₁+α²Y₂+⋯, Z=αZ₁+α²Z₂+⋯. Equation (1), zero initial variations and integration give
    B₁=(4/15)(x²−x^(−3)),   Y₁=B₁+(4/3)(x^(−1)−1),
    Z₁=(2/3)(1−x^(−3)).
At second order integrate Z₂'=−2D^(−5/2)Y₁ then (D^(5/2)Y₂')'=D^(3/2)Z₂. Let K₀, K₁ be the coefficients of the integral in (2), so K₀'=D^(−3/2), K₁'=−2D^(−3/2)Y₁, both with zero initial constants. The coefficient at order α of R_B−R_G vanishes identically, although the longitudinal rulers differ at that order. At order α², in units 3b²/D³, the coefficient is
    G=B₁²−Y₁²+Y₂−(2/3)K₀Y₁+(2/3)K₁
     =8(x−1)²(x³+2x²+3x+4)/(45x³).
These identities including the complete integrations are checked coefficient-by-coefficient, not by sampling of x, in CubicDustPlaneCentralFlow.lean. In particular G>0 at every strictly later proper time. More precisely the analytic scalar difference has factors α² and (x−1)²: its zero- and first-order gradient terms vanish identically as functions of x, and its launch scalar and first proper-time derivative match for all α. The normalized coefficient after dividing by both factors is positive with a positive minimum on [1,√D_max]. For small enough NONZERO |α| the TRUE nonlinear invariant difference is therefore strictly positive throughout 1<D≤D_max, not merely at sufficiently small τ. No unquantified perturbation estimate is being applied to arbitrarily long times or to a prescribed non-small α. The near-launch result
    ∂²_τ(R_B−R_G)|₀=(8/3)a²/b²
recovers 8H_*⁴/75 for the earlier cosine slice.

The result separates three observable cases on the same marked curve: the transverse ruler agrees exactly, the longitudinal marked ruler differs at first order in α, and the spacetime scalar differs at second order in α with a known shape over proper time. This supplies an exact continuum target for the original graph clocks. The established lattice statement from canonical-dust-central-ricci-wake.md is still the ordered second-time jet on regular graph preparations, not uniform all-time strong quantum convergence to (1) or (2).
