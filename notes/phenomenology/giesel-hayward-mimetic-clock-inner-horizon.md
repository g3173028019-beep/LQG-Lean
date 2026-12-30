[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Nonbouncing Hayward class II∩III effective star: finite-affine outgoing inner horizon and divergence of the physical mimetic clock

This is a distinct obstruction from the symmetric bounded-polymerization vacuum caustic. In the actual unbounded monotone polymerization Hayward example of Giesel–Liu–Singh–Weigl, [arXiv:2405.03554v1](https://arxiv.org/html/2405.03554), 06 May 2024, published [PRD 111,064064 (2025)](https://doi.org/10.1103/PhysRevD.111.064064), §4.2 Eq.(80) and Table 2 reconstruct an actual local class II∩III mimetic Hamiltonian and an arbitrary-mass marginal collapse solution. We demonstrate a genuine regular-center **no-crossing** homogeneous nonbouncing star can be normally matched to their same Hayward vacuum; the physical scalar clock carried by that exterior nevertheless fails to extend continuously across its outgoing inner horizon, although a metric-only regular analytic extension there exists. A finite-affine future null geodesic has divergent measured frequency in the original clock congruence. This is a limitation of the selected stationary ingoing mimetic-clock solution's completeness, not a refutation of the regular metric curvature or a claim about all possible Hayward metric extensions.

## 1. Actual model, exact no-crossing homogeneous interior and Darmois matching

Choose α>0 in the source's Hayward reconstruction with monotone unbounded polymerization, from Eq.(80)
    G(r)²=r_s r²/(r³+α² r_s),   r_s=2G_N m>0 .
The source's general marginally bound solution (53), Table 2 yields for each shell in the collapsing branch the exact local equation
    ∂t R(t,x)=−G(R;M(x))
             =−R/√[α²+R³/(2G_N M(x))] .
This is obtained directly from the original reconstructed Hamiltonian relation and classical compatible LTB condition; it is not a substitution of a separate GR matter equation. At positive r the vacuum in the physical ingoing mimetic time T=t has the ordinary nondegenerate Painlevé form obtained from the source LTB metric via dr=R_z(dx−dt):
    ds²=−f(r)dt²+2G(r)dt dr+dr²+r²dΩ²
       =−dt²+[dr+G(r)dt]²+r²dΩ²,
    f=1−G²=1−r_s r²/(r³+α²r_s) .
The original scalar T=t is the normalized geodesic clock. Its future unit flow is u=∂t−G∂r, with u_μ=−∂_μ T.

Choose a fixed finite comoving star radius x_s>0 and regular homogeneous mass profile M(x)=m(x/x_s)³ for 0≤x≤x_s. The exact separable solution has R(t,x)=(x/x_s) r_surf(t), obtained from the source's Table 2 solution with a common integration time s(x)=constant. Its boundary radius evolves as
    ∂t r_surf=−r_surf/√[α²+r_surf³/r_s] .
For every finite t, r_surf>0 and R'=r_surf/x_s>0, so there is no shell crossing anywhere in this ordinary homogeneous cloud. Its physical interior metric is the flat FLRW warped form with scale r_surf/x_s and regular origin. At late proper time r_surf(t) tends to zero exponentially, not at finite t: integration of the exact ODE gives t=−α log r_surf+constant+O(r_surf³). Near the center spatial geometry is smooth and the limiting metric stress approaches a de Sitter form with finite curvature; the paper's nonbouncing limiting-curvature result is not at issue.

The star surface is comoving, with continuous T=t and mass parameter m on both sides. The induced geometry is h=−dt²+r_surf(t)²dΩ² in the interior. Its trajectory in the vacuum PG chart satisfies ṙ_surf=−G(r_surf) and hence is precisely a geodesic integral curve of u, giving equal induced metric and zero time-directed normal acceleration. The outward unit normal derivative n(r) is 1 in the interior (r'/√g_xx=1) and also 1 on the vacuum boundary (unit outward radial vector ∂r in the proper-time PG slices). Therefore the angular extrinsic curvature r_surf γ_AB agrees. The standard geometric Darmois matching is satisfied through both ordinary horizons with this same scalar clock; it is the usual OS-type homogeneous-to-vacuum construction recognized by the source §5 and it follows from the actual marginally bound solutions. This check establishes no distributional metric shell; no separate statement about all conceivable higher-derivative matter matching conditions is required for our vacuum-ray obstruction, which also stands independently in the standalone vacuum. The chosen star furnishes a specific associated collapse geometry with no inner shell singularity preempting the exterior ray.

## 2. Two simple horizons for a finite mass range, and a trapped outgoing ray

The horizons solve f=0, equivalently
    P(r)=r³−r_s r²+α² r_s=0 .
For positive r, P has its unique minimum at 2r_s/3, where
    P(2r_s/3)=r_s(α²−4r_s²/27).
Therefore for r_s>(3√3/2)α there are two simple positive roots r_-<2r_s/3<r_+, with f<0 between them. The inner root is simple, f'(r_-)<0. Define its positive surface gravity magnitude
    κ_-=−f'(r_-)/2=(2r_s−3r_-)/(2r_s r_-)>0 .
Here P'(r)=r(3r−2r_s) and at a horizon its denominator r³+α²r_s equals r_s r², giving the explicit formula. Both horizons are regular metric surfaces of the analytic stationary f(r).

Take a large enough star of this mass, with initially r_surf>r_+. Its boundary monotonically crosses both finite-radius horizons in finite proper time (G=1 here), then remains at r_surf<r_-. At a finite t_i after that, choose a future **outgoing relative to the physical PG flow** radial null ray at r_i∈(r_-,r_+). Its tangent is proportional to u+n where n=∂r is outward orthogonal to u. Thus exact null equation in physical time is
    dr/dt=1−G(r)<0
in the trapped interval; the outward relative ray moves down in areal radius, as it should. It never intersects the inward comoving star boundary, which at all subsequent times stays strictly below r_-. The ray is entirely vacuum for its future evolution. In particular this is not a ray whose endpoint has to be extrapolated through an uncertain interior weak shell solution. Near the inner horizon from above,
    G(r)=1+κ_-(r−r_-)+O((r−r_-)²) ,
so this outgoing ray monotonically approaches r_- with
    r−r_- ∼ C e^(−κ_- t),    C>0 .
The physical scalar clock t therefore tends to positive infinity along the approaching ray. The exponential approach follows by integrating the exact scalar ODE and its simple zero.

## 3. Affine parameter and invariant photon frequency divergence

In this original stationary vacuum the conserved Killing energy of the radial null tangent k=dx/dλ is
    E_K=−g(∂t,k)=f dt/dλ−G dr/dλ .
For the outgoing PG null characteristic dr/dλ=(1−G) dt/dλ, this simplifies exactly:
    E_K=[1−G²−G(1−G)] dt/dλ
        =(1−G) dt/dλ=dr/dλ .
In the trapped region E_K is strictly **negative** for the future oriented outgoing ray, since the static Killing vector is spacelike there. Put e=−E_K>0. Then
    r−r_-=e(λ_*−λ),
with finite future affine endpoint λ_*. This is a genuine finite affine interval, not just finite coordinate radius. The physical clock observer's photon frequency has scalar value
    ν=−g(u,k)=k^μ∂_μ T=dt/dλ=e/(G−1)
on the actual ray. Combining the simple-root expansion with the affine relation gives
    ν ∼ 1/[κ_-(λ_*−λ)] → +∞ ,
and hence
    T=t ∼ −(1/κ_-) log(λ_*−λ)+constant .
This is a physical-frequency divergence relative to the specific actual reconstructed mimetic clock flow, invariant under a regular spacetime coordinate change. The amplitude depends on affine rescaling convention but the divergence and the logarithmic clock obstruction do not. It occurs while all metric scalar curvature invariants remain finite at r_-, since the source's static f is analytic at that positive radius.

To see explicitly that a finite tangent and metric continuation exist without the clock, use local static time 𝒯 and tortoise r_* defined by dr_*/dr=1/f on the trapped region. The physical ingoing scalar relates by t=𝒯+∫G/f dr. Outgoing Eddington coordinate u_out=𝒯−r_* gives the metric
    ds²=−f du_out²−2 du_out dr+r²dΩ² .
This is smooth nondegenerate across the simple inner horizon. Our outgoing ray has u_out constant, r affine linear and a finite nonzero tangent there, so this is indeed a regular geometric extension of that null curve. The singular behavior of the actual physical scalar is visible directly:
    T=u_out+∫(1+G)/f dr=u_out+∫ dr/(1−G),
and the integral diverges logarithmically at r_- from the trapped side. The norm ∇T·∇T remains −1 within the original physical solution; this fact does **not** imply that the gradient vector has a continuous extension across a regular Lorentzian boundary. Its contraction with the smoothly extended finite affine tangent k diverges, which is an invariant obstruction to extending dT continuously. Even if only scalar shift-invariant derivatives of T are regarded as physical, this divergent contraction cannot be removed by a finite shift of T or a smooth coordinate reparametrization. A continuous real scalar T itself is already impossible along the same curve. A replacement outgoing clock chosen on another patch would be a different scalar field and would require its own junction/compatibility analysis, not a regular extension of this original ingoing mimetic configuration.

## 4. Meaning of the result

The Hayward metric can have a regular center and an analytic metric-only extension across both simple horizons. The source demonstrates that it can be reconstructed as an effective covariant mimetic model with unbounded monotone polymerization and bounded limiting curvature mechanism, and constructs its nonbouncing marginal dust collapse. Our result respects that geometric regularity and even supplies a specific no-crossing stellar interior with normal geometric matching. What fails is the inference of a regular **complete physical-clock solution** across its outgoing inner horizon from the bounded geometric curvature alone. The finite-affine ray resides entirely in the actual vacuum exterior after the regular interior boundary passes below r_-, so arbitrary bad matter profiles or weak shock prescriptions are not the origin of this obstruction. A metric extension accompanied by a discontinuous or replaced mimetic scalar, or a different dynamical effective model resolving the inner horizon, would need separate physical justification. The statements here are confined to the actual future ingoing clock branch and the mass range with two simple horizons; no claim is made about the extremal case, low-mass horizonless models, a generic fully nonlinear instability, or all LQG.

Proof status: stock GieselHaywardClockInnerHorizon checks finite exact mass-threshold and outgoing Killing energy algebra. The actual matched homogeneous ODE, horizon root monotonicity, affine/null solution, scalar frequency divergence and metric-only Eddington extension are analytical, no full build or large PDE simulation.
