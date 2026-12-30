[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Generic regular positive-density AB center: finite-time collapse, exact energy-independent curvature and strong timelike tidal singularity

The previous specific matched no-crossing AB clouds already disprove blanket regularity of stellar collapse in the 2025 model while preserving its fixed-positive-mass shell results. Here show a stronger local fact: **generic smooth initially strictly infalling positive-density centers of the actual local covariant AB dust solution have a finite-proper-time strong curvature singularity**, independent of their central nonmarginal energy slope, if regular evolution is available up to this central endpoint (possible earlier shell crossing elsewhere is not excluded). The conclusion follows from the exact physical metric and original dynamics, not a presumed GR/FLRW metric. Positive fixed masses still have the source's infinitely delayed limiting radius. Source: Alonso-Bardaji, [arXiv:2410.20529v2](https://arxiv.org/html/2410.20529v2), Eqs.(16)–(18),(35)–(39), 04 June 2025, PRD 111,084023.

## 1. Exact limiting dynamics of a regular center

Take b=\barλ∈(0,1), c=1−b, comoving x≥0, physical initial radius r₀=Lx. The ordinary smooth positive-density center under consideration has
    m(x)=L x³ P(x²), P(0)=a>0,
    K(x)=κ/Q=x² H(x²), H(0)=k (real),
with sufficiently smooth P,H near zero and Q=1−2bm/r. The invariant K derives exactly from (37) as in ab-local-dust-energy-crossing.md; its derivation by ∂τ(κ/Q)=0 does not require K≥0. These profile orders are natural, not singular center choices: finite positive physical density with ordinary smooth polar parity gives m∼x³, and spatial regularity implies (dr/dℓ)²=Q³(1+K)→1, hence K(0)=0, with even smooth expansion. We impose the strict initial central infall margin k+2ca>0. It permits negative, zero, or positive central conserved-energy slope, but excludes initially static turnaround degeneracy, which would need the second-order Hamiltonian branch selection. For sufficiently small x>0, the original holonomy variable obtained from (6),(17) has sine squared in (0,1); choose the contracting sine branch. The previous mass-gradient and diffeomorphism reconstruction supplies genuine smooth constraint data because the energy radicand is positive near the center and 1+K>0 there. All claims here are local around that center, not global existence for arbitrary exterior profiles.

Set r(τ,x)=Lx S_x(τ), S_x(0)=1, in the original collapsing branch (37a), with κ=KQ. There is an exact nonsingular parameter equation whenever S_x>0 and the square root positive:
    L ∂τ S_x = −Q_x √[H(x²) Q_x+2c P(x²)/S_x],
    Q_x=1−2b x² P(x²)/S_x .
Here x>0 and no first-order approximation was invoked. At parameter x=0 this equation is smooth for S>0 and k+2ca/S>0. Its limiting center solution S satisfies
    L Ṡ=−√[k+2ca/S], S(0)=1 .
The time to S=0 is exactly
    τ_c=L ∫₀¹ dS /√[k+2ca/S] < ∞ .
Indeed the strict starting margin and monotone decreasing S preserve the radicand; near S=0 the integrand is ∼√[S/(2ca)], integrable. The same reasoning holds for negative k allowed by k+2ca>0. Differentiating while S>0 gives
    S̈=−ca/(L² S²).
The time-to-endpoint asymptotic is
    τ_c−τ=(2L/[3√(2ca)]) S^(3/2)[1+O(S)] ,
hence S∼[3√(2ca)(τ_c−τ)/(2L)]^(2/3).

For every compact time interval inside [0,τ_c), the central S is bounded away from zero and its radicand bounded away from zero. Standard parameter dependence of the exact S_x ODE in x² gives S_x=S+O(x²) and a differentiable expansion uniformly on that compact interval. In particular r=L S x+O(x³), r'=L S+O(x²)>0 there for sufficiently small x, and 1+K,Q>0. The ordinary center metric is smooth in local Cartesian coordinates, with a regular geodesic dust curve x=0 at each τ<τ_c. This proves existence of a regular-center germ along the central worldline up to every finite τ<τ_c, without assuming a uniform radial neighborhood all the way to τ_c. If shell crossings at larger radius obstruct completion of the entire star earlier, that is an additional failure rather than a repair of this regular local center evolution. The prior exact uniform-density marginal example supplies a matched star with no such earlier obstruction.

## 2. Independent 3+1 curvature, exactly independent of the classical central energy slope

The physical radial metric of the original model is B² dx² with B=r'/[Q^(3/2)√(1+K)]. On each proper-time slice the proper radial distance ℓ satisfies
    dr/dℓ=Q^(3/2)√(1+K),
    T=(dr/dℓ)²=Q³(1+K).
Using the exact regular center expansions,
    T=1+(k−6ba/S)x²+O(x⁴),
    dT/dr=2(k−6ba/S)x/(L S)+O(x³).
The exact warped 3-metric scalar is
    R₃=2(1−T)/r²−(2/r) dT/dr .
Consequently the center limit is
    R₃(τ,0)=36ba/(L² S³)−6k/(L² S²) .
There is no lapse gradient (N=1) or shift. By smooth polar isotropy the extrinsic curvature eigenvalues at the center are −Ṡ/S in the usual sign convention. Thus the proper 3+1 scalar identity gives
    R₄(τ,0)=R₃(τ,0)+6(S̈/S+Ṡ²/S²)
            =R₃(τ,0)+6k/(L² S²)+6ca/(L² S³)
            =6a(1+5b)/(L² S³) .
The cancellation of k is exact. This verifies also the κ=0 calculation without using the published Ricci expression. The true rest-frame matter density from the original constraint has center value 3a√c/(L² S³)>0, also independent of k explicitly. In particular no spatially flat FRW assumption is being substituted for the inhomogeneous model: its spatial scalar includes a term depending on the same holonomy slope b and a radial energy contribution, both essential before cancellation.

As τ→τ_c−, true central scalar curvature has the universal asymptotic
    R₄(τ,0) ∼ 4(1+5b)/[3(1−b)(τ_c−τ)²] .
This is a finite proper-time curvature blow-up because the central comoving curve is normalized geodesic by N=1, shift=0 and smooth regular polar extension. For k=0 it is exactly the prior formula, whereas for k≠0 it is the universal leading singular law. No C² extension of the central geodesic endpoint is possible within the original smooth spacetime dynamics.

## 3. Tidal invariant and effective central focusing stress

At the ordinary center rotational isotropy implies the Riemann tensor in a parallel-propagated orthonormal frame has
    R_{0i0j}=−(S̈/S) δ_ij=ca/(L² S³) δ_ij,
    R_{ijkl}=(R₃/6+Ṡ²/S²)(δ_ik δ_jl−δ_il δ_jk)
            =[2a(1+2b)/(L² S³)](δ_ik δ_jl−δ_il δ_jk),
    R_{0ijk}=0 .
The first equality follows by differentiating the smooth normal-center triad along ∂τ; the second is Gauss's equation with the actual spatial scalar and isotropic extrinsic curvature. The mixed components vanish by rotation and the first Bianchi identity (the only potential pseudoscalar multiple of ε_ijk is eliminated). These are actual pointwise physical tidal components, not expectation values of a finite volume matrix. In particular the full squared curvature at the center is
    Riem² = 12 a² [c²+4(1+2b)²]/(L⁴ S⁶),
which diverges as (τ_c−τ)^(-4) with a strictly positive coefficient. The timelike Ricci contraction is R_{00}=3ca/(L² S³)>0 throughout infall.

As a geometrical diagnostic only, interpret G_{ab}/(8πG_N) as a local effective stress in the same orthonormal frame. By center isotropy its energy density and pressure are
    8πG_N ρ_eff=6a(1+2b)/(L² S³),
    8πG_N p_eff=−6ba/(L² S³).
Thus p_eff/ρ_eff=−b/(1+2b), strictly above −1/3 for b<1. The central effective NEC and SEC focusing combinations are both positive:
    8πG_N (ρ_eff+p_eff)=6a(1+b)/(L² S³)>0,
    8πG_N (ρ_eff+3p_eff)=6a(1−b)/(L² S³)>0 .
The rest-frame dust formula and this Einstein-tensor effective diagnostic are not identical, as expected in modified dynamics. This is not a homogeneous perfect-fluid closure claim: inhomogeneous derivatives or flux gradients around the center can enter the local effective conservation law. It is a direct tensorial statement at the center of the actual solution. The finite b holonomy correction does not provide the central defocusing needed to stop this infall, even though it drastically changes each positive-mass shell's late radius.

## 4. Strong-curvature timelike endpoint, distinct from weak shell crossings

The original geodesic dust observer at the regular center has a parallel-propagated orthonormal spatial frame. Jacobi deviation for orthogonal separation components J in this frame is exactly
    J̈ = (S̈/S) J .
One scalar fundamental Jacobi solution is S(τ), and a second independent one is
    S(τ) ∫_{τ_*}^{τ} S(t)^(-2) dt
for any fixed regular τ_*<τ_c, by reduction of order. Since S∼C (τ_c−τ)^(2/3), the first decays with exponent 2/3 and the second with exponent 1/3 (the integral is ∼3 C^-2 (τ_c−τ)^(-1/3)). Every solution with finite initial Jacobi data is a linear combination of these two, and all orthogonal Jacobi components therefore vanish as the endpoint is approached. For any triple of originally independent orthogonal Jacobi fields vanishing at an earlier common point, the spatial Jacobi volume tends to zero. In particular this is a deformationally strong, Tipler-strong timelike curvature singularity of the actual central worldline, not merely a coordinate crossing or a weak finite-volume deformation. The exact tidal components and the original central proper-time dynamics imply it directly; we do not impose FRW focusing as an independent condition or require a full effective stress tensor away from the center.

The original source §IV.1 addresses finite curvature at fixed positive m and requires a regular origin on at least a finite initial past interval. Those properties are consistent with the local result; the infinite-time bound at each nonzero shell is not uniform as m→0. The broader claim that the original star-plus-vacuum prescription eliminates the collapsing star curvature singularity requires further restrictions or changes to central dynamics. The generic-center theorem is conditional on the stated strict infall margin and the actual regular smooth positive-density center profile, not an assertion about arbitrary zero-density cavities, bouncing negative branches, central turnaround degeneracy or all LQG. The matched marginal star/no-crossing constructions in preceding notes give clean realizations where no other shell singularity preempts this central failure.

Proof status: stock ABRegularCenterEnergyTides verifies finite algebra of the curvature and effective stress identities and leading Jacobi exponents; the exact parameter ODE limit, local center regularity, tensor computation, proper-time integral and Jacobi-volume strong-curvature proof are analytical. No modified Hamiltonian or extra matter interactions are introduced.
