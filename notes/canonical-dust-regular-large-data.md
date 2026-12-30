[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Nonperturbative regular local continuum comparison of the original unfiltered Gaussian graph, including strong dust-density contrast

The original analytic comparison was given on a small Wiener ball about homogeneous data, and the future construction used an even more controlled small family. A materially stronger finite-time statement follows by centering the analytic coefficient estimates on a general nonconstant exact regular solution, rather than expanding its gravitational configuration itself as a small perturbation of FLRW. This admits genuine strongly nonuniform data and full small non-symmetric perturbations of them. It does not remove the analyticity-width budget, establish generic Sobolev stability, or apply the Gaussian estimate to the different Brown square root.

## Local comparison along arbitrary regular analytic data

Use exactly the original finite-stencil signed Gaussian HLL Hamiltonian normal form already derived in canonical-dust-analytic-continuum.md:

    H_sgn = μ³ Σ_v h_μ(TA,Tj,TDj),
    j_dot=Φ_μ(TA,Tj,TG),    A_dot=Ψ_μ+Σ_i D_i* Ψ^i_μ,
    G_dot_i=D_i Φ_μ,        G_i=D_i j.

The exterior derivative count is one, with the actual global Euclidean/Lorentzian insertion and analytic dexp momentum factors retained. This exact finite-chart identity does not require proximity to an isotropic homogeneous configuration: on each real nondegenerate positive-volume regular chart its coefficient functions are analytic in the same finite arguments including the shifted triad differences; the oriented root is smooth there. This follows from the original finite words and exact periodic summation by parts, with the inverse-volume differentiation and divided differences taken on the regular chart. Midpoint holonomy logarithms are legitimate for fine enough μ on any compact bounded real continuum connection range. For a uniform nondegenerate triad field the finite shifted arguments coalesce to the same local real triad, hence all the compatible oriented radicals remain on their appropriate branch, and a small common complex tube on them exists. This argument is local around a given compact reference, not a claim that all independent shifted triads of arbitrary fields lie in one connected regular chart.

Let A_*,j_* be any analytic real compact torus continuum solution on an interval [0,T_*], with a uniformly nondegenerate densitized triad, calibrated compatible co-triad, bounded connection and its spatial derivatives, and a strict signed physical Gaussian dust margin −C/√q≥m_*>0. The actual regular continuum Einstein–Gaussian constraints and evolution supply such a solution from analytic Gauss data with strictly negative gravitational scalar via the established local analytic canonical system on this compact marked slice. For the theorem here it suffices to start from a known such solution (the explicit strong example below needs no general existence conjecture). Use analytic variable frame gauge if needed, applied identically to the original graph and continuum. On compact [0,T_*] choose a positive reserve strip width R₀, shrinking it if needed so all analytic continuation coefficient evaluations avoid the finite-volume chart singularities. There is a uniform finite coefficient tube radius r and bounds there; this uses compactness of the real reference image and continuity of its analytic extension, not smallness of A_*,j_* about any CONSTANT field.

Sample the exact reference into the same staggered canonical charts, with G_*=D^μ j_*. Around its finitely many shifted values W_*(t,x), expand any coefficient F_μ as

    F_μ(W_*+e) = Σ_α [∂^α F_μ(W_*)/α!] e^α.

The coefficient functions in brackets now explicitly depend on t,x through W_*; they are holomorphic in the reserve strip with uniform bound C r^(-|α|) by Cauchy's formula. On any strictly narrower strip their periodic weighted Wiener norms, and a fixed number of their |k|-derivative norms, have uniform bounds of the same exponential order in |α|. This follows by bounding their Fourier coefficients from holomorphic sup norms on the larger strip; sampled alias coefficients sum over k+nℤ³ and the exponential weight of a minimal representative is no larger than the original frequency weight. All finite shifts preserve the norm and the product estimate remains valid on the finite quotient. Thus for ||e||_ρ small in a tube around this possibly LARGE nonconstant reference, coefficient maps have uniform estimates

    ||F(W_*+e)−F(W_*)||_ρ ≤ C₀ ||e||_ρ,
    ||L[F(W_*+e)−F(W_*)]||_ρ
             ≤ C₁ ||Le||_ρ+C₂ ||e||_ρ,

where L is multiplication by |k| and constants depend on the actual regular reference and reserve strip, not μ. To see the second inequality, differentiate each product in the above convergent expansion with the exact Fourier Leibniz inequality, including the derivative of its nonconstant coefficient. Holomorphic Cauchy bounds on coefficient derivative norms supply C₂. There is no assumption that the reference deviations from their spatial mean are small. This expansion is legitimate even when a global power series about a homogeneous positive-volume state would fail.

For the reference sampler compare the exact continuum Euler gradients against the original smooth stencil (not just energy values), using the previous exact consistency proof on this compact regular chart. The genuine signed Hamiltonian local Gauss graph system has residual O(μ) in the smaller analytic norm after all outer derivatives; a Cauchy estimate on the reserve strip controls the extra smooth spatial derivatives, and analytic shifts and divided differences tend to their continuum values. We use only this conservative first-order estimate, rather than presuming midpoint cancellation for every gauge/placement. Choose ρ(0)=ρ₀<R₀ with spare margin, ρ(t)=ρ₀−(C₁+1)t, and restrict to a real fixed nonzero interval

    0≤t≤T≤min(T_*,ρ₀/[2(C₁+1)]).

The upper Dini derivative of the full graph error in this norm satisfies

    d⁺||e||_ρ/dt ≤ (ρ_dot+C₁)||Le||_ρ+C₃||e||_ρ+C₄ μ.

Absorb the derivative term and apply elementary Grönwall. This proves a uniform error C_T(||e(0)||+μ) while remaining within the fixed regular coefficient tube; for small μ and small initial tube error the estimate itself ensures that. The general incoming-link exact Gauss lift of canonical-dust-general-gauss-lift.md applies to arbitrary regular analytic samples here and alters the connection by only O(μ²) in this norm, preserving all volume and true Gauss signs. The reference and actual sampled fields with spare spatial derivatives converge throughout the interval. The local ORIGINAL scalar signs and all volume margins are retained by the same uniform error bounds with one more analytic-strip derivative, so the actual positive-root Gaussian flow is exactly this signed evolution on the full time interval. This preserves the original local regularity and gauge constraints without a symmetry or Fourier filter. The same argument compares genuine perturbations with arbitrary graph wave numbers provided their initial analytic norm lies in the fixed tube, including non-planar perturbations. It gives Lipschitz stability about the arbitrary fixed nonconstant trajectory on its common width-budgeted interval. Tiny high-mode amplitudes are controlled in the Wiener analytic norm; no equivalent claim in a rough finite mesh L² norm, at large unbudgeted times, or about the Brown root (whose additional exterior derivatives were not eliminated) follows.

For a given analytic continuum trajectory on any fixed finite interval with sufficient strip width to absorb the integrated C₁(t) loss, the identical proof uses time-dependent constants, `ρ(t)=ρ₀−∫(C₁+1)`. Otherwise the theorem is only local and does not silently reset the graph data or replenish lost analyticity. This is nonetheless a fixed strictly positive physical time uniform across all fine graphs, independent of regulator and of fundamental action scale in the subsequent diagonal semiclassical procedure.

## Explicit large density-contrast physical test: exact nonlinear plane dust

On the marked unit Cartesian torus let Λ=0 and take the genuine orthogonal dust metric

    ds²=−dt²+a(t)² [ f(t,x)² dx²+dy²+dz² ],
    a(0)=1, f(0,x)=1, H=a_dot/a,
    δ=f_dot/f.

At each t before any shell degeneracy the spatial metric is flat, since f(t,x)dx is locally a coordinate differential; globally it is a periodic one-dimensional stretch. Its actual expansion endomorphism is diag(H+δ,H,H). The momentum constraint is identically zero: ∇_i Θ^i_x−∂_x trΘ=0, including the spatial connection term (the only nonzero intrinsic Christoffel is Γ^x_xx=f_x/f, whose contributions cancel). The other components vanish similarly. The scalar constraint gives

    gE=3H²+2Hδ−Λ.

The difference between the longitudinal and transverse spatial Einstein equations gives δ_dot+(3H+δ)δ=0, while the transverse equation with the actual above scalar gives 2H_dot=Λ−3H² (the longitudinal nonlinear term cancels, not discarded). Thus the COMPLETE Einstein–Gaussian system, with zero current and ordinary dust, is solved by

    H(t)=H₀/(1+3H₀t/2),       a³=(1+3H₀t/2)²,
    f=1+w(x) t/(1+3H₀t/2),   f_dot=w(x)/a³,

with any analytic periodic w(x) such that f>0 and density positive. Indeed the Riccati δ law is exactly f_ddot+3H f_dot=0. The normal material density m=a³ f E equals [3H₀²+2H₀ w(x)]/g at all times: differentiating a³ f E gives the cancellation of the term (3H²−Λ)w against 2H_dot w, or substitute the explicit solution. The normal 00 Einstein equation follows from these spatial equations and the scalar constraint (or direct computation of −∂_t trΘ−trΘ²=gE/2). Thus no external prescribed stress is required. The spacetime magnetic Weyl tensor vanishes for this planar orthogonal constraint history, and electric principal difference is exactly

    Ecal^x_x−Ecal^y_y=Hδ,

from the actual instantaneous Einstein Weyl formula, because intrinsic Ricci vanishes and θδ−[(H+δ)²−H²]=Hδ. This is nonzero where w≠0; the spatial stretch is not a removable four-dimensional homogeneous-coordinate transformation. Density, expansion and spacetime Weyl data are physically distinct.

Choose w(x)=u cos(2π k x), k positive integer, 0<u<3H₀/2. Then f stays positive for ALL finite expanding times (even asymptotically f≥1−2u/(3H₀)>0), and the material density is strictly positive. The initial proper-density contrast is

    max E(0,x)/min E(0,x) = (3H₀²+2H₀u)/(3H₀²−2H₀u),

which exceeds ANY prescribed finite contrast for a suitable u below but sufficiently close to 3H₀/2. This is genuinely not a small perturbation of FLRW density and extrinsic shear. Fix such a u ONCE independent of mesh. Its full analytic reference with finite regular duration and strict density margin meets the variable-center tube conditions above. A nonzero fixed interval T follows even if the high contrast makes the available strip and sign margin smaller; no μ-dependent time collapse is used.

## Original real launches with exact volume, total energy and actual nonuniform meters

At t=0 the co-triad is the constant unit co-triad. Launch on the original graph with identical positive source face fluxes μ² e_i (physical scale calibrated) and axis links exp(μβ Θ_i τ_i) at the appropriate midpoint. Since the varying x link commutes with its own source flux and the incoming parallel flux, exactly the opposite face axes cancel at every vertex; the other links are homogeneous and the Gauss law is EXACT. The physical AL volume equals the constant-cell-volume total V=1 in the stated normalization, independent of u and H₀.

The true initial total positive HLL Gaussian energy tends to the physical M=3H₀²/g on this torus because the smooth local signed scalar samples E(0,x), the mean of w is zero, and the uniform positive density margin is robust for fine meshes. At fixed chosen u its derivative with respect to the homogeneous H₀ equals 6H₀/g in the continuum; the exact analytic stencil's smooth convergence gives the same derivative up to vanishing error. A one-dimensional local implicit inversion therefore selects H_{0,μ}=H₀+O(μ) to make the ACTUAL finite graph total positive energy equal to this same M (in the calibrated dust convention) at every sufficiently fine mesh. This alters no initial volume and retains the strict sign and arbitrary prescribed finite contrast with a little initial margin. The true Hamiltonian conserves this energy exactly. We do not assume exact individual vertex mass conservation at finite μ. The actual original flow through T recovers the true spatial stretch f, physical shear/expansion, material m, electric Weyl contrast and local flux geometry with spare derivatives, using the unfiltered tube estimate. In particular two opposing material neighborhoods with w of opposite sign exhibit opposite nonzero Weyl anisotropies at fixed positive T while the matched initial total energy and volume remain identical to the homogeneous launch. Genuine non-planar analytic perturbations at the original graph launch are also covered within the tube; no symmetry projection is performed.

At each fixed graph and proper interval the true positive-root regular packet calculus applies. A sufficiently small joint diagonal ħ_μ recovers these normalized spatial and physical matter/geometry observables in probability by bounded calibrated readings of actual graph symbols (including the true C_v and actual geometric connection, not merely the total Hamiltonian). This does not yet remove the need for a scale restriction on ħ, or prove a fixed-Planck continuum of this nonuniform geometry. It is a strict nonperturbative classical-background advance of the original finite-time quantum-to-GR comparison, at fixed total physical energy and initial volume and arbitrarily large fixed density contrast.

**Scope:** stock Lean checks the exact nonlinear Einstein reduction, conservation and shear/Weyl coefficients, strong positivity and amplitude contrast, and the derivative loss absorption. The genuine arbitrary-reference analytic tube estimate, gauge/sign protection, original graph consistency and regular quantum transfer are the analytic proof above.
