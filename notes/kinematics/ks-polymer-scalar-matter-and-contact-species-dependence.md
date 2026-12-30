[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Genuine polymer scalar matter changes the fixed-ℏ gravity-constraint contact trace

Couple m ordinary, neutral, massless four-dimensional scalar fields to the nonlinear polarized T³ spacetime of the [common scalar-regulator construction](ks-common-fixed-planck-scalar-regulator-and-square-obstruction.md). Their true point holonomies and momentum eigenkets, not extra diagonal gravitational labels, give a combined regulator. The commutator generates the *same* spatial structure vector on gravity and every matter field. But a spectator scalar, even on a true coupled vacuum solution where it is exactly constant, changes the microscopic trace needed for a common fixed-ℏ limit of individual and commuted constraints. A pure-gravity choice cannot simply be reused regardless of matter content.

## Physical matter Hilbert space and scalar Hamiltonian

For one scalar use a homogeneous transverse profile φ(x), and its momentum π(x) per unit Killing-orbit coordinate area. With spatial volume V=abc and F=bc/a=Vqˣˣ, the actual minimally coupled contribution is
  H^m[N]=½∫ N[π²/V+F(φ′)²]dx.
It is not an externally prescribed clock. The wave characteristic is the same metric one as in GR, speed |N|/a with zero shift. For additional independent scalar species sum their terms; initial constant field/zero momentum has no classical stress tensor, but the matter Hilbert spaces still exist.

At each site use a representative of the corresponding transverse orbit in this marked symmetry reduction, and the ordinary polymer scalar state ∏_l exp(i μ_l φ_l); momentum integrated in a cell has eigenvalue P^φ_l=ℏ μ_l. These labels are the actual fixed-graph matter sector, restricted to x-dependent data for interpreting the transverse homogeneous continuum; no strong field generator is being presumed in its counting Hilbert space. A real scalar lattice gradient with finite D^m can be obtained from the honest product W_j=∏_l exp(iλ D^m_jl φ_l). Replace D^m φ by (W_j−W_j†)/(2iλ) and square it, using the gravitational multiplier h N_j F_j/2. The conjugate kinetic energy is the genuine multiplication ∑ N_j(P^φ_j)²/(2h V_j). The examples below have rational stencil coefficients; on a fixed lattice choose the common included charge mesh for all finite shifts. At fixed h, first remove the polymer step on smooth-normalized charge envelopes as with the geometry. Fourier transformation in the finitely many continuous **limiting** momentum labels makes φ a multiplication variable and P^φ=−iℏ∂_φ. Smooth compact tests in φ have Schwartz Fourier transforms, allowing sampling with all polynomial kinetic weights. There was no field multiplication at finite λ and no replacement of the original polymer scalar Hilbert space by Fock at the outset.

In this smooth limit the combined scalar in the required weight σ_n=∏V_l⁻¹ (flat in the scalar coordinates) therefore has the additional two terms
  −ℏ²∑_l N_l ∂²_{φ_l}/(2h V_l) + (h/2)∑_l N_l F_l(D^m φ)_l² .
On a smooth cylinder of linear field and electric flux profiles, each matter derivative contributes h just as for the geometry. This gives the true continuum potential times the cylinder and the finite kinetic contribution −(ℏ²/2)∫(N/V)ξ^φ_α ξ^φ_β dx · φ_{αβ} for cylinder-variable test function φ. The gravitational terms stay those in the preceding note. Avoiding a first-order contact divergence forces the same one-cell weight 1/V as before and forbids dependence on any scalar amplitude, because its kinetic has no geometric/φ mixed derivatives. These claims are in this specified local ordering.

## Same shift, independent trace per scalar

At finite regulation all mixed contributions to [H_N,H_M] vanish in the antisymmetric sum. A geometric kinetic pair only shifts the geometric label *at its own node*; each matter kinetic or gradient geometric coefficient depends only on that node's geometry. Its matter shift may reach neighbors but does not shift geometry, so the only noncommuting block has coefficient N_l M_l in either order. Pure geometric potentials commute with the matter shifts and momenta. Distinct scalars commute except for their common geometry **multipliers**, which also commute. This proves that the matter trace is not a forgotten mixed gravity contact term.

In the fixed-ℏ differential limit, the matter row of the same half-density commutator has velocity
  B^φ_l=−V_l⁻¹[N_l D^m(M F D^mφ)_l−M_l D^m(N F D^mφ)_l].
It tends to −S φ′ with S=(F/V)(NM′−MN′), exactly as the canonical spatial diffeomorphism generator of the scalar. The geometric velocity retains its derived −L_S P limit. Crucially,
  ∂_{φ_l} B^φ_l= V_l⁻¹∑_j (D^m_lj)² F_j(N_l M_j−M_l N_j).
This remains nonzero in general even if the entire scalar profile is constant and the velocity itself vanishes. It follows just by differentiating the two genuine quadratic matter gradients and using D_jl=−D_lj.

For centered finite stencils write s_g=∑_{ν>0}ν²(d^g_ν)² and s_m=∑ν²(d^m_ν)², normalizing each derivative by 2∑νd_ν=1. The exact paired-edge calculation of the previous note now gives
  div_σ B=[2s_g+2m s_m−5/2] h⁻¹ ∫ S (log P₁)′ dx +O(h).
If different matter species use different stencils, replace m s_m by their sum. Just as before, remove each fixed-h momentum step at fixed ℏ, then refine actual smooth data. Vanishing of the displayed coefficient gives simultaneously the individual coupled H actions and the directly regulated single commutator iℏ dΦ[−L_S P,−S φ₁′,…,−S φ_m′] on every smooth cylinder in the same sampling. Necessity is physically visible on the genuinely flat four-dimensional Milne-torus Cauchy graph t=t₀+εsin x from the preceding note: choose N=1,M=log t, so ∫S(log P₁)′=∫[(log t)′]²/a²>0, and set all scalar fields constant with zero classical momenta. These are exact coupled constraints and equations, not a speculative semiclassical matter source.

## Concrete choices and a limit to universality

For one scalar and the same gravitational/matter derivative, the squared moment must be 5/8 rather than the pure-gravity 5/4. Among radius-two choices the unique one with no additional Fourier zero in 0<θ<π is
  Df_l=(3/4)(f_{l+1}−f_{l−1})/h−(1/8)(f_{l+2}−f_{l−2})/h.
Its multiplier is i sin θ(3−cos θ)/(2h); the other allowed choice yields i sin θ(3cos θ−1)/(2h) and an interior zero. The combined canonical shift on the matter and metric is the same; a mere change of microscopic derivatives, still converging classically to the same ∂_x, affects the quantum contact convergence.

For **four** real scalar species the ordinary nearest-neighbor centered derivative on all five sets of variables has s_g=s_m=1/4, and the contact cancels without the second-neighbor term. This is not a prediction that nature has four scalars or that four clocks are compulsory: these are quantum operator-ordering and regulator conditions in this marked polarized model. If the pure-gravity radius-two stencil is held fixed and even one ordinary nearest-neighbor spectator is added, the coefficient becomes +1/2 on the same exact vacuum data, so its normalized single commutator has a true 1/h divergence. More generally no single fixed pair of nontrivial gravity/matter stencils in this class can meet the condition for both m=0 and m=1, since s_m>0; nothing here rules out other orderings, species-dependent counterterms or another LQG construction.

**Scope and verification.** KSMatterScalarBridge certifies the cancellations of lapse weights, paired-edge trace algebra and exact two-offset/nearest moments; continuum estimates follow from the actual smooth electric/charge sampling and centered differences. This is not fixed-regulator operator closure on sharp polymer states, a universal continuum Hilbert measure, proof that scalar constraints have common invariant domain, or a result for all polarizations of 3+1 gravity.