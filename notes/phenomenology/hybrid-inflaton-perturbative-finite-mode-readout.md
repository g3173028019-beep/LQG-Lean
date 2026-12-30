[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual original quantum longitudinal perturbative volume state: finite-mode positive geometry readout and exact UV/perturbation joint scale

The preceding original Sec.IV.B construction has full weak inhomogeneous perturbative solutions with exact all-mode original frequency coefficients v₀/w+i v₁/w²−v₂/w³ at each true later volume, and strong limits in Fock energy scales F_{−s}, s>1/2. Here retain those actual high modes in the observed state's finite-cutoff norm and trace out only those not part of a specified finite physical measurement. This yields an exactly UV-independent linearized finite-mode observable coefficient, an explicit positive finite-cutoff reduced density, and a precise scale where its normalization remains perturbative. Also construct positive measurement effects on the original positive physical initial-data Hilbert subspace using bounded genuine volume-transfer filters. This is a finite-resolution measurement construction for the source's actual second-order wavefunction, not a full signed renormalized zero-shell construction.

## 1. Exact actual two-volume decomposition of the perturbative state

Keep the source's actual massive scalar Schrödinger Hilbert space, original positive v=4n semilattice, actual original zeroth-order scalar transfer T_n, and the response v_(i,n) to the genuine longitudinal Eq. (51) source proved in the preceding weak-volume packet. Choose a normalized finite occupation basis ν in the original net-torus-momentum-zero Fock sector (e.g. actual source vacuum), and a fixed nonzero Schwartz physical initial scalar f, with no imposed separate second-order initial correction. A finite linear combination of such original initial Fock vectors is also permitted, as long as all its genuine mode support lies within the finite measured/low sector below.

Fix any desired actual volume slice pair (n,n+1). Let K=L²(φ)⊕L²(φ), and define true scalar pair vectors
```
F=(T_n f,T_(n+1) f),    G_i=(v_(i,n),v_(i,n+1)), i=0,1,2.
```
The previously proved exact homogeneous two-slice injectivity ensures F≠0, even at a possible one-slice scalar oscillator resonance. Thus no normalization below depends on that accidental vanishing. Let M be a finite set of actual real perturbation modes including the initial finite occupation support, containing both partners of every chosen sine/cos pair. Absorb all modes of frequency ≤W into M for a finite W that includes those initially occupied and every mode to be measured. Write H_obs=K⊗F_M, where F_M is the true Fock tensor of these modes (not a particle-number truncation). The actual complete all-other-mode space F_hi remains present.

Use λ as the coefficient multiplying the reconstructed second-order wavefunction; in a customary original amplitude expansion Ψ=Ψ^(0)+ε² Ψ^(2), one has λ=ε². We treat λ real and the reconstructed finite-cutoff polynomial state at this order, not the absent higher perturbative coefficients. For R larger than the W support, its exact actual unnormalized pair state is
```
ψ_(λ,R) = L_λ ⊗ Ω_hi
 + λ Σ_(W<w_m≤2πR) g_m ⊗ |2_m⟩,
L_λ = F⊗ν+λ L₁,
g_m = (G₀/w_m+iG₁/w_m²−G₂/w_m³)⊗ν.
```
Here L₁ is the actual low-mode two-slice correction obtained by solving the true source recurrence (all its original number and pair coefficients included). It is a fixed finite Fock occupation vector with scalar pair components, independent of R. We do not neglect the high perturbations: the displayed actual high response is exact at every finite cutoff and derived from the original source. The pair vectors have their ordinary local two-slice norm for this measurement; this is not identified with the source's actual physical initial-data norm.

## 2. Exact finite-resolution positive reduced density and linear observable coefficient

Trace out all unobserved high modes in this finite-cutoff actual state. Their original vacuum and its distinct single-mode pair excitations are exactly orthonormal. Hence the true unnormalized observed density operator is
```
D_(λ,R)= |L_λ⟩⟨L_λ| + λ² K_R,
K_R= Σ_(W<w_m≤2πR) |g_m⟩⟨g_m| ≥0 .
```
This has no uncontrolled high-mode interference: every omitted high pair is included as an explicitly positive term. Its exact normalized local density ρ_(λ,R)=D_(λ,R)/tr D_(λ,R) is positive, trace one whenever L_λ≠0, which holds for all sufficiently small |λ| because F≠0. The same conclusion works for any given single nonvanishing initial-data propagated slice, but the actual two-slice readout avoids requiring a nonresonant preparation.

For any bounded self-adjoint observed operator O on H_obs let L₀=F⊗ν and E₀=⟨L₀,O L₀⟩/||L₀||². The derivative at zero is exactly
```
(d/dλ) tr[O ρ_(λ,R)]|₀
   = 2 Re⟨L₀,(O−E₀)L₁⟩ / ||L₀||² .
```
Every high-mode term in D and its trace is quadratic in λ, so the derivative is independent of R as soon as R contains the chosen measured modes. This is an operationally precise UV-finite local linearized prediction of the original source perturbative volume solution for an actual finite-resolution measurement, including all true scalar/geometry dependence in the two-slice vectors. It is not inferred by treating the full weak Ψ^(2) itself as an ordinary Fock wavefunction. It also does not require O map its finite low subspace into the higher free-energy Sobolev graphs: the trace formula is exact and O bounded on the actual observed factor.

For example a scalar coordinate or scalar momentum interval on either volume fiber, tensored with any finite-mode bounded spectral readout, is such an O. The finite-resolution positive density |L_λ⟩⟨L_λ|/||L_λ||² obtained by postselecting vacuum in all unobserved high modes has exactly this same perturbative derivative; at finite cutoff the postselection probability is ||L_λ||²/tr D_(λ,R). It is a specified conditional preparation, not a claim that tracing out or measuring the full high-energy tails changes no higher-order result.

## 3. The actual positive high-mode Gram has one leading direction

Write g_i=G_i⊗ν. On the true observed Hilbert space the rank-one operator difference satisfies
```
|| |g_m⟩⟨g_m| − w_m^-2 |g₀⟩⟨g₀| ||_1
 ≤ 2||g₀||w_m^-1 (||g₁||w_m^-2+||g₂||w_m^-3)
        +(||g₁||w_m^-2+||g₂||w_m^-3)² .
```
This follows by expanding g_m=g₀/w_m+e_m and the exact trace norm of rank-one |u⟩⟨v|. On the actual source T³ frequencies w=2π|n_mode| with original positive representative and sine/cos multiplicity,
```
Σ_(|n_mode|≤R) w^-2=R/π+O(log(2+R)),   Σ_(|n_mode|≤R) w^-3=O(log(2+R)),
```
and every higher power appearing in the error is summable. Thus in the trace-class norm of the genuine observed Hilbert space,
```
K_R = (R/π) |g₀⟩⟨g₀| + O(log(2+R)).
```
The leading growth is a single actual direction determined by the original on-shell perturbative source recurrence; the remaining high terms all lie in the fixed span of g₀,g₁,g₂. If g₀=0 at the chosen pair, K_R instead converges in trace norm, since each g_m starts at w^-2. At the actual first and second volume pair (1,2), G₀=(0,v_(0,2)) with v_(0,2) given by the preceding nontrivial first-row oscillator identity, so g₀≠0 for the dense original scalar preparation class established there. This is an actual nonzero growth direction without assuming one for an arbitrary later volume.

The bound ||K_R||_1≤C(1+R) gives a useful exact finite-cutoff comparison with the positive low/postselected density:
```
|| ρ_(λ,R) − |L_λ⟩⟨L_λ|/||L_λ||² ||_1
 ≤ 2λ² tr K_R/||L_λ||² ≤ C λ²(1+R)
```
for all sufficiently small |λ| (uniform lower ||L_λ||² from L₀≠0). In fact D normalization makes the true density a convex mixture with weight λ² tr K_R/(||L_λ||²+λ² tr K_R). This is quantitative original finite-mode control, not the unjustified use of a bare full-volume Hilbert limit.

In particular every joint path with λ²R→0 gives the ordinary zeroth-order limit; for an error small *compared with* the linear λ coefficient, the sufficient scale is |λ|R→0. The latter follows by dividing the displayed bound by |λ| and using the ordinary differentiable low-vector density. Under the source's conventional amplitude parameter ε these respectively read ε⁴R→0 and ε²R→0. Merely taking λ small at a fixed cutoff is a different procedure from sending R arbitrarily large first at fixed λ.

There is also an exact mathematical description of intermediate joint paths of the reconstructed polynomial vector. For λ→0,R→∞ with λ²R→c∈[0,∞), the trace-class expansion gives
```
ρ_(λ,R) → [ |L₀⟩⟨L₀|+(c/π)|g₀⟩⟨g₀| ]
             / [ ||L₀||²+(c/π)||g₀||² ]
```
in trace norm. Indeed λ² log(2+R)→0 on such a path, and L_λ→L₀. When λ²R→∞ and g₀≠0 the same normalized density of the reconstructed vector tends to |g₀⟩⟨g₀|/||g₀||², provided L_λ stays bounded (in particular λ→0, or fixed finite λ≠0). At pair (1,2), L₀ and g₀ are linearly independent because L₀ has first scalar component f≠0 whereas g₀ does not. Thus a nonzero c yields genuinely new local density rather than a mere scalar multiple of the zeroth one. This joint limit at c>0 is **not** claimed a controlled physical prediction of the source's perturbative expansion: the norm of discarded quadratic-in-wave-amplitude terms can then compete with the retained coefficients, and missing higher wavefunction orders have not been controlled. It diagnoses the precise regime where the reconstructed second-order positive density cannot simply be identified with its UV-independent linear term. The constructive finite-resolution observables in §2 retain their stated honest perturbative meaning.

## 4. Actual positive measurement effects in the original initial-data physical Hilbert space

Use the given positive initial-data assignment of the original source (physical norm of initial scalar×Fock data), not the ordinary later pair norm. To define bounded physical measurement effects rather than a nonlinear later-slice normalization, restrict first to an original fixed occupied ν and scalar initial Hilbert L²(φ), or a finite orthonormal span of initial low occupation vectors tensored with it. These are true closed subspaces of the stated positive initial physical Hilbert space. Every actual scalar transfer in L₀,L₁,G_i is a finite differential polynomial in original π,φ at fixed n,n+1: the genuine T_n are the earlier true recurrence, and the sourced v_i are finite recursive combinations of A_i T_j. No unknown nonlocal operator has been substituted.

Choose an integer p larger than all these actual polynomial orders. On the original scalar positive oscillator norm let
```
J_p=(1+π_φ²+φ²)^(-p/2)
```
be a bounded injective preparation filter, with dense range and range lying in the needed graph. For the fixed pair every transfer times J_p is bounded by the proved oscillator ladder/graph estimates. The filter commutes with perturbation momentum and acts only on the actual scalar initial data; no geometry compression or UV degree of freedom is deleted. Denote the resulting bounded maps from initial Hilbert to observed H_obs by
```
A_λ=(L₀+λ L₁) J_p,     B_i=G_i J_p ⊗ν ,
B_m=B₀/w_m+iB₁/w_m²−B₂/w_m³ .
```
Here L₀,L₁,G_i denote the corresponding linear maps in the scalar initial function, not a chosen vector only. For a finite initial low Fock span the same construction applies componentwise: high pair creation acts as the common isometric addition outside that support, and all finite low occupation source coefficients are bounded there. The actual original cutoff pair-state transfer after filtering is
```
V_(λ,R) = A_λ ⊗ Ω_hi + λ Σ B_m ⊗ |2_m⟩ .
```
By orthogonality,
```
V_(λ,R)* V_(λ,R) = A_λ* A_λ + λ² Σ B_m* B_m,
||V_(λ,R)||² ≤ C[1+λ²(1+R)]
```
for λ bounded. Thus for any stipulated range of |λ| and λ²R (in particular every small perturbative controlled scale), choose one finite scalar b ≥ sup ||V_(λ,R)||. The original filtered actual transfer V_(λ,R)/b is a contraction. For any observed effect E∈[0,1] its pullback
```
M_(λ,R)(E) = b^-2 [ A_λ* E A_λ + λ² Σ B_m* E B_m ]
```
is a positive bounded operator on the source's original initial-data physical Hilbert subspace. For an observed PVM/POVM these are a genuine positive measurement with failure effect 1−M_(λ,R)(1) (the actual incomplete preparation through the bounded filter); countable additivity follows by the bounded transfer, and the failure is positive by construction. This is a specified conditional volume-readout instrument with a physical initial norm, not an asserted unique normalization of arbitrary later bare volumes.

There is uniform operator-norm control for these actual effects. By the same exact expansion used for K_R,
```
|| Σ B_m* E B_m − (R/π) B₀* E B₀ || ≤ C ||E|| log(2+R)
```
for every bounded E, where C depends on the true finite transfer orders/filter and initial low occupation span but not E,R. The proof uses ||B_i* E B_j||≤||B_i||||B_j||||E|| and the same true lattice sums. Consequently for λ→0,R→∞, λ²R→c finite, the full actual measurement effect converges in operator norm, uniformly in ||E||≤1, to
```
b^-2 [ A₀* E A₀ + (c/π) B₀* E B₀ ].
```
It is a positive subunital map with the corresponding failure effect obtained by E=1. In the truly controlled λ²R→0 regime this reduces to the actual filtered zeroth physical volume-pair readout; its linear-in-λ coefficient A₁* E A₀+A₀* E A₁ is the genuine cutoff-independent one. This gives quantitative, positive, whole-initial-Hilbert measurement control on the specified finite Fock-input sector, not just a matrix element on one selected f. As before the c>0 joint limit is a mathematical fact about the reconstructed perturbative vector, without higher-order physical control.

## Scope

The original actual weak second-order Sec.IVB volume solution now supports exact finite-mode local positive readouts and quantitative bounded measurement effects using source initial-data norms and explicit actual transfer graphs. The all-high-mode correction is treated as a real orthogonal positive contribution with exactly computable UV normalization scale; the genuine first perturbative coefficient is UV independent at finite observed resolution. These results neither assert a canonical choice of the scalar transfer filter nor turn the bare full hybrid signed C into a self-adjoint Hilbert operator, and do not identify these concrete volume-initial-data physical readouts with the undensitized signed group's ordinary zero-energy density. The complete noncommuting signed spectral extension and its zero-shell relation remain open. Lean verifies finite normalization algebra and coefficient/scale identities; the trace norms, source transfer bounds and joint actual limits are analytic.
