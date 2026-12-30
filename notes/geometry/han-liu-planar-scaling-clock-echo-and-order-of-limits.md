[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual planar scaling–clock covariance and its finite-graph quantum echo: resolved geometry, distinguishable finite dilations, and centered small-pulse recovery

The exact planar continuum affine charge and true graph μ² Ward defect yield a physical multitime consistency test not captured by a norm-one tangent fluctuation alone. On arbitrary regular analytic planar Einstein–scalar–dust data, the actual graph geometry obeys continuum longitudinal scaling/proper-time covariance with O(μ²) error on the genuine compact interval. But for even a smooth ordinary homogeneous dust geometry the original graph has an explicit nonzero order-μ² energy distinction between the two finite-dilation time-order sequences. Consequently physical semiclassical branch echo at h→0 FIRST, then mesh→0, has zero overlap, although the continuum classical paths coincide. Smaller centered dilation pulses at the natural sqrt(h) tangent scale DO recover the exact continuum affine half-Weyl phase in the ordered limit. This gives actual multitime quantum tests, a strict joint energy-resolution condition, and an explanation of why classical refinement alone is not strong continuum unitary equivalence. Original source H is unchanged.

## 1. Exact continuum covariance and actual planar graph two-clock convergence

Use unchanged signed Gaussian dust real massless scalar–gravity Han–Liu [arXiv:2101.07659v1](https://arxiv.org/pdf/2101.07659v1), Eq (2.55), genuine graph physical Gauss Hilbert and source SA evolution. Planar regular analytic data depend only on material y, no Λ or scalar potential, positive orientation and strictly positive reference dust on the chosen compact proper interval. Use the true graph planar canonical dilation S_σ of han-liu-actual-planar-graph-dilation-ward-defect.md: in actual log cotangent coordinates scale transverse connection a_{x,z} by e^-σ and conjugate momenta by e^σ, leave y and scalar canonical pairs unchanged. This transformation on the graph transverse-translation fixed locus is EXACTLY canonical and preserves the actual Gauss constraints, since the transverse same-edge incoming/outgoing Gauss contribution is its bilinear conjugation moment map. It maps the stated regular local branch to itself for sufficiently small σ. Its ordinary metric interpretation in the plane is the longitudinal material length rescaling with the corresponding canonical momentum inverse transformation; continuum curvature scaling and spin connection transformation were proved already. D_y,μ canonical generator and C_μ original signed full source are as in that note. No source dynamics is being approximated by a symmetry-transformed replacement H.

For the continuum exact planar Hamiltonian C, the identity C(S_σ z)=e^-σ C(z) and symplecticity imply 
    X_C(S_σ z)=e^-σ (S_σ)_* X_C(z)
(with C unrestricted as reduced physical energy, not imposed zero). Hence the nonlinear regular continuum trajectories satisfy
    Φ_T(S_σ z)=S_σ Φ_τ(z),    τ=e^-σ T.
The transformation rescales not only metric variables but their true proper-clock rates and the physical reference dust mass. It is an actual covariance of the original full planar gravitational curvature+matter equations, not a time reparameterization holding physical data fixed. It remains valid on curved inhomogeneous planar data; for a fixed regular short clock interval choose σ,T such that both actual clock intervals and scaled labels lie within the same analytic neighborhood and positive dust margins.

On each sufficiently fine actual graph, start from genuine planar exact Gauss smooth lifted data z_μ from the signed regular principal convergence, with the actual midpoint chart (no vertex/midpoint drift). The same exact graph scaling S_σ gives genuine scaled Gauss data with the correct continuum scaled shape. The actual signed source analytic solution bounds and parity-based O(μ²) consistency apply separately to both z_μ and S_σ z_μ uniformly on these fixed regular families with σ,T bounded as above. (The continuum spin/triad scaling matches precisely this graph coordinate map, as already proved.) Thus the two TRUE graph solutions
    z_A,μ(T)=Φ_μ,T(S_σ z_μ),      z_B,μ(T)=S_σ Φ_μ,τ(z_μ)
approach the SAME genuine continuum point. Their difference for resolved smooth gauge-invariant physical metric, scalar, energy and momentum diagnostics is O(μ²), as is the tested fixed smooth parameter-jet difference, by the two actual graph convergence estimates and the exact continuum identity. This is full planar regular two-clock covariance at the level of resolved geometry, even when nonzero spatial derivative/curvature terms and true coupled scalar profiles are included. It is not exact equality of the original finite graph flows. In particular the previous O(μ²) Ward defect was a true derivative of C_μ along Sσ, not merely a comparison of independent graph cutoffs.

## 2. Sharp nonzero finite-dilation endpoint energy discriminator in the original homogeneous graph

To determine what that O(μ²) difference can mean for quantum states, use one genuine ordinary homogeneous isotropic expanding branch (additional scalar center zero). It is a subfamily of the actual planar locus and regular positive dust tube. On the smooth identity-holonomy sector write a_i proper lengths, k_i covariant axis extrinsic/connection components (common sign orientation harmless in even products), b_i=β μ k_i. The actual original gravity words, same complete signed Euclidean clover and nested Lorentzian double-K as directly checked between the two source papers earlier, give the true signed C_μ homogeneous formula used in the preceding Ward packet. Its regular expansion is
    C_μ=C0+μ² C2+O(μ⁴),
    C0=−(2/κ) Σ_(i<j) a_k k_i k_j,
    C2=(2β²/κ) Σ_(i<j) a_k k_i k_j [α(k_i²+k_j²)+γ k_k²],
    α=(5+3β²)/12, γ=(1+β²)/2.
Here k in a_k,k_k is the omitted axis. This expansion comes from the ACTUAL sine/cosine clover and double-K terms, not a hypothetical polymerized metric Hamiltonian. All fixed derivatives hold on the compact regular branch. Split C2=P_⊥+P_y according as the *extra squared* k factor in each base monomial is transverse or longitudinal. The true graph scaling sends a_y→s a_y, k_x,z→k_x,z/s, a_x,z,k_y unchanged, with s=e^σ, so all base monomials have weight s^-1, extra transverse square weight s^-2, longitudinal square unchanged. Consequently the actual finite graph energy mismatch after a finite physical dilation is
    F_μ,σ(z):= C_μ(S_σ z)−e^-σ C_μ(z)
       = μ² e^-σ (e^-2σ−1) P_⊥(z)+O_σ(μ⁴).
At an isotropic point a_i=a,k_i=k, 
    P_⊥=(2β²/κ) a k^4 (4α+2γ) = (K_β/2) a k^4,
    K_β=8β²(4+3β²)/(3κ)>0.
Compare now the genuine signed graph energies of the two endpoints in section 1. Exact energy conservation along each actual Φ_μ and the definition of F give
    E_A,μ = C_μ(S_σ z_μ), 
    E_B,μ = C_μ(S_σ Φ_μ,τ z_μ),
    E_B,μ−E_A,μ = F_μ,σ(Φ_μ,τ z_μ)−F_μ,σ(z_μ).
The actual unscaled isotropic trajectory (Phi_μ) converges at O(μ²) to the true ordinary expanding dust solution. Therefore
    E_B,μ−E_A,μ =
      μ² e^-σ(e^-2σ−1) (K_β/2)
           [a(τ) dot a(τ)^4−a(0)dot a(0)^4] + O_σ,T(μ⁴).
The common orientation k=±dot a makes no difference. Along the nonstationary expanding Einstein dust branch a∝(t−t_B)^(2/3), its function a dot a^4 decreases strictly (proportional to (t−t_B)^(-2/3)). Thus for any fixed σ≠0 sufficiently small and fixed T>0 inside the regular interval the displayed leading energy difference is NONZERO, of order μ² (positive for σ>0). This is a true physical energy discriminator between the two finite-dilation time sequences on the unmodified graph. No hypothetical geometry shape observable is needed to certify their finite-graph distinctness.

## 3. Genuine physical finite-dilation echo and an exact energy-resolution limit

At each actual fixed graph choose one normalized regular physical initial coherent/Schwartz packet ψ_μ,h centered at z_μ. To realize the physical scaling pulse, choose a smooth bounded Hermitian physical quantization Dhat_y,μ of the actual planar canonical generator near the compact relevant planar orbit, extended invariantly off its regular Gauss-reduced planar fixed locus and cut off outside a slightly larger tube. The extension can be chosen translation invariant and agree on the regular planar locus, whose symplectic fixed-set property ensures the restricted flow is S_σ. Its unitary 
    V_μ,h(σ)=exp(−iσ Dhat_y,μ/h)
is a physical analyzer/preparation pulse, not the source Hamiltonian. For sufficiently small finite σ the true regular localized packet propagation for this smooth bounded auxiliary observable carries centers along the genuine S_σ path in the reduced chart. At a fixed graph the usual real semiclassical smooth-symbol Duhamel argument applies; no scalar mode regulator or high-frequency assumption is used. Let U_μ,h(t)=exp(−it Hhat_μ/h) be the actual original signed source SA evolution at proper clock t. The two actual normalized states are
    Ψ_A=U(T)V(σ)ψ,
    Ψ_B=V(σ)U(τ)ψ, τ=e^-σ T .
At fixed μ their semiclassical centers are exactly z_A,μ,z_B,μ just derived, by the regular true-source/pulse propagation. The physical echo visibility (mathcal E_{mu,h}=|langle Ψ_B,Ψ_Aangle|) is a genuine overlap of two constrained quantum histories, or phase-scanned cross-readout of their preparation alternatives, rather than a claimed equality of classical coordinate charts. The geometry preparation pulse itself can be compared/defined on the actual physical Gauss Hilbert and has not been added to the dynamical H.

Let C^{reg}_μ=χ(Hhat_μ) be an actual bounded energy diagnostic with χ equal to signed energy on the compact tube containing both centers. Its exact spectral nature avoids using unbounded powers on unknown domains. Local regular semiclassical transfer gives means tending to E_A,μ and E_B,μ, respectively, with variances tending to zero at each fixed graph. For every sufficiently fine fixed μ the classical interval centers differ by the nonzero computed energy gap. Choose disjoint spectral neighborhoods inside the regular band and project on them. Spectral concentration then implies
    lim_(h→0) mathcal E_{mu,h}=0 for each such μ,
    hence lim_(μ→0) lim_(h→0) mathcal E_{mu,h}=0 .
This requires no estimate of a true quantum Gaussian overlap throughout high graph modes, and no asserted fixed-h continuum dynamics. It uses the original unitary's distinct true energy readouts. The two original graph geometric histories nonetheless coincide at the continuum classical resolved scale. One cannot infer strong continuum unitary scaling-time covariance from planar classical Oμ² consistency.

There is also a concrete sufficient JOINT distinguishability condition for an actual family of these histories, without claiming an unproved mesh-uniform Egorov bound. Let δ_μ=|E_B,μ−E_A,μ|~c μ². Suppose the chosen physical state's two endpoint energy means differ from the predicted classical centers by o(δ_μ) and their standard deviations σ_{A,μ,h},σ_{B,μ,h}=o(δ_μ). Then disjoint intervals of width δ_μ/3 about the true centers and the spectral Chebyshev estimate give
    mathcal E_{mu,h}≤C (σ_A+σ_B)/δ_μ →0 .
Proof: each state has norm of its component outside its own interval bounded by its standard deviation divided by the gap to the boundary; projections on the two separated intervals are orthogonal, so each complement contribution controls the overlap by triangle/Cauchy. This is an actual quantum criterion, valid with no model of the overlap distribution. For a family with fluctuation bounds O(sqrt(h) B_μ) it suffices that h B_μ²=o(μ⁴), with the analogous mean-bias condition. Fixed-graph semiclassical convergence guarantees existence of sufficiently small h(μ) achieving these conditions on each graph (can choose h as small as needed); it does not supply a mesh-uniform B_μ from the current proof. Conversely recovery of finite-dilation overlap cannot be inferred when the Oμ² energy discriminator is resolvable by the actual states. This is a joint-precision condition, not a universal necessity/sufficiency threshold for all coherent states or a claimed reverse order of limits.

## 4. Centered small-dilation quantum echo recovers the genuine affine Weyl geometry

A different experimentally meaningful scale corresponds to the actual physical tangent fluctuation. Let now σ_h=ℓ sqrt(h) for fixed real ℓ in a bounded box, choose τ_h=T exp(−σ_h). Define the same true graph preparation comparison, but normalize its known classical phases. With exact original unitaries, using energy commutation of U(t) at different times,
    (V(σ_h)U(τ_h))† U(T)V(σ_h)
      = U(T−τ_h) [U(T)^* V(σ_h)^* U(T)] V(σ_h).
All three factors are actual unitary energy and D readouts at the genuine proper clocks. At each fixed μ let (C_{mu,cl}=C_mu(z_mu)), (D_{mu,cl}(T)=D_{y,μ}(Φ_{mu,T}z_mu)), and similarly D0, the actual graph principal centers. Center the echo by multiplying it by the inverse of its explicit scalar phase
    exp{ i/h [σ_h (D_{mu,cl}(T)−D_{mu,cl}(0)) − (T−τ_h) C_{mu,cl}] } .
The centered operator is the ordered product
    exp(−i[(T−τ_h)/sqrt(h)] (Hhat−C_cl)/sqrt(h))
    exp(+iℓ (Dhat(T)−D_T,cl)/sqrt(h))
    exp(−iℓ (Dhat(0)−D_0,cl)/sqrt(h)).
These are genuine bounded unitaries (Hhat SA) with centers as stated; no need to claim unbounded commutator domain. One can use actual regular energy spectral cutoff in local tangent analysis, equivalently the true H on these localized packets along the small O√h clock deviation. At fixed graph the original true-source forward/reverse packet approximation and bounded-strength semiclassical observable exponentials apply to these finitely many small displacements on the same regular tube. Since (T−τ_h)/sqrt(h)→ℓ T, their products on localized normalized packets tend to the corresponding product of linear tangent Weyl operators for the ACTUAL graph principal differentials (E_mu,D_{T,mu},D_{0,mu}) centered at the initial reference. This is a norm-convergent tangent result (each insertion moves the center O√h), not a global operator-norm assertion.

Now first take that physical h limit and subsequently μ→0 on the regular homogeneous center. Translation symmetry implies D and C first differentials are entirely homogeneous tangent modes, so no high gravitational mode input is needed. The exact continuum planar charge relation and true graph first derivative convergence give (D_T=D_0+T E) in this linear tangent representation, and the genuine canonical bracket ([D_0,E]= i C_0 I) with actual signed background energy C_0<0. Thus the centered three-pulse echo limit is
    exp(−i ℓ T E) exp(i ℓ (D_0+T E)) exp(−i ℓ D_0)
       = exp(−i ℓ² T C_0/2) I .
Indeed the sum of linear exponents cancels, and their exact central Weyl area is one half of −iℓ² T C_0 (Lean checks the finite area sign algebra). At the level of the actual physical graph packet this yields a genuine state-norm convergent scalar phase for the centered echo. This is a proper multitime test of the original planar dynamical covariance, beyond the equality of an expectation or a one-time commutator. It is compatible with the earlier exact charge-energy Weyl phase but measures a distinct finite-clock/time-retargeted sequence. In contrast to the finite σ uncentered overlap of section 3, the centered σ=ℓ sqrt(h) sequence does recover continuum visibility one with its definite central phase.

The explicit classical Ward defect matters for UNcentered small pulses too. Write (Delta_μ=D_{T,cl}−D_{0,cl}−T C_{mu,cl}=O(μ²)), nonzero at leading order on our actual isotropic example. Then the removed scalar phase is exactly
    exp[i ℓ Δ_μ/sqrt(h)] 
       × exp[i C_{mu,cl} T (σ_h−1+exp(-σ_h))/h].
The second factor tends to exp(+i ℓ² T C_0/2) in the continuum and cancels the centered limit phase, as it should for exact continuum scaling covariance. The first is an actual lattice-Ward phase error of size μ²/sqrt(h). Thus removing or resolving this known classical phase is necessary for a naive uncentered small-dilation coherence comparison: μ²/sqrt(h)→0 would suppress it if the other necessary uniform quantum errors were controlled. This is not a sufficient claim of joint all-mesh true quantum recovery, and at fixed μ the h-first uncentered scalar phase may oscillate without any limit despite the centered quantum phase being well-defined. The measured norm/phase distinction explains why physical centering and order of limits matter.

## 5. Scope

HanLiuPlanarScalingClockEcho.lean checks the true finite monomial energy weight split, endpoint energy difference identity, tangent linear cancellation and central Weyl area sign. The original nonlinear planar covariance, actual graph two-clock Oμ² consistency, sharp homogeneous energy difference, normalized finite-dilation echo and conditional joint resolution bound, and centered small-pulse norm transfer are separately analytic. No modified H or covariant counterterm was introduced. Full nonhomogeneous planar quantum packet norms with unbounded UV fluctuations, all-mesh uniform h estimates, fixed-h continuum and the complete original interacting constrained Hilbert remain open.
