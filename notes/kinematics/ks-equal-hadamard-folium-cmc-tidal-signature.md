[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The CMC sign ambiguity is visible one symbol later as the actual tidal Weyl tensor

**Problem sharpened.** The previous Hadamard–ADM result left two vacuum data with the same spatial metric and the same massless Fock folium: Kⱼ=S+HⱼI with H₂=−H₁ constant and common trace-free S. Are those physically indistinguishable to massless matter on the initial surface? Not in general. The next universal equal-time singularity measures the **difference of the two vacuum electric Weyl tensors**, not another choice of Fock vacuum or a gauge-dependent trace of the Barbero connection.

Use the same compact smooth, vacuum, oriented spin Cauchy setting and normal proper-time transported spin frame as in 'ks-hadamard-cauchy-shear-adm-reconstruction-and-kasner.md'. Let d=H₂−H₁, Q=P^Had₂−P^Had₁. Any two Hadamard choices on one spacetime differ smoothly. Q was order ≤−2. For a Weyl species its actual principal homogeneous symbol at that order is
σ₋₂(Q)=σ·P_n^⊥(ΔE_W n)/(4ρ²),       ΔE_W=d S,
where E_W is the vacuum electric Weyl tensor, ρ the shared intrinsic covector frequency, and n its unit spin-frame direction. In particular Q is generally **not** order −3 even though the vacua lie in the same normal representation. The projection readout for directions n measures the trace-free symmetric ΔE_W uniquely, using axes and bisectors. This is an equal-time singularity/coefficient comparison on genuine GR developments, not a claim that a single particle measures a tensor exactly.

## Derivation on general, not just homogeneous, data

Write D for the instantaneous massless spatial Dirac Hamiltonian and P^s=1_{D<0} (smooth the finite kernel if necessary). Put G=P^Had−P^s. With p=(1−σ·n)/2, true Dirac propagation and idempotency give
σ₋₁(G)=σ·(n×ṅ)/(4ρ),          i(Ṗ^s+Ġ)=[D,G].
These are pseudodifferential equalities modulo smoothing at the needed orders; see the Hadamard construction of [Gérard–Stoskopf](https://arxiv.org/abs/2108.11630) for the actual Cauchy projections. At the common slice D, n, ρ, ṅ and σ₋₁(G) are identical. Crucially, Ḋ₂−Ḋ₁=−dD under the common half-density identification: the metric velocities differ by a **spatially constant** homothety, the spin frame varies accordingly, and the full spatial spin connection is invariant under that constant rescaling. Thus Ṗ²_s−Ṗ¹_s is smoothing; it is the derivative of an instantaneous sign under a scalar dilation. Treating it as a nonzero potential would create an artificial lower symbol.

Let κ=n·K n, so ρ̇/ρ=−κ and ṅ=−P_n^⊥ S n. Direct differentiation at fixed coordinate covector gives
P_n^⊥ n̈=P_n^⊥(K²−K̇)n−2κ P_n^⊥ S n.
The vacuum normal-time evolution in the orthonormal transported frame is K̇=−Ric(h)−3HK+ΛI, with sign fixed by K=+ḣ/2. For K=S+H I and fixed H² the two branches obey
Δ(K²−K̇)=5d S modulo scalars,       Δκ=d.
Hence Δn̈=3d P_n^⊥ S n (n·n̈=−|ṅ|² is the same). Differentiating σ₋₁(G), including the factor 1/ρ, gives
σ₋₁(Ġ₂−Ġ₁)= d σ·(n×S n)/(2ρ).
Subtract the two evolution equations on the shared slice. Since Q is order −2, its commutator with the common D at order −1 is just the matrix commutator with ρσ·n; all spatial derivative terms are lower order here, even on an inhomogeneous h,S. The leading part of Q is off-diagonal by idempotency. Therefore
[ρσ·n, σ₋₂(Q)]=i d σ·(n×S n)/(2ρ),
which proves the coefficient. Traceless projection of Ric+3HK−K² is the vacuum electric Weyl tensor (Λ terms are scalar and common), so the measured difference is exactly dS. In particular this does not assume a spatially homogeneous field and does not misidentify spatial connection curvature with spacetime curvature.

## Finite particle number versus tidal frequency moment

A frequency-weighted, positive comparison functional is B(Λ)=‖Q |D|^(1/2)1_{|D|≤Λ}‖²_HS. It specifically weights the discrepancy between two physical Hadamard polarizers by **intrinsic spatial frequency**. It does not equal a generally covariant stress-energy difference or the generator of time for either spacetime. The local phase-space trace and tr(σ·v)²=2|v|² give
B(Λ) = [log(Λ/Λ₀)/(80π²)] ∫ |ΔE_W|² dvol_h + O(1)
for one two-component Weyl field; four-component massless Dirac doubles it. The angular average is |ΔE_W|²/5. Lower symbols are trace class with this weight; the compact local Weyl remainder contributes O(1) to the critical order. Thus adding finite *frequency-weighted* similarity to mere normal equivalence distinguishes the two CMC signs whenever S≠0 somewhere and H≠0. No claim that an ultraviolet laboratory experiment on one copy has unbounded precision. When S=0 this coefficient vanishes; it gives no signal in that case.

For the actual compact Kasner pair K_flat=(3,0,0) and K_curved=(1,−2,−2), ΔE_W=±diag(4,−2,−2), giving exactly 3 Vol(T³)/(10π²) times log Λ per Weyl species, even though the two three-metrics and Hadamard folia agree. The normalized two-point symbols, positive frequency moment and classical four-curvature thus agree on *which* difference the bare equivalence relation lost.

**Proof grade.** Stock Lean verifies the signed vacuum electric/acceleration tensor polynomials in an eigenframe, both normalization cancellations, angular and genuine Kasner arithmetic; microlocal propagation and critical-order trace are analytic. This is a refinement of the CMC exception, not a statement that a Hadamard representation alone contains the full data.