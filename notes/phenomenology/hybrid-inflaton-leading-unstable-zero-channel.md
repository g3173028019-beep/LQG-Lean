[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual full-background normalized leading hybrid inflaton UV-renormalized operator: balanced unstable-pair absolute continuity and fixed-source ordinary physical zero rigging

The previous massive original longitudinal hybrid-inflaton work proves the genuinely unbounded background coefficient a=F_∞^+/4 is self-adjoint and its normalized leading renormalized operator D_lead is a true full background×all-Fock self-adjoint direct integral, with genuine original high-mode subtraction a²Σw^-3. Although the full noncommuting subleading terms have a dense dressed graph and real extensions, their global raw zero spectral rigging remains open. Here obtain a new exact physical spectral channel of the actual full-background **leading normalized renormalized source**, without freezing any background matrix or cutting the Fock space. Its sufficiently negative spectral values of a yield a genuine balanced unstable two-mode pair; the real radial logarithm of the inverted oscillator supplies a regular physical constraint clock. Scope is precisely this leading operator, not the still interacting total constraint.

## 1. Exact original spectral fibre and a genuine nonzero background region

Use the previous true coefficient
```
a=m_scalar² V^(2/3)/4
  −(1/8) B^(2/3)[γ^-2 Ω0²+4πG(3πφ²+m_scalar² V² φ²)]B^(2/3)
```
and its proven self-adjoint closure on finite volume times scalar Schwartz. It is unbounded below: on a fixed actual nonzero volume support, the scalar πφ² coefficient is strictly negative and a modulated compact scalar wave with arbitrarily large momentum makes the expectation tend to minus infinity. All other diagonal terms stay bounded on that sequence and the off-diagonal volume shift has zero diagonal expectation on a one-volume vector. Thus for any fixed nonzero lowest spatial frequency w, the true spectral region ξ<−w²/2 of a has nonzero spectral projection. Choose a bounded compact interval J strictly inside that negative region with nonzero actual spectral measure. This is possible by countable exhaustion of the negative half-line, not an assumption about spectral type or eigenvectors. Let ξ denote a's real spectral value and H_ξ its actual background multiplicity.

The original normalized leading per-real-mode exact oscillator, before its scalar subtraction, is
```
h_(ξ,m)=w_m N_m+(ξ/w_m) X_m^+.
```
Use the earlier all-nonzero-mode finite subtraction convention, for which the counterterm adds ξ²/w_m³ for each real mode. The later convention subtracting only above one fixed W differs by a finite real function of ξ; all the conclusions below hold unchanged after the corresponding scalar phase correction. Both sine/cos real modes for any representative wavevector have the same frequency w and coefficient ξ. Choose one such pair, not an unphysical isolated mode. Their original spatial translation phase rotates these two real oscillators into one another. Choose the reducing sector in which this pair is separately rotation-invariant and all remaining modes have total zero spatial momentum; it lies within the true original net-translation-zero Fock subspace. The leading operator preserves it exactly. All other actual modes, stable or unstable at ξ, remain in the operator, with their original cutoff-renormalized self-adjoint fibre construction already proved.

## 2. Exact balanced unstable pair as radial dilation

For each chosen real oscillator use the actual q,p normalization N=(q²+p²−1)/2 and X^+=q²−p². On ξ in J its true quadratic expression is
```
h = A_ξ p²−B_ξ q²−w/2,
A_ξ=w/2−ξ/w>0, B_ξ=−w/2−ξ/w>0.
```
Let s_ξ=(A_ξ/B_ξ)^(1/4), q=s_ξ Q, p=P/s_ξ. This is an ordinary unitary finite-dimensional canonical dilation, transforming the quadratic part exactly to κ_ξ(P²−Q²)/2, with
```
κ_ξ=2√(A_ξ B_ξ)=√(4ξ²/w²−w²)>0.
```
Rotate the finite-dimensional canonical plane by X=(Q+P)/√2, P_X=(P−Q)/√2 (metaplectic oscillator rotation). Then P²−Q²=XP_X+P_XX, so the quadratic part is κ_ξ times the true self-adjoint dilation generator (XP_X+P_XX)/2. Perform the same transformations on both real oscillators of the pair. They commute with the actual spatial phase rotations of those sine/cos modes, because the canonical squeeze and common rotation act identically on both components. Their finite-ξ implementations are strongly measurable, continuous on J. The sum of the two true pair dilation operators is
```
−i κ_ξ [X·∇_X+1]   on L²(R²_X),
```
plus the exact scalar pair shift e_pair(ξ)=−w+2ξ²/w³ in the stated all-mode subtraction convention (omit that counterterm piece if this chosen pair is in the later finite low range without subtraction). This is the genuine unstable quadratic oscillator realization, not a semibounded positive oscillator approximation.

Restrict to the selected rotation-invariant pair sector. With radius ρ=|X|>0 and σ=logρ, the radial unitary is
```
ψ(ρ)=(2π)^−1/2 ρ^-1 f(logρ),
∫2πρ dρ |ψ(ρ)|²=∫_R |f(σ)|²dσ .
```
The actual pair generator becomes exactly κ_ξ p_σ+e_pair(ξ), p_σ=−i∂_σ, self-adjoint on H¹(R). A change of ξ within J changes κ continuously with positive finite lower and upper bounds. This is the originally balanced unstable sine/cos pair physical amplitude variable, not a fictitious massless or frozen scalar time. In particular the selected region contains genuine ordinary radial waves, rather than an artificial discretization of spectrum of an unstable oscillator.

## 3. Full actual leading direct integral, regular clock and zero spectral density

Keep the entire actual spectator Fock operator h_rest(ξ)^ren (all other modes, with their exact own leading counterterm), which is self-adjoint by the preceding original background-spectral fibre proof; its measurable construction respects the remaining total translation zero sector. Define K_ξ=h_rest(ξ)^ren+e_pair(ξ). The actual D_lead in the selected background and balanced-pair sector is unitarily
```
∫_(ξ∈J)^⊕ [κ_ξ p_σ + K_ξ] dμ_a(ξ)
```
on H_ξ⊗L²(R_σ)⊗F_rest, with the background multiplicity factor untouched. The two operators commute strongly since σ and spectator factors are separate. This is the same exact original leading self-adjoint realization (norm comparison and direct integrals of the actual finite-mode quadratic diagonalizations), not an extension chosen to force a zero mode.

Use the actual unitary gauge multiplication in σ,
```
(U_ξ f)(σ)=exp(−i σ K_ξ/κ_ξ) f(σ).
```
It sends the displayed constraint into κ_ξ p_σ because the derivative term cancels K_ξ exactly; one proves first on simple smooth compact σ vectors in the spectator graph domain and then by the actual self-adjoint spectral product and gauge closure. Thus on this entire selected true background/Fock subspace D_lead has purely absolutely continuous spectrum R. The actual spectator's own spectrum may have arbitrary stable/unstable components, but the radial translation variable's regular Lebesgue spectrum makes the channel absolute continuity independent of them. This is a concrete positive zero spectral channel in the uncompressed quantum background's leading renormalized operator.

For explicit fixed original probes let Φ(ξ) be any square-integrable background/spectator vector section supported in J (can take actual compact spectator spectral test sections for graph convenience), and η∈C_c∞(R) with η̂(0)≠0. Write the actual original probe, under the exact pair transformations, as
```
f(ξ,σ)=U_ξ(σ) η(σ) Φ(ξ).
```
It is a fixed vector of the true leading Hilbert space, independent of window resolution. The ordinary normalized positive zero density for two such probes is
```
lim_(ε→0) 〈f,r_ε(D_lead) g〉
 = conj(η̂(0)) ζ̂(0) ∫_J [〈Φ(ξ),Ψ(ξ)〉/κ_ξ] dμ_a(ξ)
```
for sharp, Abel, Gaussian or other genuine symmetric approximate identities. This follows from the exact gauge and regular change E=κ_ξ p_σ, uniformly bounded κ inverse on J and compact/rapidly decaying Fourier probe. It is positive on diagonal probes and completes the genuine selected physical channel onto the background×spectator sections with measure dμ_a/κ (up to overall conventional lapse normalization). No frozen-geometry lookup of ξ is used; the true background spectral distribution is retained, including any multiplicity.

The actual zero-wave amplitude on each finite log-radius interval follows by the same exact gauge:
```
r_ε(D_lead)f(ξ,σ)
 → (η̂(0)/(√(2π) κ_ξ)) U_ξ(σ) Φ(ξ)
```
strong in local L²(dσ;H_ξ⊗F_rest) integrated over J, by dominated approximate-identity convergence uniform in κ. The true leading physical spectator unitary clock generator is K_ξ/κ_ξ as σ increases. This clock is the logarithm of the *canonically transformed unstable real pair radius*; it is invariant under the source's angular translation phase of that pair. It supplies a genuine regular physical readout in this channel, not an assertion that the unstable oscillator represents a reliable classical proper time or that the full source is stable. In particular the sign of the inverted oscillator explains the ordinary interior zero-shell density rather than a square-frequency endpoint singularity.

## 4. Physical cutoff compatibility on matched actual probes

For the normalized leading cutoff D_R with R including the chosen pair, keep its exact same pair transformation and κ_ξ; only the spectator K_(ξ,R) changes by the original finite-mode subtraction and high free spectators. The previous true leading strong resolvent convergence gives K_(ξ,R)→K_ξ fibrewise. The gauge U_(ξ,R)(σ)=exp(−iσ K_(ξ,R)/κ_ξ) converges strongly on fixed vectors uniformly on compact σ intervals, by the genuine self-adjoint unitary convergence and κ positive. Thus matched fixed-form cutoff probes f_R=U_(ξ,R) η Φ converge in the actual full leading Hilbert norm to f (dominated in ξ). Their actual finite-cutoff zero-window pairing is exactly the same gauge expression as above with κ, independent of R once this pair is included. Hence for these specifically matched true probes the positive density is fully cutoff compatible even along arbitrary simultaneous R→∞, ε→0, and their fixed-τ/local wavefunction comparison follows from the same spectral filter convergence. For the fixed full f used with cutoff D_R, a quantitative norm error relative to the window (e.g. ||f_R−f||=o(ε) for a normalized hard window) would suffice for such a joint path; mere strong norm convergence is not asserted to give uniform normalized-window pairing for that different fixed-probe comparison. Ordinary raw fixed-probe pairing in the exact limiting leading operator is already established independently above.

## Scope

The actual uncompressed full-background leading normalized renormalized source now has a genuine reducing balanced unstable-pair sector with regular zero spectral density of fixed original probes, exact local physical wavefunction, positive channel norm and a nonfrozen-background radial physical clock. This is a mathematically defined leading constraint sector even though the chosen oscillator is unstable. It does not give or claim the raw zero spectral density of the full noncommuting renormalized longitudinal source, unique full interacting self-adjoint extension, or equivalence under the original unbounded densitization. Such mixing could destroy the exact reducing sector; that is the remaining microscopic physical problem. Lean checks actual unstable quadratic coefficient/scaling, canonical rotation and regular root arithmetic; the balanced radial transform, source direct integral, positive rigging and actual cutoff comparison are analytical proofs.
