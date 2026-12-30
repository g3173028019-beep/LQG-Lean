[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The triaxial Lorentzian area exchange becomes an actual nonlinear pendulum on a finite proper dust time

The preceding impulse calculation fixed s=t√j before j→∞. It did not determine whether the linear current could persist on physical proper time t of order one. The answer for the actual homogeneous triaxial classical HLL clock is NO on the trapped side: the two incoming face areas transfer O(√j) area to the third, the exchange turns around, and the areas recur at leading fluctuation scale. The region of libration has an explicit detuning threshold and its frequency remains finite in the physical time t, even as the input areas jp_i diverge. A second, ordered semiclassical limit reaches these trajectories with the original quantum Gauss Hamiltonians; one fixed Planck constant AND one fixed Λ over this long-time quantum limit are not both asserted.

## Exact (not quadratic) starting dynamics and the two scales

Use one finite n³ periodic graph, same ordinary Λ<0 dust, β>0, normalization, diagonal axes and full clover Hamiltonian as in the preceding packet. Set L=|Λ|, v(p)=√(p₁p₂p₃), ε=1/j. For physical face areas j p_i and fast time s=√j t, the actual reduced energy divided by j^(3/2) is EXACTLY
    e_fast=h₀(p)+ε e₀(p,θ),       h₀=L v/3,
where e₀ is the complete three-pair Euclidean plus nested Lorentzian trigonometric polynomial given in canonical-dust-true-lorentzian-triaxial-area-exchange.md. The equality is valid for the genuine positive branch: the original Λ term dominates the bounded angle scalar throughout a compact positive-p neighborhood, with D=0 exactly. The homogeneous diagonal set is invariant under the true classical graph flow by translation and mark-preserving simultaneous half-turns. This is a calculation on an invariant submanifold, not projection of an uncertain full orbit back to diagonal after each time step. The fast equations are
    dp_i/ds=3β ε ∂_{θ_i}e₀,       dθ_i/ds=Ω_i(p)−3β ε ∂_{p_i} e₀,
    Ω_i(p)=−βL v(p)/(2p_i).
All p,θ in the reduced equation are classical graph physical observables in the stated marked triad. No infinitely refined torus or Einstein dust effective potential is substituted.

Choose p* with inverse areas proportional to 1,√2,(1+√2)/2 and m=(1,1,−2); then m·Ω*=0 and there are no other independent integer resonances. Begin at p=p*+√ε I₀ with bounded I₀ and any fixed θ₀. On slow t=√ε s, which is exactly the original physical proper time, define I=(p−p*)/√ε and ϑ=θ−Ω* t/√ε. For every finite T one has uniformly on 0≤t≤T,
    (I,ϑ)=(I_av,ϑ_av)+O_T(√ε),
where the nonperturbative slow limiting equations are
    I_av′=−3β A m sin φ,        ϑ_av′=DΩ(p*) I_av,       φ=m·ϑ_av,
    A=(1+β²)p₁*p₂*/(96β² v*)>0 .
The initial values are (I₀,θ₀). The symbol p_i* means the corresponding fixed positive component, not differentiation.

Proof of controlled averaging: on the finite interval the exact I′ is bounded by a constant while p is in a fixed positive neighborhood; for small ε bootstrap therefore keeps p there and I bounded. Taylor expanding Ω gives ϑ′=DΩ I+O_T(√ε); similarly I′=3β ∂θ e₀(p*,ϑ+Ω* t/√ε)+O_T(√ε). The amplitudes exp(i k·ϑ) associated with its finitely many Fourier modes have uniformly bounded first time derivatives. For each nonresonant k, integration by parts against exp(i k·Ω* t/√ε) bounds its entire time integral by C_T √ε/|k·Ω*|. Only the already calculated pair ±m survives; no infinite collection of small denominators is introduced. The resonant integral equation has a Lipschitz right-hand side on the relevant compact set, so Gronwall gives the displayed O_T(√ε) bound, including through nonlinear turning points. This argument does not require a globally invariant resonant torus for ε>0.

## Stable and unstable clocks; the actual large but reversible area redistribution

Let k=mᵀ DΩ(p*) m. Since DΩ=−βL Hess(v), the rank-one curvature on the true resonant surface is
    k=βL v*/2 · Σ_i m_i²/(p_i*)² >0 ;
indeed 4 mᵀHess(v)m/v=(Σ m_i/p_i)²−2Σ m_i²/p_i² and the first square vanishes on this surface. It follows EXACTLY for the limiting proper-time variables that
    φ″+ω² sin φ=0,
    ω²=3β A k
       =(1+β²)L p₁*p₂*/64 · Σ_i m_i²/(p_i*)²
       =(1+β²)|Λ|(2+3√2)/64
for the given explicit ratios. The normalization of the initial common area scale cancels. φ=0 is stable, φ=π is hyperbolic in this one resonant action/angle pair; this is not a claim about all transverse graph perturbations. If d=mᵀDΩ I₀ is the initial slow detuning, the conserved energy is d²/2+ω²(1−cos φ₀). The libration threshold is exactly d²<2ω²(1+cos φ₀), rotation above it, with the usual separatrix/equilibrium cases at equality. Thus metrics detuned by O(j^(−1/2)) enter a nonlinear lock band, which the older fixed-s spectral line shape alone did not identify.

For I₀=0 write I_av=r m. Launch at φ₀=π/2. Then φ′=kr, r′=−3β A sin φ. The relative phase runs from π/2 to 0 to −π/2 and back. At the first crossing, time T_q=K(1/2)/ω with K(m) the complete elliptic integral in parameter convention, the limiting scaled face actions have r=−√2 ω/k. At twice that time r=0 again, and the full slow orbit returns after 4T_q. In original physical face units, independently at each marked orientation,
    area_i(t)=j p_i*+√j m_i r(t)+O_T(1).
Thus there is an actual, signed, O(√j) transfer from the first two orientations into the third and a finite-time return, not indefinitely growing secular drift. Both Σ_i m_i=0 and Σ_i m_i/p_i*=0, so the leading net total-area change and the corresponding linear volume variation cancel. The rapid connection phases need not recur when the slow actions do. The macroscopic fractional area change is O(j^(−1/2)); the protocol is deliberately resolving this smaller physical scale.

## Which quantum experiment follows it?

For each fixed finite j and T the exact classical orbit stays inside the regular nonzero-volume, strictly timelike Gauss region. The genuine positive fourth-root Hamiltonians admit localized smooth propagation there. Hence at fixed j, letting a separate physical action parameter ħ′→0 on the original graph, genuine Gauss packets concentrate on the above exact orbit and reproduce every bounded continuous test of (A_i−j p_i*)/√j at the specified finitely many proper times. Taking j→∞ afterwards, or a sufficiently small diagonal ħ′_j→0, proves convergence to the nonlinear area changes. No uncontrolled Ehrenfest estimate uniform in j has been inserted. In particular the genuine fixed-Λ, fixed-ħ₀ closing a whole nonlinear resonance period directly remains open, unlike the previously controlled fixed-s quantum impulses.

There is nevertheless an EXACT way to perform a corresponding family at ONE fixed Planck constant while specifying what changes. For R>0 let ħ′=ħ₀/R² and Λ_phys=Λ/R². On the very same graph Hilbert space the actual face areas have A_(ħ₀)=R² A_(ħ′), true volumes scale as R³, and zero-Λ scalar/vector words as R after the exact holonomy–commutator normalizations. Crucially the Λ-shift now scales in the SAME way:
    (2Λ_phys/κ) V_(ħ₀) = R (2Λ/κ)V_(ħ′).
Closure, adjoint, positive fourth-root functional calculus and positive form sums therefore give H_(ħ₀,Λ_phys)=R H_(ħ′,Λ), with identical domains under constant scaling. Consequently exp(−i R t H_(ħ₀,Λ_phys)/ħ₀)=exp(−i t H_(ħ′,Λ)/ħ′). Choose R=R_j large enough at each j. True fixed-ħ₀ runs with the specified varying negative Λ_j, proper times R_j t and measured (A_i^(phys)/R_j²−j p_i*)/√j then concentrate on r(t)m_i, including the first reversal. This construction changes the curvature scale along with the overall geometry; it is not a claim at one fixed Λ and is not a refined continuum universe. It does provide a proper-time quantum realization of the nonlinear exchange without replacing a homogeneous Hilbert-space surrogate for the full graph.

**Verification boundary.** Stock Lean checks the signed Hessian on the resonance, the exact shape coefficient as a cleared polynomial identity, the nonlinear conserved-energy differential, turning-action law and separatrix arithmetic. The full proper-time averaging, phase-space persistence and quantum realization are analytical. The underlying physical terms and Hamiltonian are those of [HLL §§2–4](https://arxiv.org/html/2005.00883v3#S4.SS1); the paper is not claimed to state or contradict this resonant mechanism.