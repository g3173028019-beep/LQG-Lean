[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# First actual nearest-volume leakage of a narrow physical constraint packet

The strict right trace by itself looks like a set of isolated volume oscillators. Its **first correction from the true original gravitational coupling** is measurable in the late scalar clock, even when the chosen boundary reflection leaves a single incoming volume unchanged. In the normalized physical volume basis at fixed n, the upward and downward transition amplitudes have opposite signs and are not equal. Neither an arbitrary finite matrix completion nor a boundary choice creates these sidebands.

Set κ=c²/a², d=√q/a, ω_j=dj, τ=exp(aφ). At constraint energy E the exact right equation is u''+[D²+τ⁻² B_E]u=0 with B_E=Θ/a²+1/4+E/a². In the proper orthonormal version of K=ℓ²(1/n),

    (B_E)_nn=2κ n²+1/4+E/a²=:b,       (B_E)_{n+1,n}=−κ(n+1/2)√[n(n+1)].

The corresponding downward link is −κ(n−1/2)√[n(n−1)], absent at n=1. They follow from the original two signed-volume orientations already identified in this sector, by dividing a source component by √n. The detunings are ω_{n±1}²−ω_n²=d²(±2n+1).

## Exact asymptotic for the actual coupled evolution

Fix the pure future trace e_n in either sign σ∈{−1,+1}. In the expansion with common factor exp(iσ ω_n τ), the central component is

    1+α/τ+γ/τ²+O(τ⁻³),   α=b/(2iσ ω_n),   γ=−b(b+2)/(8ω_n²).

Its phase correction starts at order τ⁻¹; its own single-sign intensity shift at order τ⁻² is −b/(2ω_n²). For k=n±1 the leading **parent-frequency** amplitudes, not free neighbor-frequency boundary amplitudes, are β_k/τ² with

    β_{n+1}=+(c²/(2q))√[n(n+1)],     β_{n−1}=−(c²/(2q))√[n(n−1)].

In fact β_k=−(B_E)_{kn}/(ω_k²−ω_n²). The factor n±1/2 in the genuine volume link exactly cancels half the quadratic detuning. These leading off-diagonal coefficients are independent of E and have no residual a dependence after expressing d²=q/a²; scalar-clock decay still depends on a through τ.

To justify the remainder in the **full** Hilbert evolution, use the above central coefficients and put β_k/τ²+δ_k/τ³ in each neighbor, with δ_k=[4iσ ω_n β_k−(B_E)_{kn}α]/(ω_k²−ω_n²). The central residual coefficients at τ⁻² and τ⁻³ vanish by −2iσ ω_n α+b=0 and (2+b)α−4iσ ω_n γ=0. In a neighbor the two coefficients cancel by the defining β_k,δ_k. The remaining finite-support residual, now including the real missing n±2 links of the stencil rather than discarding them, has norm ≤C_{n,E₀}τ⁻⁴ uniformly for 0≤E≤E₀ and τ≥1. The true backward full propagator with zero future trace corrects this residual in X₁ by O_{n,E₀}(τ⁻³), since its integrated absolute forcing is bounded by C/(3τ³). Completeness at the right endpoint identifies the corrected wave with the desired one. Thus the formula is the asymptotic of a true infinite-volume solution; the trial stencil is finite solely for estimating its residual. The expansion is for fixed n, not a claim uniform in n/T².

## Positive-band state and actual conditional volume probabilities

Let U preserve e_n up to phase so the incoming and outgoing strict fluxes are supported at the same volume n. The [normalizable positive-band packet construction](lqc-actual-on-shell-clock-packet-synthesis.md) averages the true solutions at 0<E<ε with those fixed signed traces. Its leading central standing amplitude is z(τ)=g₊exp(iω_n τ)+g₋exp(−iω_n τ). To both neighbors the same z is transported with the real coefficients β_k τ⁻²; the O(τ⁻³) error is uniform on a fixed bounded small positive band. The choice of standing-wave phase cannot remove this leading finite-clock observable.

Condition the actual volume PVM on a finite late scalar interval τ∈[T,RT], fixed R>1, using its original dφ norm (in u variables it weighs with τ⁻²dτ). Put K_R=(1−R⁻⁵)/[5(1−R⁻¹)]. Then

    Pr(n+1 | clock interval)=(c⁴/(4q²)) n(n+1) K_R T⁻⁴+O(T⁻⁵),
    Pr(n−1 | clock interval)=(c⁴/(4q²)) n(n−1) K_R T⁻⁴+O(T⁻⁵).

At n=1 the absent zero slot has exactly zero probability. The sum of probabilities farther than one step from n is O(T⁻⁶), including its moment weighted by (k−n)² for fixed n. For the estimates, the nonoscillating part of |z|² is G=|g₊|²+|g₋|²>0. In the central clock normalization ∫_T^{RT}τ⁻²|z|²dτ=G(1−R⁻¹)/T+O(T⁻²); for the neighbor numerators the nonoscillating term is β_k² G(1−R⁻⁵)/(5T⁵). Integration by parts bounds the residual double-frequency oscillation in a neighbor numerator by O(T⁻⁶). The norm remainder on the other volume channels is O(τ⁻³) in K₁, which controls both second number moments and ordinary probability. The auxiliary normalization of the full state cancels in these conditional counts, not in the overall probability of obtaining the late window.

Consequently, for n>1 the up/down probability ratio tends to (n+1)/(n−1), while for every n≥1

    E[N | interval]−n=(c⁴/(2q²)) n K_R T⁻⁴+O(T⁻⁵),
    Var[N | interval]=(c⁴/(2q²)) n² K_R T⁻⁴+O(T⁻⁵).

The finite-clock mean thus rises slightly even though the *asymptotic* reflection returns the same definite volume. These are countable-lattice conditional predictions of this fixed original LQC model and packet, not an observed cosmological drift or a claim of generic volume growth under arbitrary reflecting domains. A background with a different leading outgoing volume mixture cannot be substituted without accounting for its order-one counts.

The targeted Lean 4.37.1 leaf `LQCExponentialTrueVolumeNeighborSidebands.lean` verifies the driven central and transverse cancellation equations, true detuning factors, signed squared neighbor amplitudes/difference, ghost endpoint, and exact finite-window prefactor. Control of the infinite-dimensional propagator error and actual narrow-band measurement are analytic.
