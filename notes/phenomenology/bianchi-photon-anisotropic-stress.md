[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual produced Maxwell stress on the anisotropic standard LQC bounce: late directional beam limit and matter-consistency obstruction

The preceding bianchi-all-direction-maxwell.md and bianchi-photon-number.md derived the true all-direction two-polarization Maxwell canonical scattering on the globally constructed massless-scalar near-isotropic standard Bianchi I effective Hamiltonian family [Wilson–Ewing, arXiv:1711.10943](https://arxiv.org/abs/1711.10943), §III.A Eq.36. They proved a finite positive full occupation density but left the direction-dependent late physical stress open. We now derive the exact state-dependent in/out renormalized Maxwell stress difference and its leading asymptotic anisotropy. This connects actual photons to a physical anisotropic matter-source consistency criterion, without inventing modified field equations or assuming a full backreacted LQC solution.

## 1. Actual physical fields from the reduced two-channel canonical problem

Retain the spatial conformal D=diag(e^(2β_i)), the chosen Euclidean fixed coordinate screen U at wavevector k n, |n|=1, and the exact reduced kinetic M=(U^T D U)^-1. Write P(t)=√Σ n_i²/a_i² and dτ=P dt, so K/k=a P, N=(K/k)M. The chosen orientation-preserving canonical frame E^T E=N with χ=E q has Z=Ė E^-1 symmetric tracefree and equation χ̈+[k²I−(Ż+Z²)]χ=0 (dots in this reduction are τ derivatives).

The true physical propagation direction in the comoving orthonormal tetrad is
    ℓ(n,t)=D^-1/2 n /√(n^T D^-1 n)
           =(n_i/a_i)/P .
Define the real 3×2 transverse map
    W=D^-1/2 [I−n(n^T D^-1)/(n^T D^-1 n)] U .
It is precisely the D^-1 longitudinal Gauss subtraction in physical spatial tetrad components. W^T W=M, W^T ℓ=0. Then
    S=(K/k)^(1/2) W E^-1
has S^T S=I₂, S^T ℓ=0 by the exact N=E^TE identity. Thus S is a true orthonormal screen isometry notwithstanding the possibly large condition number of the anisotropic coordinate metric. On each oriented direction choose the orientation so the cross-product map ℓ× agrees with a quarter-turn on its physical screen (sign conventions do not affect the stresses below).

For any canonical complex physical mode χ, the actual comoving electric and magnetic fields (up to a harmless overall electric sign convention) are
    bold E = √(P/v) S (χ̇−Zχ),
    bold B = i k √(P/v) (ℓ× Sχ).
Indeed the electric term after Gauss elimination is a^-2 (K/k) W q̇, and the magnetic term a^-2 i k D^-1/2 n × D^-1/2 Uq; subtracting the longitudinal part in the latter is immaterial to the cross-product, and a^-2 √(K/k)=√(P/v). This recovers the genuine physical stress directly from the canonical system, not from a would-be scalar surrogate.

In the comoving tetrad the minimally coupled Maxwell stress is
    ρ=(|bold E|²+|bold B|²)/2,
    T_ij=δ_ij ρ−Re(E_i Ē_j+B_i B̄_j)
for the normalized complex mode contributions. Sum over the two physical mode columns and integrate with usual wavevector density d³k/(2π)³, then subtract the two chosen states. Since this is the difference of equal-geometry admissible vacuum stresses, local renormalization terms cancel, and we retain all pair-coherence terms. The exact same expression follows from the ordinary covariant Maxwell T_ab applied to their gauge-invariant field-strength two-point difference.

## 2. Uniform late estimates needed for the full stress integral

Normalize the future out matrix solution X(τ,k)=e^(−ikτ)I/√(2k)+o(1) and its physical canonical velocity asymptotically; the actual real potential is integrable and Z→0, giving both out Jost asymptotic conditions. The incoming mode matrix is X α+X̄ β with the usual column convention, where α†α−β†β=I. Prior bianchi-photon-number.md proved the exact uniform bounds for sufficiently small nonzero anisotropy:
    ||β||≤C |ε|(1+|log k|)k^(-δ) for k small, δ=C₀|ε|,
    ||β||≤C_N |ε| k^(-N) for k≥1 and any chosen N,
uniformly in n, together with positivity of the full coordinate-volume number integral. In particular ||α||≤C(1+||β||) by real-frequency Wronskian normalization. Here ε can be chosen so δ<1/2 with no loss of our near-isotropic nonzero family.

To control the actual physical energy and pressure integrands of these modes, for k≥1 on τ≥0 ordinary out Volterra with V in L¹ and Z bounded gives
    ||X||≤C k^-1/2, ||Ẋ−ZX||≤C k^1/2.
For small k, set T=1/k. On τ≥T the out Volterra tail has ∫_T∞||V||/k≤C|ε|, so the same bounds hold there. For 0≤τ≤T propagate the exact two-channel first-order reduction backwards from that endpoint:
    C_X=(Ẋ−ZX)/(−ik),
    p=(X+C_X)/2, q=(X−C_X)/2,
    ṗ=−ik p+Z q, q̇=ik q+Z p .
The interaction coefficient norm is ||Z||≤C |ε|/(1+τ) uniformly in direction, so the earlier tail/central Grönwall bound gives, increasing C₀ if necessary,
    ||X||≤C k^-1/2 k^-δ,
    ||Ẋ−ZX||≤C k^1/2 k^-δ
for all τ≥0 and all n. These physical electric/magnetic mode quantities have uniform polynomial bounds even at small k, where naive plane-wave approximation would not hold at a fixed optical time. The bound with δ<1/2 makes k² times the weakest quadratic estimate k^(1−2δ), times state-difference factors ||β||²+||αβ||, integrable uniformly over k, n; high-k suppression is stronger than any prescribed inverse power. Thus the density and every stress component state difference have a common integrable momentum majorant after removing the explicit positive geometric prefactor P/v. Finite time stress differences are equally finite by smooth evolution. We do not confuse these finite densities with global Fock Hilbert–Schmidt equivalence on infinite spatial volume. Standard Hadamard gauge-invariant field-strength stress differences are valid here since the actual smooth optical mode potential and all derivatives have the all-order Jost high-frequency expansions established in the preceding note; at minimum the explicitly derived difference is finite independently of local subtraction.

## 3. Late stress matrix: pair coherence and actual physical direction

For fixed n and k>0, as t→∞, τ(n,t)→∞ and the out waves are free in the canonical frame. With u an arbitrary complex two-polarization column amplitude, a free traveling wave contributes equal magnitudes of electric and magnetic field factors, transverse to ℓ, and their real symmetric dyad sum on the two-dimensional screen is |u|² times the screen metric. This follows from the elementary two-dimensional identity
    Re[u u† + (J u)(J u)†]=|u|² I₂,
where J is the screen quarter-turn. It remains true for complex elliptical polarization, and Wronskian positivity ensures all the diagonal occupation weights are positive. Embedding with the actual S gives the real three-dimensional screen projector I−ℓℓ^T. Hence the same-frequency diagonal stress difference at late τ is a beam:
    ρ_diag(k,n,t)=(P/v) k Tr(β†β),
    (T_ij)_diag(k,n,t)=(P/v) k Tr(β†β) ℓ_i ℓ_j .
The trace weight follows from Tr(αα†+ββ†−I)=2Tr(β†β) and the normalized free amplitudes 1/√(2k); energy includes the usual factor one half. This statement is about the physical comoving tetrad, not coordinate index stress. Neither the exact duality constraints JαJ^-1=α, JβJ^-1=−β nor a polarization basis assumption is needed for the trace identity; they are independently consistent with it.

For the pair-coherence pieces, the electric time derivative has opposite sign on the two free waves while the spatial magnetic curl has the same ik factor. In the trace density the leading pair terms therefore cancel, as for any free relativistic plane wave. In the spatial stress tensor nonzero oscillatory pair dyads can remain, but every such leading dyad contains e^(±2ikτ(n,t)). Its matrix amplitude is bounded by k ||αβ|| times the physical screen rotation/projector factors, which are independent of k for exactly the chosen n and are norm bounded by one. After subtraction of the free leading asymptotic, the error in the state-dependent integrals tends to zero by dominated convergence at each direction and then over directions, using the exact uniform mode bounds in §2. The free pair term itself vanishes after integrating k by the Riemann–Lebesgue lemma for each fixed n (k²k||αβ|| integrable); the direction-specific τ tends to infinity and the bounded screen factors, even if time-dependent, cannot amplify that vanishing integral. A uniform integrable angular majorant then permits averaging over n. Thus no assumption of time averaging by hand or deletion of anomalous squeezing has been used to infer the asymptotic stress limits.

The exact background has physical expansion a_i(t)=A_i^+ t^(p_i)(1+O(t^-1)), 0<p_i<1, Σp_i=1 on the expanding end, v(t)∼v∞ t, v∞=∏A_i^+>0. Set
    p=min_i p_i,
    P∞(n)=√Σ_(i:p_i=p) n_i²/(A_i^+)².
Then t^p P(t)→P∞(n), uniformly bounded, and on directions with P∞>0,
    ℓ_i(n,t)→ℓ_i^∞= (n_i/A_i^+)/P∞  if p_i=p,
                           0 otherwise.
Directions with P∞=0 are a measure-zero great subspace and their prefactor contribution tends to zero; no limiting direction is needed there. These follow directly from the exact Kasner ends of the original Hamiltonian solution, not a spatial isotropy replacement.

Putting the dominated stress integration together gives the exact physical late state differences
    t^(1+p)(ρ_in−ρ_out) → C_∞,
    t^(1+p)(T_ij^{in}−T_ij^{out}) →
       [1/(v∞(2π)^3)]∫d³k k P∞(n) Tr(β†β) ℓ_i^∞ℓ_j^∞ ,
    C_∞=[1/(v∞(2π)^3)]∫d³k k P∞(n) Tr(β†β) ∈(0,∞).
The strict positivity is guaranteed by the actual nonzero production on an open angular and positive-frequency interval (and the previous full occupation result), since P∞ vanishes only on a measure-zero subset of directions. Finiteness follows from the same exact IR/UV estimates; no guessed angular UV cutoff. The limiting stress tensor in the spatial frame is supported on the least-expanding Kasner eigenspace. In particular when p_min is unique, all leading pressure becomes longitudinal with respect to that axis:
    (ΔT_ij)/(Δρ) → δ_(i,i_min) δ_(j,i_min).
This is the real collisionless late beam anisotropy, despite equal occupation of the two linear polarization modes in the principal axial sector. If multiple p_i share the least exponent, the formula instead gives the finite positive stress matrix on that subspace. We do not replace it by an isotropic radiation fluid; its spatial trace equals its positive energy as required by Maxwell's classical traceless stress difference.

## 4. Consequence for the actual massless-scalar background consistency

The exact driving massless scalar density scales as ρ_φ=P_φ²/(2v²)∼constant t^-2. It decays faster than this true photon difference because 1+p<2. Therefore the state-dependent Maxwell stress difference relative to the actual background grows asymptotically like a positive constant times t^(1−p) for every sufficiently small nonzero anisotropy in the genuine family. No finite scheme change of the local vacuum stress can make both distinct in/out states negligible compared with the same massless scalar background at the expanding end, since their difference is independent of that change. If the physical out vacuum is chosen to have negligible stress on the expanding background, the actual evolved in-vacuum must eventually cease to be a spectator there. Unlike the isotropic background, the source trajectories for a fixed nonzero trace-free anisotropy need not be time-reflection invariant, so we do not infer an absolute late out-vacuum bound from an early in-vacuum assumption alone in this note. The mathematical relative-stress conclusion and its dominant directional pressure are unconditional for the chosen scattering states and actual fixed metric.

This provides a new physical matter-source constraint on interpreting the entire two-ended pure-kinetic anisotropic effective trajectory as a self-consistent semiclassical matter cosmology, rather than just a well-defined scattering background. It does not derive the fully backreacted anisotropic LQC evolution or prove that the local bounce is destroyed by a small radiation field. The ordinary scalar-sector radiation consistency result on the isotropic bounce is separate; there the actual background reflection symmetry was available. BianchiPhotonAnisotropicStress.lean checks finite screen dyad/coherence normalization and dilution-factor arithmetic; the full Maxwell stress, mode estimates, phase-integrated beam limit and physical conclusion are analytic proofs herein and its same-project precursor notes.
