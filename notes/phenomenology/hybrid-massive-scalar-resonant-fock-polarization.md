[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual massive hybrid scalar: a positive resonant two-ended Fock prescription with provable complete source transfer

The original effective massive hybrid scalar equation, its two-ended resonance and true high-k crossover were established in hybrid-massive-scalar-global-resonance.md and hybrid-massive-scalar-resonant-crossover.md. An ordinary fixed-k stationary adiabatic out mode does not exist on the full massive oscillatory tail. Here construct a specified alternative **asymptotic resonant complex polarization** of the exact same source dynamics, and prove a whole class of such choices induces genuine in/out Fock unitaries and finite ultraviolet produced energy on the original compact torus. No effective equation or background is altered; the additional prescription is a state/complex-structure choice, not claimed to have been chosen or uniquely required by the source.

## 1. A genuine tail-local positive polarization, propagated to the true resonant ends

The actual scalar canonical equation on the complete effective background is v_k''+(k²+s_s(η))v_k=0, with s_s of the original hybrid mass formula. Fix an arbitrary reference finite time η0. At each sufficiently large k choose two actual cosmic clock slices
```
t_±(k)=± L(k),  L(k)=L_* (k/k_*)^α,
0<α<1/2,
```
with fixed positive dimensional constants L_*,k_*. These slices tend to their respective actual complete tails as k→∞ but do so before the extremely late fixed-k resonance onset t~k^6. Given the true background, their conformal times η_±(k) are determined exactly; no background freezing is performed. Physical wave frequency k/a(t_±(k)) still grows without bound since a~|t|^(2/3). At each slice use the actual instantaneous positive canonical frequency ω_k(η)=sqrt(k²+s_s(η))>0 to define one normalized mode by
```
v_k(η_±)=1/√(2ω_k(η_±)),
v_k'(η_±)=−i ω_k(η_±) v_k(η_±).
```
Normalization has unit conserved canonical Wronskian. Evolve these modes by the actual unique full symplectic mode equation everywhere, including toward the complete resonant ends, and regard their coefficients in the exact real growing/decaying asymptotic bases from the prior source result as defining the two complex polarizations on the actual global solution space. For the finitely many low torus modes not covered by the high-frequency inequalities one may choose any actual normalized complex mode data at finite slices; this affects neither Fock ultraviolet equivalence nor its existence.

This prescription does not assert the mode is ordinary adiabatic at its own final infinite time, which is impossible. Each fixed k has the actual asymptotic growing/decaying coefficients. It is a mode-dependent **resonant** in/out choice, tied to local true positive frequency on deep tail slices, not the naive free oscillator at infinity. The previous exact k^-6 growing coefficient theorem applies to any such positive mode with early detuned high-k data (its initial slice here is still far before resonance; the same matching proof begins there). One may also infer that coefficient by the comparison with fixed finite-time positive data below, since their negative-frequency contamination tends to zero and both carry growing coefficients with conjugate phase.

We prove this out/in choice is genuinely all-mode and insensitive to the timing constants in the stated class.

## 2. True source derivative estimates on the widening massive time interval

The actual massive homogeneous tail gave a(t)=a∞ |t|^(2/3)(1+O(|t|^-1)), H=O(|t|^-1), Hdot=O(|t|^-2), ρ=O(|t|^-2), θdot=m+O(|t|^-1). The true effective scalar mass can be expressed exactly as
```
s_s=a²[m²+6mH sin2θ+R(t)],
R=−(4πG/3)(ρ−3P)+48πGρ sin²θ cos²θ=O(|t|^-2).
```
The polar identities for ρdot,Hdot,θddot imply the first two cosmic derivatives of R are O(|t|^-2): the trigonometric factors have bounded first and second derivatives, while ρdot=O(|t|^-3), ρddot=O(|t|^-3). Similarly Hdot,Hddot=O(|t|^-2), θddot=O(|t|^-1), using the true scalar acceleration equation (or derivative of the polar equations). Thus for both tails the successive absolute bounds are
```
|s_s|≤C(1+|t|)^(4/3),
|∂_t s_s|≤C(1+|t|)^(1/3),
|∂_t² s_s|≤C(1+|t|)^(1/3).
```
The large second-derivative term comes from the actual rapid oscillatory resonance source, not from the derivative of the monotone a² alone. Multiplying by a to differentiate in conformal time gives
```
|s_s'|≤C(1+|t|),
|s_s''|≤C(1+|t|)^(5/3).
```
On every central finite interval all source masses and derivatives are smooth and bounded (ρ>0 at finite time, including bounce and scalar turns).

Consequently on the true conformal interval between η0 and η_±(k), with cosmic extent bounded by C(1+L(k)), we have
```
sup |s_s|≤C(1+L)^(4/3),
sup |s_s'|≤C(1+L),
∫ |s_s'| dη≤C(1+L)^(4/3),
∫ |s_s''| dη≤C(1+L)^2,
∫ |s_s'|² dη≤C(1+L)^(7/3).
```
For example dη=dt/a and the large-tail integrands become respectively O(t^(1/3)), O(t), O(t^(4/3)); the finite center contributes a harmless constant. All bounds hold on the widening actual source time intervals, with constants independent of high k. In particular |s_s|/k²=O(k^(4α/3−2))→0 uniformly for the selected α, so throughout each interval ω_k≥k/2 and finite-time adiabatic coordinates are well-defined for high modes. No negativity of individual low frequencies near bounce enters the ultraviolet proof.

## 3. Actual canonical instantaneous-frequency evolution on the widening interval, with finite energy bound

Use exact instantaneous polarization with Wronskian convention as above. For a harmonic equation v''+ω²(η)v=0 with positive real ω, its exact instantaneous complex oscillator coefficients after extracting dynamical phase θ(η)=∫ω satisfy
```
α' = λ exp(2iθ) β,   β'= λ exp(−2iθ) α,
λ=ω'/(2ω)=s_s'/(4ω²).
```
This is the usual exact first-order system from canonical pair (v,v'), not the approximate second-order WKB mode equation. Initialize at one endpoint with α=1,β=0. The same bounds apply reversing the interval. Wronskian gives |α|²−|β|²=1.

The exact integrated ∫|λ|≤C k^-2(1+L)^(4/3) tends to zero. Gronwall gives uniform |α|+|β|≤C across the widening interval. To improve sufficiently for energy summability integrate by parts once in the exact β integral using derivative phase −2ω. Here ω≥k/2, and
```
|λ/ω|≤C k^-3 |s_s'|,
|(λ/ω)'|≤C[k^-3 |s_s''|+k^-5 |s_s'|²],
|(λ/ω)α'|≤C k^-5 |s_s'|²
```
by ω'=s_s'/(2ω) and the exact α' equation. Therefore including both actual endpoint terms,
```
|β_k| ≤ C[k^-3(1+L)^2 + k^-5(1+L)^(7/3)]
      = O(k^(-3+2α)).
```
This estimate applies to the genuine transfer between those actual k-dependent tail-slice positive modes and the fixed finite slice's actual instantaneous positive normalization. It is much stronger than a crude fixed-interval high-k estimate extended without controlling its constants; it explicitly accommodates the massive growth and rapid oscillatory derivative of the real source mass. Because α<1/2 it is o(k^-2) with a definite power margin.

The reference finite-time instantaneous high-k polarization differs from the usual original massless high-k Fock definition by a diagonal oscillator squeeze of order s_s/k² at that fixed slice, which is square summable in 3d but by itself at the borderline for energy. For the produced-energy conclusion compare using the actual instantaneous-frequency (or any higher-adiabatic Fock-equivalent with finite-energy difference) at the finite slice, as done above; the two tail polarizations themselves have finite-energy difference regardless of whether one also chooses to compare to a massless instantaneous energy at finite slice.

## 4. Genuine full resonant in/out Fock map on the original torus

At the common finite slice η0, the two chosen exact mode sets define Wronskian-normalized complex structures; their Bogoliubov transformation is the composition of the actual two transfers just bounded. Since α_k is uniformly bounded and tends to a pure phase, the composed off-diagonal coefficient satisfies the same
```
β_k^(res,in→out)=O(k^-3+2α).
```
This is the actual map between the two complex polarizations on full global solutions, equivalently between their actual resonant coefficients at the respective infinite ends: there is no dependence on an arbitrary finite-time comparison because the exact symplectic propagation is unique and changes both by the same map. The source mode equations have never been modified. On the true T³ lattice both
```
Σ_k |β_k|² <∞,   Σ_k k |β_k|² <∞
```
by the original three-dimensional mode measure (the latter compares to ∫ k³ k^(-6+4α)dk and α<1/2). Thus the full resonant in/out transformation is genuinely a Fock unitary (Shale criterion) with finite high-frequency produced conformal free energy between these chosen polarizations. This answers the existence question of a positive complete scalar **resonant** Fock construction, which differs from the impossible ordinary stationary massive out vacuum.

Moreover any two such choices of α in (0,1/2), positive timing constants L_*,k_* and finite low-mode data are in the same Fock-unitary class with finite UV energy difference, by applying their proved estimates to the common finite slice and composing. So the affirmative construction is not delicately dependent on a single timing exponent or fixed cutoff. The actual exact growing-tail coefficient is still the mass-resonance law of the prior packet; the late modes are physical resonant solutions, not waves claimed to remain adiabatic as t→∞.

## Scope

The actual source massive scalar full equation has a rigorous two-ended global Fock scattering prescription once a resonant polarization is explicitly selected, with a robust class of tail-local high-momentum matching choices and finite UV production. This is not a uniquely preferred source vacuum or a replacement of its usual finite-bounce NO-AHD conditions; the ordinary asymptotic massive plane-wave/adiabatic out polarization remains mathematically unavailable because of the proved resonance. A recipe for how the microscopic quantum background selects any member of this class is separate. The original compact T³ perturbations have no k→0 accumulation; an infrared spectrum in noncompact space or observational primordial spectrum is not inferred. The full microscopic coupled UV source rigging/backreaction also remains separate.

Lean boundary: HybridMassiveScalarResonantFockPolarization.lean checks the instantaneous-frequency derivative algebra, integrated coefficient derivative, and symplectic composition identities. True widening-tail estimates, mode-dependent source propagation, exact mixing integration by parts and all-mode in/out Fock conclusions are analytic proofs.
