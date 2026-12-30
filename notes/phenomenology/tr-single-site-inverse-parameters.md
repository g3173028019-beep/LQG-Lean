[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Identifying both γ and the extension using just one original geometric preparation

The abstract positive scalar-clock spectrum of the original fixed 4n
model is the same k>0 continuum in every extension. It does not by
itself identify either parameter. On the **one and same first tape
site** e₁=|ν=4⟩ one can nevertheless identify both γ>0 and β mod π
from intensities alone; no second volume label, negative tower
measurement, or a phase reference on the geometric amplitudes is
needed. This is a mathematical inverse problem in this reduced
model, not a proposed astronomical measurement of γ.

Prepare the normalized postselected vector Π⁺e₁/||Π⁺e₁|| and resolve
its scalar energy k=|pφ|/√(12πG) (known clock/energy units). The
calibrated Laguerre–Stone derivation in tr-laguerre-liouville.md gives
its density p(k). Set ℓ=arsinh(1/γ), t=tanh(πk/2), c=cos β, s=sin β.
Exactly, for one unknown constant C>0 (the normalization and overall
detector gain), the tilted intensity is
```
 H(k)=p(k) sinh(πk)/k = C sin²(ℓk+arg(c+i t s)).
```
An unknown *energy-dependent* detector gain is not generally removable
in the Fourier reconstruction below. The locations of true dark nodes
are unchanged by smooth strictly positive gain. The ratio of the
actual direction c+i t s to c+i s has positive real part, so its
phase difference ε(k) is single-valued in (−π/2,π/2). Sharp uniform
bounds for every boundary extension are
```
 |sin ε(k)|≤(1−t)/(1+t)=exp(−πk),
 |H(k)/C−sin²(ℓk+β)|≤exp(−πk),
 |(arg(c+i t s))'|≤t'/(2t)=π/[2sinh(πk)].
```
The first follows from `c²+t²s² −(1+t)² c²s²=(c²−t s²)²`, and is
attained if c²=t s². For the derivative use
`(c²+t²s²)²−4t²c²s²=(c²−t²s²)²`. The tanh identities here use
**the calibrated spectral k**, not the original provisional unnormalized
D19 Fourier weights.

Two explicit inverse readouts follow. (1) Form the Bohr averages
`F(q)=lim_{L→∞} (1/L)∫₀ᴸ H(k)e^(−iqk)dk`. The L¹ error bound
shows that for q>0 the unique nonzero F(q) occurs at q=2ℓ; and
```
 F(0)=C/2,   exp(2iβ)=−2 F(2ℓ)/F(0),   γ=1/sinh(ℓ).
```
These are deconvolved real histogram data, not an assumption of
coherent simultaneous energy/volume amplitudes. (2) With
K sufficiently high that ℓ>π/(2sinh πK), the phase is strictly
increasing on k≥K and its zeros occur one per high π interval.
For any two consecutive energy dark nodes k_j,k_(j+1)>K, write
D=k_(j+1)−k_j and h=arcsin(exp(−πk_j)). Then
```
 |ℓ−π/D| ≤ h/D,
 dist_modπ(β,−π k_j/D) ≤ h(1+k_j/D).
```
Indeed ε has derivative of fixed sign for a fixed β (and is constant
at either axial boundary), tends to zero, and hence |ε(k_j)−ε(k_(j+1))|
≤h, not twice h. Each high root is a simple zero of the unconstrained
amplitude, so the observed intensity has a genuine quadratic dip at
that energy. The estimates quantify finite-band inverse bias, not
sampling noise or guaranteed detector resolution: raw probabilities
are exponentially small in the high energy tail. With ideal data on
any open finite energy interval the real-analytic density and its
unknown constant extend uniquely, but such analytic continuation is
not noise-stable. This does not assert phase retrieval from the
ordinary survival probability |⟨f,Uτ f⟩|² alone.
