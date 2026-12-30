[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual off-extension volume preparation: projected yield, scalar-clock spectrum and ultraviolet loss

**Experiment being compared.** On the original positive 4n mLQC-I tape (fixed γ>0), take the unit *kinematic* geometric vector which, in a known extension, is the negative bound mode Φ_b(s)=√(2b)J_b(s), b>0. Its original n-th amplitude is √(2b)bₙ(b) from the calibrated transform. The source extension is β_src=π/2+πb/2 mod π. In a different quantization β project this **same** tape onto the positive gravitational spectrum. Its success probability is P_β(b); if successful it is an ordinary normalizable positive-frequency scalar-clock state. No change of a coupling in physical time, or negative scalar-frequency state, is assumed. The question is which spectral/readout differences survive this specified change of extension and conditioning.

## Exact transfer amplitude at every gravitational energy
Let w=π/2. For purely imaginary ν=ik, k>0, or real ν>0, b≠ν, integrate the Bessel Wronskian identity:
```
 (s[J_b′J_ν−J_ν′J_b])′=(b²−ν²)J_b J_ν/s ,
 ∫₀∞ J_b(s) J_ν(s) ds/s = (2/π) sin[w(b−ν)]/(b²−ν²).
```
The origin Wronskian is zero since b+Re ν>0. At infinity, the actual cosine/sine Bessel asymptotics give (2/π)sin[w(b−ν)], with this sign. At identical positive order the continuous limit is 1/(2b). The integral uses the symmetric real radial kernel, not a complex overlap requiring conjugation of both orders. Combine with the true positive Stone row √(2k/sinhπk)Re[(T/|T|)J_ik]. With t=tanh(wk), D²=sin²β t²+cos²β and Nβ=√(2k/sinhπk)sinh(wk)/D,
```
 F_{b,β}(k) = − (2√(2b)/π) cos(β−wb) Nβ(k)/(b²+k²) ,
 ρ_{b,β}(k)=|F|²
  = 8 b k t cos²(β−wb) / [π² (b²+k²)² (sin²β t²+cos²β)] .
```
Indeed Re[(sinβ t+i cosβ)sin(wb−iwk)]=sinh(wk)[sinβ sin(wb)+cosβ cos(wb)]. The same negative sign as in T/|T| survives here. This reproduces P=0 identically for β=β_src and gives P>0 in every other extension. For mirrored β and π−β the shapes of F differ **only by a real overall constant**. Conditional on positive projection (both yields nonzero), the entire normalized scalar-spectrum and every scalar-time survival amplitude agree exactly, not just at low energy. The two yields are in ratio cos²(β−wb):cos²(π−β−wb). This indistinguishability concerns measurements diagonal in k or scalar-clock survival of the given states; physical geometric-volume measurements need not agree because their spectral rows depend on β.

An independent total-yield calculation uses the true gravitational negative tower aⱼ=a₀+2j>0:
```
 P_β(b)=1−(16b/π²)cos²(β−wb) Σⱼ aⱼ/(aⱼ²−b²)² .
```
Omit this expression at b=aⱼ; at coincidence the matching bound vector has P=0. Away from it the sum is absolutely convergent; use 4ba/(a²−b²)²=1/(a−b)²−1/(a+b)². Example: the old horizontal b=1 mode projected in the vertical quantization (aⱼ=2j+2) has P=1−4/π², by an elementary telescoping sum over odd squares, and the unnormalized positive density is 8k coth(wk)/[π²(1+k²)²]. In reverse, the old vertical b=2 mode projected horizontally has P=1−8/π². The pair compares different original source states; it is not a symmetric two-state transition probability.

## Real scalar-clock duration: finite mean, infinite variance, nonquadratic onset
For every nonmatching target the high-energy tail is C k⁻³+O(k⁻⁵), C=8b cos²(β−wb)/π²>0. Near zero the exact density is bounded (and O(k²) off vertical). Thus the conditional clock-frequency distribution has every positive moment of order <2, but **no second or higher moment**. In particular the original positive scalar-clock generator has finite mean but infinite variance in the prepared state. Fix β,b (no soft limit); let μ=P⁻¹∫kρ dk and A(τ)=P⁻¹∫e^(iτk)ρ dk. Then
```
 1−|A(τ)|² = (C/P) τ² log(1/|τ|)+O(τ²),
 Im A(τ)−μτ = −π C/(4P) τ|τ|+o(τ²).
```
For the first term, subtract C 1_{k≥1}/k³ from ρ, leaving a finite absolute second moment. The real tail integral ∫(1−cos(kτ))dk/k³=(τ²/2)log(1/|τ|)+O(τ²). For the imaginary tail integrate twice: ∫₀∞(sin u−u)du/u³=−π/4. The finite-second-moment remainder is imaginary o(τ²) after its linear term is removed. Squaring A produces the stated coefficient, not half of it. In the concrete b=1→vertical case the leading survival-loss coefficient is exactly 8/(π²−4). This is the conditional state's actual positive scalar time readout. Independently the clean F/Nβ is even meromorphic near positive real k and the origin: any physical clock with a finite *positive geometric volume* moment must be τ=0 by the two-clock strip argument. Nothing here asserts a finite geometric-volume moment there.

## Same preparation at soft scales: a direct test of the operator limit
Set b=rK, r>0 fixed, cotβ_K/(wK)→q finite, sinβ_K→1, K↓0. For ξ>0 the exact density obeys
```
 Kρ_{rK,β_K}(Kξ) → (4r/π) ξ²(r+q)² /[(ξ²+r²)²(ξ²+q²)] .
```
This is independently the squared transform of the unit exponential √(2r)e^(−rX) by the [actual-volume Robin kernel](tr-soft-volume-robin.md): ∫e^(−rX)(ξ cos+q sin)dX=ξ(r+q)/(r²+ξ²). For q≥0 the total positive probability tends to 1. For q<0 it tends to (r−|q|)²/(r+|q|)². To verify total probabilities without interchanging a large-energy tail, use the negative tower. Every deep level contributes a sum O(K) by the displayed exact overlap identity, uniformly using aⱼ bounded away from 0 and aⱼ≳j+1. The only possible shallow level a_K has a_K/K→|q| when q<0; its overlap with the old mode is
```
 (2√(a_K b)/(a_K+b)) sinc[w(b−a_K)],    sinc t=sin(t)/t .
```
This holds continuously at b=a_K. Its square tends to 4r|q|/(r+|q|)²; if q=0 even an o(K) newborn has vanishing overlap. The remaining continuum limit has exactly the stated mass: put a=|q|. The elementary integral J=∫₀∞ξ²dξ/[(ξ²+r²)(ξ²+a²)]=π/[2(r+a)], including coincident values and a=0. Differentiation −∂ᵣJ/(2r) gives π/[4r(r+a)²]. Thus the positive densities converge in L¹ by Scheffé. This gives convergence of every bounded time readout, not only a Wronskian pointwise limit.

Conditional on a nonzero postselection, the **normalized** limiting density is
```
 ρ_cond(ξ) = (4r/π) (r+a)² ξ² /[(ξ²+r²)²(ξ²+a²)],   a=|q| .
```
It holds even when q=−r and success vanishes asymptotically, along paths where P_K is nonzero: compare instead with the exactly mirrored β at each K, for which success tends to 1 and conditioning gives the identical distribution. If the modes match at finite K, no conditional state exists at that K. The limiting second scalar-frequency moment is **r(r+2a)**, by J−r²[−∂ᵣJ/(2r)]. More generally its positive moments exist for orders <3 and fail for orders ≥3. Thus the effective (rescaled) scalar-clock variance is finite, although the variance of each microscopic rescaled state is infinite for every K with nonzero yield. This is a concrete physically specified failure of exchanging the unbounded observable and the strong threshold limit. It does not contradict norm convergence of the states, the strong-resolvent theorem or convergence of the bounded temporal measurements. At q=±r and a nonzero yield the limiting mean is 4r/π and the variance is (3−16/π²)r² (a single elementary integral over ξ³/(ξ²+r²)³).

**Verification boundary.** Genuine all-k radial/calibration and time-limit statements above are analytic, not whole Lean-checked theorems. The stock component certifies rational clock-density factors, reflected yield dependence, pole telescoping and second-moment identities. No new physical bound particle is introduced.

Stock Lean 4.37.1, ThiemannExtensionTransfer 6e87fa57e052c2be79ed54de848d7a52d293dd05fca2a4660efe3713bebbc240.
