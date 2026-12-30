[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Counting the crossing mode from actual physical volume scattering

**Observable.** For positive physical packets with smooth compact spectral profile f, past and future *measured* centers of the translated original log-volume combine to give ∫|f(k)|²Dβ(k)dk, as proved from the true lattice in [the original scattering note](tr-physical-volume-scattering.md). Vary β for the same spectral preparation. The Γ contribution 2 Re ψ(1+ik) and all common choices of log-volume origin cancel exactly. The relative shift density is thus
```
 Dβf−Dβi = dβf−dβi,      dβ(k)=−π sin(2β)/[cosh(πk)+cos(2β)] .
```
The integrals below describe a spectral *scan* of these actual centers, not an unnormalized constant spectral state. No negative energies appear among the incoming positive scalar-clock measurements.

## Exact crossing-count rule, including threshold resonances
Let β run continuously on the real lift of the extension circle (period π). For a nonvertical extension write β=mπ+b with −π/2<b<π/2, m integer. The extension part of the volume scattering phase is minus exp[−2i arctan(tanh(πk/2) tan b)]. Its continuous variation as k runs from 0+ to ∞ is exactly −2b, irrespective of phase conventions at a single k. For vertical β=(m+1/2)π the entire residual phase is a constant and its derivative vanishes; define c(β)=m+1/2 there, and c(β)=m at all nonvertical points in that same branch notation. Then
```
  (1/2π) ∫₀∞ [Dβf(k)−Dβi(k)]dk + (βf−βi)/π = c(βf)−c(βi).
```
Proof: for each endpoint, ∫dβ=2πc(β)−2β, including at the vertical points. The noninteger endpoint term on the left is necessary: the independently calibrated high-energy extension phase ratio is exp[−2i(βf−βi)], not always one. Using only a principal argument discards the count. On lifted loops β→β+π the continuum endpoints coincide but one crossing is counted.

Why does the integer on the right count anything physical? In this original gravitational extension the negative orders obey κ≡1+2β/π mod 2, κ>0. Increasing β past (m+1/2)π brings in a *new normalizable negative-energy eigenfunction*: κ rises continuously from 0 on the higher side. On the lower side the lowest positive order approaches 2, not 0. At the point itself J₀ is nonnormalizable. No other level traverses zero there. Thus c(βf)−c(βi) is the signed number of these entrances on the path, with half weight for an entrance precisely at a boundary. One can instead count oriented paths piece by piece. Neither the half-weight nor the whole crossing introduces a zero or negative mode into the positive scalar-frequency Hilbert space. This is an extension-dependent threshold-count identity, not a Fredholm index of Hβ at its essential threshold and not a finite count of the whole negative tower.

## How much spectral resolution is needed to see the crossing?
Set w=π/2, 0<κ<1, β±=π/2±wκ. Exactly one negative mode has just entered the plus side near threshold. The true positive-channel delay difference and its integrals have *no* unspecified background:
```
 Lκ(k)=Dβ+(k)−Dβ−(k) = 2π sin(πκ)/[cosh(πk)−cos(πκ)] >0 ,
 ∫₀ᴷ Lκ(k)dk = 4 arctan[tanh(wK) cot(wκ)] ,
 ∫₀∞ Lκ(k)dk = 2π(1−κ).
```
Differentiate the middle expression or subtract the two real arctangents. On setting its value to half the total, the identity tan[(π/2−a)/2]=cos a/(1+sin a) gives the unique half-weight cutoff
```
                    K_half = log[1+2 sin(πκ/2)]/π .
```
In particular K_half/κ→1. Thus the change of one level is not seen uniformly over a fixed positive k band. As κ↓0, κLκ(κξ)→4/(1+ξ²) for every ξ≥0. The functions are nonnegative, with integral 2π(1−κ), while the limiting function integrates to 2π. Scheffé's argument (dominated convergence for the minima) gives **L¹** convergence on the full rescaled half-line, in turn Lκ(k)dk ⇀ 2πδ₀ on [0,∞). A fraction →(2/π)arctan c of the total weight sits below cκ. Thus normalized packets fixed away from threshold have vanishing contrast, even while the integrated count tends to one. Taking normalized fκ(k)=κ^(-1/2)h(k/κ) on compact positive support yields a finite *scaled*, actual log-volume shift contrast:
```
 κ ∫ |fκ(k)|² [Dβ+(k)−Dβ−(k)]dk → ∫ |h(ξ)|² 4/(1+ξ²)dξ .
```
The two limits here are ordered: the incoming/outgoing log-volume centers are defined first for fixed κ and smooth h, and then their difference is scaled. The independent [Robin strong limit](tr-soft-volume-robin.md) at k=Kξ gives the same delay directly on the limiting channel: its future/past multiplier is (ξ+iq)/(ξ−iq), with derivative of the phase −2q/(ξ²+q²); for the ± extensions at K=κ, q_+=−1 and q_−=+1. Agreement tests the sign and the factor two against a different, wavefunction-level limit. No rate uniform in scalar clock or bound on ordinary |ν| moments follows.

**Verification.** Branch lifting, the exact lattice/clock identification, threshold counting and L¹ asymptotics above are analytic. The associated stock leaf checks the Cayley-phase derivative sign, rational finite-band density identity, and exact median algebra. No priority claim or unrelated model assumption.

Stock Lean 4.37.1, ThiemannScatteringThresholdCount e4075aef632305b02268fde1b0c4b7e28f50c764046eba380de0dfa51e7473b4.
