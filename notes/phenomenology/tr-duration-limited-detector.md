[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Finite-resolution scalar clock: bounded volume clicks have a regular large-window limit

Under the same positive physical isometry Jβ let uₙ=Jβ*eₙ and Rₙ(k) its dk amplitude. For a finite set of real volume sites D define W_D(k)=Σ_{n∈D}|Rₙ(k)|². Every fixed row is continuous/bounded at the threshold and decays exponentially times a fixed polynomial at large k, from the exact first-row/Bessel site formulas. Thus W_D∈L¹∩L∞. The event “read a volume in D” averaged over a uniform scalar clock window of dimensionless duration T has true effect
```
 B_{T,D}=T⁻¹∫_{−T/2}^{T/2} Uτ* (Σ |uₙ⟩⟨uₙ|) Uτ dτ .
```
This is the POVM applied on independently prepared copies at uncertain clock time, not the repeated collapse of a single universe. It stays bounded even when all positive volume moment readouts have the divergence proved [separately](tr-physical-volume-forms.md).

**Sharp all-state occupancy envelope.** For f∈L²(dk) the integrated quadratic form is Σₙ∫window |∫conj(Rₙ(k)) f(k)e^(iτk)dk|²dτ. Plancherel on the whole real clock line, after extending spectra by zero to k<0, gives
```
 0 ≤ T B_{T,D} ≤ 2π M_{W_D},    T B_{T,D} → 2π M_{W_D} strongly,
 lim_{T→∞} T sup_{‖f‖=1} Pr_{T,f}{|ν|∈D} = 2π‖W_D‖∞ .
```
Indeed the monotone centered window exhausts ℝ; the form difference decreases to zero on each f and the operator norm stays bounded, implying strong convergence. Its norms increase to the limiting positive multiplication norm (test fixed f near the essential supremum). Nevertheless for D≠∅ and **every finite T**,
```
 ‖2π M_{W_D}−T B_{T,D}‖ = 2π‖W_D‖∞ .
```
The finite-T effect is trace-class: its integrated finite-rank projectors vary continuously in trace norm and Tr B_{T,D}=Σ‖uₙ‖² for every T. No compact operator can reduce the multiplication operator's essential norm on the non-atomic continuum; concretely choose arbitrarily many orthogonal normalized indicators inside {W_D>‖W_D‖∞−ε}, on which any compact term goes to zero in norm along a sequence. Positivity gives the matching upper bound. The distinction is between a sharp worst-case maximum and failure of uniform approximation of every state's own integrated residence.

**How many clock modes carry the finite signal?** Applying Fubini to the two rank-projector integrals gives
```
 T Tr(B_{T,D}²)= Σ_{n,m∈D} ∫_{−T}^T (1−|s|/T) |⟨uₙ,U_s u_m⟩|² ds
      → 2π ∫₀∞ W_D(k)² dk .
```
The positive products of site rows are square integrable. This follows from genuine overlap amplitudes and Plancherel, not a classical correlation between two successive readouts. Thus the squared-trace participation ratio (Tr B)²/Tr B² grows linearly in T with coefficient (∫W_D)²/(2π∫W_D²); while the operator norm tends to zero, the total trace is spread over increasingly many effective temporal modes. This does not assert a finite exact rank or that those modes are energy eigenstates.

**The first physical site, with exact normalization.** Vertically, W_{\{4\}}(k)=8k cos²(kℓ)/[d² sinh(πk)] with d²=1+γ² and ℓ=asinh(1/γ). Its essential supremum is the threshold value 8/(πd²): k/sinhπk strictly decreases for k>0 and cos²≤1. Thus T times the optimized average chance of finding |ν|=4 has the exact limit **16/(1+γ²)**, in dimensionless scalar-clock units. A point k=0 is not a normalizable state; the variational supremum is approached by genuine positive k bands. At γ=1 this coefficient is 8, whereas its instantaneous maximum is 3/4.

At γ=1 the horizontal and vertical drifts have W_h=4k sin²(kℓ)/sinhπk and W_v=4k cos²(kℓ)/sinhπk, with physical norm integrals 1/4 and 3/4. For the participation coefficient one needs I(t)=∫₀∞k² cos(tk)/sinh²πk dk. Integrate instead J(t)=∫(1−cos(tk))/sinh²πk dk. The positive expansion 4Σ_{j≥1}j e^(−2πjk) gives J=(2/π)Σ t²/[(2πj)²+t²]=[(t/2)coth(t/2)−1]/π by the classical partial fraction expansion of coth (or the sinh product). Two differentiations under the absolutely convergent integral give I(0)=1/(6π) and
```
 I(t)=csch²(t/2)[(t/2)coth(t/2)−1]/(2π)   for real t≠0 .
```
Expand sin⁴/cos⁴, use sinh ℓ=1 and cosh ℓ=√2. The true square-density integrals and associated detector mode-growth rates are
```
 ∫W_v² = [67ℓ/√2−25]/(8π),   (Tr B)²/(T Tr B²) → 9/[4(67ℓ/√2−25)] ≈ 0.134280,
 ∫W_h² = [39−61ℓ/√2]/(8π),   (Tr B)²/(T Tr B²) → 1/[4(39−61ℓ/√2)] ≈ 0.254256 .
```
Numerical quadrature of the direct positive spectra gives 0.666703681 and 0.0391226863 for the two square-density integrals, respectively, without differentiating the closed transform. The limiting participation is dimensionless; T=√(12πG) times the scalar-clock interval. These are precise bounded detector effects of this model's self-adjoint extension, not finite mean-volume predictions for time-averaged states.

Core stock Lean 4.37.1 checked the real angular harmonics, both exact π-scaled squared spectral density integrals' arithmetic from the three transform moments, and the participation normalization, ThiemannDurationDetector 2a324b87cc00ddfff87130d8282e371cdf5f07415fd72e032baf786e0415bac5. Full functional analysis and transform integral are analytic, not fresh kernel receipts.
