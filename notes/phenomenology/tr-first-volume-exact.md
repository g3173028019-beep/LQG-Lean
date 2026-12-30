[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact ν=4 spectral readout of the selected Thiemann/mLQC-I extension

**Scope and input.** The [Assanioussi–Dapor–Liegener–Pawłowski, arXiv:1906.05315v1](https://arxiv.org/html/1906.05315v1) simplified reduced gravitational operator, positive spectral branch, and the archived dk mode normalization 4√(t/k) calibrated to (D19) are used. The observable below is the **first positive volume site |ν|=4**, not the outer-channel scattering phase and not the zero-volume state. It is the n=0, harmonic n+1=1 row with the archive's 4/π Fourier normalization. Set w=π/2, t=tanh(wk), d=√(1+γ²), ℓ=arsinh(1/γ)>0 for γ>0. Write c=cos β, s=sin β and D=√(c²+s²t²)>0 at k>0.

**Result, for every k>0 and every extension:**

  R_{β,4}(k) = −(8/d) √(k t) sech(wk)
       [c sin(ℓk)+s t cos(ℓk)] / D.                           (1)

Real signs are in the archive's mode-phase convention. The square |ψ₄|² below is the **literal squared Fourier readout**, not a confirmed normalized volume Born probability. In fact the simultaneous normalization fails a necessary test (see below). The paper introduces the simplification at |ν|>8, then discusses the ν=4,8 recurrence seeds; (1) is an exact statement about the Fourier row of the resulting analytic ordering, not an independently derived first-site eigenvector of the unsimplified operator.

## Derivation from the original Haar volume character
On the angular half-circle b∈[π/2,π], use the two monotone charts
b_in(x)=π/2+atan(γ sin x), 0≤x≤w, and b_out(z)=π/2+atan(γ cosh z), 0≤z<∞. The old row paired cos(2b) db with the interior cosh(kx)/cosh(kw) times p=c/D, and with p cos(kz)−q sin(kz), q=s t/D, on the exterior. Put P=sin(2b)/2, hence dP=cos(2b)db. On the exterior P=−g(z), on the interior P=−g(i(w−x)), where

  g(z)=γ cosh z/(1+γ² cosh²z)
      =[sech(z−ℓ)+sech(z+ℓ)]/(2d).

The end values P(π/2)=P(π)=0 and the common wall value cancel exactly; this is why the earlier crude nonzero low-energy bound lost powers of k. Integration by parts gives two real measured factors:

  C(k)=−k∫₀∞ g(z)sin(kz)dz + k/cosh(kw)∫₀ʷ g(iy)sinh(k(w−y))dy,
  S(k)= k∫₀∞ g(z)cos(kz)dz.

The row is (4/π)·4√(t/k) [p C(k)−q S(k)].

Integrate e^{ikz}g(z) around the positively oriented complex rectangle [0,R]×[0,iπ], R>ℓ. There is exactly one pole inside, at ℓ+iw, simple, residue −i e^{−wk+iℓk}/(2d). Neither boundary contains a pole (γ>0). The right edge tends to zero uniformly: |sech(R±ℓ+iy)| ≤ 1/sinh(R−ℓ), while |e^{ik(R+iy)}|≤1. On the top g(z+iπ)=−g(z). On the left g(i(π−y))=−g(iy). Dividing the residue identity by 2e^(−wk) yields the exact complex relation

  cosh(wk)∫₀∞ e^{ikz}g(z)dz − i∫₀ʷ g(iy)sinh(k(w−y))dy
    = [π/(2d)] e^{ikℓ}.

Its imaginary and real parts give C=−πk sin(kℓ)/(2d cosh(kw)) and S=πk cos(kℓ)/(2d cosh(kw)). This proves (1), including its signs, finite-k normalization and the factor of 2 in the positive-volume harmonic. The contour is an analytic proof; no new Mathlib contour receipt is claimed. It concerns the averaged reduced quantum model, not a new gravitational wave equation or refutation of the cited paper.

## What does this selected volume detector measure?
* Horizontal extensions s=0 have positive-frequency site nodes exactly k=nπ/ℓ, n≥1. Vertical extensions c=0 have nodes exactly k=(n+1/2)π/ℓ, n≥0. For general β the node condition is the real numerator of (1), including cases where tan or cot is undefined. Nodes are zeros of this one volume row, **not missing gravitational energy levels**.
* Near k=0 set A=8√w/d. Vertically R=−A sgn(s) k+O(k³). For c≠0 and ℓ+w tanβ≠0, R=−A sgn(c)(ℓ+w tanβ) k²+Oβ(k⁴). There is exactly one exceptional finite-slope extension tanβ*=−ℓ/w modulo π. The first power there is genuinely k⁴:
  
  R_{β*,4}(k)=−A sgn(c) ℓ(ℓ²+w²) k⁴/3+Oβ(k⁶).

  Indeed sin(ℓk)/k→ℓ, t/k→w and at the tuning the next numerator coefficient is c ℓ(ℓ²+w²)/3, not zero. Thus the same unshifted unit flat packet f_K=K^(−1/2) on (0,K), for any fixed scalar clock, gives squared readout W₄∼A² K³/4 vertically, A²(ℓ+w tanβ)² K⁵/9 generically, and A²ℓ²(ℓ²+w²)² K⁹/225 at β*. No unnormalizable delta state and no energy-zero eigenstate is used.
* An actual positive dark node enters as tanβ decreases through −ℓ/w. In 0<k<π/(2ℓ) the node equation is tan(ℓk)=−tanβ·tanh(wk). For −tanβ>0, tan(ℓk)/k increases strictly from ℓ to +∞, whereas (−tanβ)tanh(wk)/k decreases strictly from (−tanβ)w. There is one positive root in this interval precisely if −tanβ>ℓ/w, and none at equality. No statement about all-volume nodes or spectral levels.
* Along cotβ_K=αK, sinβ_K>0, the same preparation has W₄/K³→A² J(|α|/w)², J(a)=∫₀¹ z²/√(a²+z²) dz=[√(1+a²)−a² arsinh(1/a)]/2, J(0)=1/2. Thus the fixed-extension and simultaneous limits need not have the same threshold power. Independent check-tr-volume-threshold.py integrates in the original b angle and never uses the two-region Jacobian or the evaluated residue.
* The all-state box rigging lift of the preceding note has a useful selected-observable improvement. At v=2c₀ k, c₀=√(12πG), write K=√ε/(2c₀). For ν=4 in the vertical extension, the exact worst-case scalar-amplitude error squared is ∫₀ᴷ(1−(k/K)²)²|R(k)|²dk ∼ (8A²/105)K³. This is convergence in operator norm for the individual readout even though the full physical multiplier does not converge in norm. The supremum may use a K- and clock-dependent input. This is not a uniform estimate on an unbounded sum of volume labels.


## Absolute-normalization audit: a first-site no-go for the literal conventions

Across the two distinct horizontal/vertical extensions, (1) gives the **pointwise** identity
```
 |R_{0,4}|²+|R_{π/2,4}|² = (64/d²) k tanh(wk) sech²(wk).
```
The right side has integral 32/(d² w²)=128/[π²(1+γ²)] in the printed bare dk measure. One primitive of k tanh(wk) sech²(wk) is [tanh(wk)/w − k sech²(wk)]/(2w); its boundaries are 0 and 1/(2w²). At γ=1 the total is 64/π²>2. At least one of the two individual first-site linear functionals has norm >1 on the spectral unit sphere: choose the conjugate row divided by its L² norm, or a compactly supported truncation approximating it. An isometry into the usual volume ℓ² would bound **each** individual (even single-oriented) coordinate functional by 1; no surjectivity is needed. This is not addition of probabilities from two different extensions of a common state: it tests the *separate necessary contraction bounds*, one for either Hilbert space. More generally this literal pair already fails whenever γ²<64/π²−1. Replacing D19 by the body's leading 4/√k further increases the integrand (by 1/t), not a fix.

Inputs compared in [arXiv v1](https://arxiv.org/html/1906.05315v1): the forward discrete even Fourier transform, the inverse transform in Appendix D, the matched positive modes, the final Gamma expression for |ζ(k)| in Appendix D, and the claimed dk scalar product for the norm obtained from the gravitational lattice. This disproves their *literal simultaneous use with our stated Fourier normalization*. It is **not** a claim that the full unsimplified quantizer fails, or that a different parity/orientation, spectral density, gamma factor or regularization cannot restore consistency. A nonzero k-dependent recalibration leaves the positive-k nodes and the bifurcation condition invariant but may alter the absolute K³/K⁵/K⁹ powers for the squared readout. No replacement normalized probability or original-paper erratum is claimed.

## A pair of original lattice sites determines the extension **without** absolute calibration

Fix the spectral k>0, wall phase β and use the unreweighted matched x-wave on both charts. For |ν|=4n, n≥1, put Pₙ(b)=sin(2nb)/(2n). At fixed x (interior or exterior), ∂_{log γ}b=−sin(2b)/2. Consequently
```
  2∂_{log γ} Pₙ = (n−1)Pₙ₋₁ − (n+1)Pₙ₊₁
```
by the product-to-sum identity. The coefficient of P₀ is zero when n=1. In the original Haar readout, integrate dPₙ against the matched mode. The primitives vanish at both endpoints and cancel at the shared wall. After integration by parts the mode derivative is independent of γ at fixed β,k; ∂_{log γ}Pₙ is uniformly O(exp(−x)) at the GR-end for γ in compact subsets of (0,∞) and bounded on the interior. Differentiation under both integrals thus preserves the identity. Writing R₄ₙ for the literal row normalized by √n, this gives
```
  2∂_{log γ} R₄ₙ = √[n(n−1)]R₄₍ₙ₋₁₎ − √[n(n+1)]R₄₍ₙ₊₁₎.
```
It is a variation **across** model parameters at fixed dimensionless spectral k, not time evolution. This equation applies to the γ-independent normalization choice, or to the bare modes before any recalibration. For a spectrally compact preparation the same relation holds for its complex site amplitudes, with finite detector flux ∂_{log γ} ∑ₙ₌₁ᴺ|A₄ₙ|²=−√[N(N+1)] Re(conj(A₄ᴺ)A₄₍ᴺ₊₁₎). No infinite-boundary/no-flux assumption.

For the first pair let a=c/D, b=s t/D, x=sin(kℓ), y=cos(kℓ), U=a x+b y, V=a y−b x, m=−8√(kt)sech(wk)/d, λ=γ²/d², z=k/d>0. Then
```
              R₄=m U,           R₈/√2=m (λ U+z V).
```
This follows immediately from R₈=−√2∂_{log γ}R₄, γℓ'=−1/d and γd'/d=γ²/d². It can instead be checked independently in the original b integral with cos(4b) and √2 row factor. An arbitrary common nonvanishing spectral scaling multiplies both rows and leaves their **projective** predictions untouched. In particular, (i) R₄ and R₈ can never both vanish at a positive k. An exact R₄ dark node is *bright* at R₈. (ii) Set h=R₈/√2−λR₄. Then zR₄ x+h y=z m a and zR₄ y−h x=z m b. Thus the measured *coherent pair* determines the projective extension (c:s)=(a:b/t), even if one site is dark. Squared intensities alone lose phase information; no claim of single-shot inference from two intensities. (iii) Unit flat packets supported on (k₀,k₀+ε] have Aⱼ/√ε→e^{isk₀}Rⱼ(k₀) by continuity for each j at fixed clock. Hence projective fractions and relative phases have this same operational narrow-band limit for ordinary states. This is a statement about the dimensionless positive labels of the selected simplified operator, not a claim of a complete unapproximated quantum-gravity measurement.

**Subsequent independent calibration.** The incompatibility above concerns the literal D19 input and remains valid. [The Laguerre–Liouville reconstruction](tr-laguerre-liouville.md) subsequently fixed the normalization from the original ℓ² tape via a radial unitary and Stone's spectral measure, with an independent negative-eigenvalue tower test. In that SA realization |ζ_iso|=1/√(2k tanh(πk/2)); hence the genuine unit-dk low-pass probabilities at the first oriented site scale as K/K³/K⁷ (vertical/generic/tuned), instead of the literal D19 powers K³/K⁵/K⁹. Both the two-site rays and all their positive-frequency zeros are unchanged.
