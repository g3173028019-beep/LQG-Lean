[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Clock time actually spent inside a finite geometric volume, and the shallow gravitational mode it resolves

In the original densitized [Assanioussi et al. mLQC-I sector](https://arxiv.org/html/1906.05315v1#S4), take the scalar time u and normalized positive k-space profile f, h=|f|²; set p=1/γ, `L_M=log(4pM)`. The detector `N≤M` consists of the actual finite volume kets |ν|=4,…,4M, not a continuum asymptotic coordinate. Its sojourn is the clock integral of its physical probability,
```
 T_β(M)=∫_R ||1_(N≤M) Jβ (exp(iku) f(k))||² du.
```
This is scalar time, not cosmological proper time. For smooth h compactly supported in [0,∞), including packets with h(0)≠0, the absolute finite part is
```
 T_β(M)=2L_M −∫ h(k) Dβ(k) dk +(π/2) sβ h(0)+o(1),          (1)
 Dβ=2 Re ψ(1+ik)−π sin(2β)/[cosh(πk)+cos(2β)],
 sβ=+1 for β=π/2 mod π, and −1 otherwise.
```
At a vertical extension the second term of D from the boundary phase is exactly zero; take that definition at k=0. Unnormalized profiles have 2L_M ∫h as the leading term. The opposite sign to the measured centered log-volume displacement is physical: a larger asymptotic volume at the same clock means *less* time inside a fixed volume. Crucially, at threshold one cannot obtain (1) from a phase derivative alone. Horizontal and vertical extensions have identical positive-energy phase derivatives yet their actual large-volume sojourn differs by **π h(0)**. There is no normalizable zero gravitational eigenstate.

There is a quantitative resolution of the apparent discontinuity. Set β_v=π/2, w=π/2 and β_M=β_v+wκ_M with κ_M→0. If κ_M L_M→z, z any finite real, then holding the true spectral profile h fixed,
```
 T_(β_M)(M)−T_(β_v)(M) → −2π h(0) (1−exp(−2z))   if z>0,
                         → 0                       if z≤0.     (2)
```
For κ>0 a new *negative gravitational* order κ enters. Its normalized wave √(2κ)J_κ is not a physical positive scalar sector state. Nevertheless the fraction of that actual wave in the same finite tape window tends to `1−exp(−2z)` for z≥0. Thus the limiting change in **positive-sector clock residence** counts precisely the fraction of the newborn mode the finite *geometric* detector resolves. Relative extension traces or a formal Levinson jump without a volume window would miss this crossover.

## Recover the absolute answer first on a compact positive band

For compactly supported smooth f separated from zero, the established original-lattice [WDW scattering](tr-physical-volume-scattering.md) gives `X=L_N−|u|` weakly distributed as a smooth Fourier density at each end, with uniformly bounded second moments. At finite u in a compact interval the same bound follows from the two Schwartz leading Fourier waves in log n and their O(1/n) remainder. Write the two oriented half-sojourns with `v=|u|−L_M`. The integrand after subtraction of `1_(v<0)` is bounded by `min(1,C/v²)` by Chebyshev on the actual N detector. Extend it by zero below v=−L_M. At each fixed v the boundary CDF tends to `P(X_±≤−v)`; either limit has a density. Integrating by dominated convergence gives `−E(X_±)`, since the integrated difference of the CDF and the sharp step is minus the first moment. The two measured centered means sum to ∫hDβ by the scattering analysis. This derives the *absolute* volume renormalization in (1), including the Gamma term and 4p in the cutoff. Polarization gives all smooth compactly supported real test weights away from zero.

## Extending through zero without assuming finite asymptotic clock moments

At each finite M the scalar Fourier Plancherel identity gives exactly `T_β(M)=2π∫h Σ_(n≤M) |e_n^β(k)|² dk` with the calibrated original e_n. From the all-volume generating function used in the scattering proof, its large-n form actually holds uniformly on every 0≤k≤B and uniformly in β for its *absolute* (not k-derivative) remainder:
```
 2π |e_n^β(k)|²= (2/n)[1+Re(Aβ(k)² exp(−2ikL_n))]+r_(n,β)(k),
 |r_(n,β)(k)|≤C_B n^(−3/2).
```
Indeed the Darboux bound on the two unit walls and at z=1 applies to complex Bessel order ik over a compact set including zero; the coefficient ratio Γ(n−ik)/[Γ(n)n^(-ik)] is uniformly 1+O_B(1/n). The combining phase `T/|T|` has modulus one regardless of β and the normalized prefactor after removing Γ is smooth/bounded down to k=0. No division by a vanishing irregular phase is needed. For each fixed β the squared phase Aβ² and each r_n extend continuously and differentiably in k down to 0; the summable r_n only need continuity. `Aβ(0)²=sβ`, because the normalized order combination is real at the vertical extension and imaginary at every nonvertical one.

After summation, the free harmonic term minus `2L_M` and the absolutely summable errors are continuous test-weight densities. In the interference replace `Σ_(n≤M)n^(-1-2ik)` by `∫₁^M x^(-1-2ik)dx` plus E(k)+o(1), uniformly on 0≤k≤B, with E continuous. Compare each unit cell by its derivative O_B(n^−2); the terminal cell is negligible. With `Bβ(k)=Aβ(k)²(4p)^(-2ik)` the potentially exceptional scalar functional is therefore
```
 Re∫₀∞ h(k) Bβ(k) [1−exp(−2ik log M)]/(ik) dk.
```
Its nonoscillatory *real* density `Im Bβ(k)/k` is bounded and extends to zero. Subtract h(0)Bβ(0) times a smooth cutoff near zero from the oscillatory numerator; the remainder divided by k is integrable and vanishes by Riemann–Lebesgue. The remaining sine integral →π h(0)sβ/2 (its cosine term is purely imaginary). The sum of all other continuous density terms agrees on every open positive interval with −Dβ by the positive-band calculation. This proves (1); no trace norm of a discontinuous spectral multiplier, nor a separate finite one-sided log-volume mean at threshold, is presumed.

## Derive the resolution curve on the original tape

In the difference of the preceding original row sums the direct harmonic term cancels. All summable r_n differences and E(k) contributions vanish in the limit κ_M→0 by dominated convergence: finite n rows and phases converge for k>0. Near vertical the exact extension factor of A² relative to the vertical one has form `(s t+i c)/(s t−i c)` with `(c,s)=(cosβ,sinβ)`, `t=tanh(wk)`; the Gamma phase is common. For k≤B its difference from one is bounded by `C min(1,|κ|/k)`. At k=v/log M its difference tends to `−2z/(z−iv)` whenever v>0. Factors from the radial origin and Gamma approach one here. With v=k log M the difference in the last displayed scalar functional tends to
```
 h(0) Re∫₀∞ [−2z/(z−iv)] [1−exp(−2iv)]/(iv) dv.
```
For κ log M bounded the integrand is bounded by C min(1,v⁻²), uniformly. For z≠0 its real part is −2z times
```
 ∫₀∞ [(z/v)sin(2v)+1−cos(2v)]/(z²+v²) dv
 = (π/2)(1/z+1/|z|)(1−exp(−2|z|)).
```
Here the cosine integral is the elementary Poisson transform of `1/(v²+z²)`; obtain the sine-over-v integral by integrating the same transform from time 0 to 2. At z=0 use the bounded-convergence limit. This yields the one-sided (2), including the branch on which nothing is lost. For fixed β→β_v *after* M→∞, the extension phase density tends to a half-line delta of opposite sign on the two sides; the limiting 2π jump on the entering side agrees with sending z→+∞ in (2). Fixed finite M followed by β→β_v has no jump.

For the entering mode itself, the actual Laguerre generating coefficient gives, uniformly for 0≤κ≤κ₀<1/2,
```
 b_n(κ)=−(4p)^(-κ) n^(−κ−1/2)/Γ(1−κ)+O(1/n).
```
Subtract the leading analytic z=1 branch as for the WDW derivation; the two square-root unit-wall contributions are uniformly O(1/n) in the unscaled row, and the remainder at z=1 is no worse at positive κ than at κ=0. Thus the normalized tail past M is `2κ(4p)^(-2κ)Σ_(n>M) n^(-1-2κ)/Γ(1−κ)²+o(1)`. Monotone sum/integral comparison and the all-tape normalization give the claimed fraction. This is a comparison of two separately defined physical measurements/projections, not an assumption that discarded negative states are physical particles.

Stock source `ThiemannProperSojourn`, receipt 009cfa37282c, checks the literal two-ray interference, low-band complex phase and signed real-integral numerator/one-sided evaluation. The unbounded-time integration, genuine geometric-wave localization and spectral limits are analytic, not full formal replays.
