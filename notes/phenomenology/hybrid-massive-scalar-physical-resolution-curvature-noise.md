[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual massive hybrid scalar all-mode detector: physical spatial resolution, genuine curvature readout and the exact redshift noise correlation kernel

Use the original actual massive effective hybrid scalar mode, the real late resonant coefficient and the all-mode time-window detector theorem just established (hybrid-massive-scalar-all-mode-late-detector.md). That theorem showed finite nonzero residual noise for a point detector, although every fixed comoving mode converges to its true growing amplitude and every fixed smooth comoving spatial average converges strongly. Here determine its actual multispacial readout and finite physical-resolution behavior, and connect it directly to the source's nonsingular, weighted **comoving-curvature** observable, not just the phase-locked regular flat field Q. The massive homogeneous background is the true original expanding late solution, and the quantum perturbations are in its genuine fixed finite-time reference Fock representation. This is an operational linear effective-state result, not a nonlinear stress/backreaction or full microscopic signed zero-shell claim.

## 1. Equal-window physical detector family commutes exactly

Recall the actual regular Q=v/a=q/a^(3/2), massive phase ψ=mt+θ_inf, a=a_inf t^(2/3)(1+O(t^-1)), and original scalar real harmonics Y_(n,ε) normalized per comoving volume V₀. Fix the same genuine smooth compact cosmic time window χ(s) with ∫χ=2 and ∫χ exp(2ims)=0. The original physical flat-field detector is
```
D_T(x)=∫χ(s) cos(ψ(T)+ms) Q(T+s,x) ds.
```
For the true propagated fixed reference annihilators its mode coefficient is d_(T,k) from the preceding theorem, identical for both real harmonics of a given k. For any two real spatial test profiles with the same time window, the one-particle inner product is real:
```
⟨v_T(F),v_T(G)⟩
 = Σ_(n,ε) |d_(T,k)|² (∫F Y_(n,ε))(∫G Y_(n,ε)) ∈ R .
```
This also holds for fixed point evaluations, because the preceding true time-smoothing bound makes the sums finite. Thus the same-window actual Segal fields commute strongly in the Weyl sense (their canonical symplectic pairing is zero). There is a genuine joint classical probability measurement of any finite set of these exact quantum detector outputs. This is not an assumption that arbitrary unequal-time physical fields commute.

Write the true limiting resonant field D_∞(x)=Φ(v_∞(x)), with mode coefficients a_inf^(-3/2) C_+(k)Y_(n,ε)(x). Its high-mode amplitude O(k^-6) makes its one-particle vectors square summable at each fixed point and continuous in x. The same-window limiting D_∞ field family also commutes strongly, by the identical real harmonic covariance argument.

## 2. Actual finite-physical-momentum noise kernel

The genuine high-redshift annulus calculation gives along ψ(T) mod2π→ϑ
```
a(T)³ |d_(T,k)|² → S_ϑ(p),    p=k/a(T),
S_ϑ(p)=|F_ϑ(√(m²+|p|²))|²/[2√(m²+|p|²)],
F_ϑ(ω)=∫χ(s) cos(ϑ+ms) exp(−iωs) ds .
```
Uniformly on every compact physical annulus 0<δ≤|p|≤P. The exact high-p bound and remaining low/intermediate-mode controls in the preceding theorem justify the full covariance limit below. The spectral weight S_ϑ is real nonnegative, smooth radial on all of R³ (m>0), and rapidly decreasing together with all derivatives. Indeed F_ϑ is the Fourier transform of a nonzero compact smooth temporal function, hence Schwartz on the real axis; composition with ω(p)=√(m²+p²) and division by 2ω preserve these estimates. Its zero set away from p=0 has density measure zero, since F_ϑ is entire and not identically zero. Define
```
K_ϑ(r)= ∫_(R³) (d³p/(2π)³) exp(i p·r) S_ϑ(p).
```
This is a real even Schwartz positive-type kernel, with K_ϑ(0)=Noise(ϑ)>0 the precise previous point noise. Positivity follows from the Fourier representation with nonnegative S, not a guessed stochastic covariance. The kernel retains the genuine detector time-resolution and massive dispersion. Finite physical distance correlations below are fixed by this Fourier kernel.

Take two actual detector positions x_i(T)=x_c+r_i/a(T) in the original comoving torus, with common fixed comoving center x_c and fixed physical offsets r_i (use local lifts and periodicity; for large T the small comoving offsets are unambiguous). At high modes the exact real sine/cos sum gives
```
Σ_ε Y_(n,ε)(x_i(T))Y_(n,ε)(x_j(T))
 = (2/V₀) cos[k_n·(x_i(T)−x_j(T))] .
```
Thus, in the original physical momentum mesh p=k_n/a(T), this high covariance is precisely the Riemann sum with factor cos[p·(r_i−r_j)]. The actual uniform annulus estimates plus high/low tail bounds of the previous theorem apply with the inserted phase bounded by one. The modewise low contribution at each x_i tends to D_∞(x_c) because its fixed actual spatial harmonic tends to that at x_c. Therefore the multi-detector norm/inner product limit is the exact original slowly varying resonant part at the common center plus
```
lim high covariance = K_ϑ(r_i−r_j).
```
This shows the residual point noise has a genuine physical correlation kernel at finite physical separation; it is not spatially uncorrelated at that scale.

## 3. Distinct fixed comoving centers and physical cluster independence of only the residual noise

Now take centers x_c,x_d which are distinct points in the original comoving torus (distinct modulo its periods). For high lattice labels n their true phase factor is exp[i k_n·(x_c−x_d)] multiplied by the fixed-physical-offset phase exp[i p_n·(r_i−r_j)] if such offsets are also considered. At least one coordinate ℓ has exp[i 2π(x_c−x_d)_ℓ/l₀]≠1. The limiting high covariance annulus vanishes, which requires more than the ordinary nonoscillatory Riemann sum.

To prove this without an assumption on oscillatory averaging, replace the annulus by any smooth compact momentum cutoff supported away from zero. The exact uniform original amplitude approximation on that annulus reduces the covariance, up to o(1), to the sum a(T)^−3 Σ_n exp(i n·θ) G(n/a(T)), with θ=(2π/l₀)(x_c−x_d), and G a smooth compact supported function (including the fixed physical phase, 2π/l₀ scaling and the actual S_ϑ). For a phase subsequence the coefficient converges to this true smooth function uniformly on the annulus. The discrete summation-by-parts identity in coordinate ℓ is
```
(1−exp(−iθ_ℓ)) Σ_n exp(i n·θ) G(n/a)
 = Σ_n exp(i n·θ) [G(n/a)−G((n+e_ℓ)/a)].
```
The right sum is bounded by C a², because its summands are O(a^-1) by the mean value theorem and supported in O(a³) lattice points. Dividing by the genuine a³ gives O(a^-1)→0. Sharp-annulus bounds are recovered by approximating the edges with smooth transitions of arbitrarily small physical momentum measure; amplitude estimates there are uniform, so those edge contributions are arbitrarily small. The tails outside the annulus are controlled exactly as in the preceding all-mode theorem (intermediate modes C K^-9+o(1), very low physical p≤δ give Cδ³, high p>P rapidly suppressed). Thus the actual residual high covariance between distinct fixed comoving centers tends to zero. The true resonant low-mode field D_∞ can of course have nonzero correlations between these centers; only the redshift residual part vanishes in cross-cluster covariance.

For any finite family of clusters with distinct comoving centers and fixed physical offsets within each cluster, the exact preceding weak one-particle and covariance limits for linear combinations imply the joint Weyl weak operator limit
```
exp(i Σ_i λ_i D_T(x_i(T)))   —WOT→
 exp[−(1/2) Σ_{clusters c} Σ_{i,j∈c} λ_i λ_j K_ϑ(r_i−r_j)]
 × exp[i Σ_c (Σ_{i∈c} λ_i) D_∞(x_c)] .
```
Indeed apply the genuine Weyl matrix element formula to the sum of the one-particle vectors. Its weak limit is the displayed sum of genuine resonant vectors at the centers, and its norm defect is the computed quadratic noise form (cross-cluster zero). The same-window observables commute so these are the ordinary joint characteristic functions; unitary boundedness gives convergence also in every normal state. This describes the joint limiting measurement as that of the original commuting resonant field at the comoving centers plus an independent centered Gaussian noise field with kernel K_ϑ on each physical cluster, mutually independent between distinct clusters. These noises are the exact limiting high-mode contributions to the actual observables, not stochastic dynamics added to the original field.

## 4. Fixed physical spatial resolution versus ordinary fixed comoving smoothing

The preceding theorem already showed that a fixed smooth comoving profile gives a strong Weyl limit to its resonant field average with no residual noise, because its fixed Fourier coefficients decay at the comoving labels k~a(T). A physically fixed spatial resolution instead shrinks in comoving coordinates. Make that choice explicit: for a real Schwartz profile f on R³ and fixed original center x_c, define on the original comoving torus the actual smooth periodized profile
```
F_(T,x_c)(x)=a(T)³ Σ_{ℓ∈Z³} f(a(T)(x−x_c+l₀ℓ)).
```
This has total integral ∫_(R³)f, independent of T. It is a spatial detector of fixed physical shape at the central cosmic time T; the fractional change of a(T+s) across our bounded window tends to zero, so using the actual central-time physical resolution is unambiguous. Its exact Fourier coefficient at original lattice k_n is exp(−i k_n·x_c) f̂(k_n/a(T)) in the unnormalized Fourier integral convention (unit real harmonics insert the previous V₀ factors). Thus for each fixed low mode it selects the same resonant field at x_c multiplied by ∫f; for high physical p it retains the genuine shape multiplier f̂(p).

The true quantum detector D_T(F_(T,x_c)) has finite norm for each finite time (smooth temporal and spatial profiles). For a phase subsequence its low and high limits are obtained by the preceding annulus/remaining-mode proof with bounded f̂ and exact phase factors. Its weak Weyl limit is exactly
```
exp(iλ D_T(F_(T,x_c))) —WOT→
    exp[−λ² σ_ϑ(f)²/2]
    exp[iλ (∫f) D_∞(x_c)],
σ_ϑ(f)² = ∫(d³p/(2π)³) S_ϑ(p) |f̂(p)|² .
```
More generally for several real profiles at the same center the residual covariance is the real part of ∫ S_ϑ f̂_i conj(f̂_j) with this measure, and at distinct fixed comoving centers the residual cross covariance is zero by the same summation-by-parts proof. These are equivalent to smearing the actual physical kernel K_ϑ from §2. No spatial UV limit has been silently taken: f remains a fixed real physical profile, represented by explicit bona fide spatial averaging on the original compact comoving torus.

In particular if f is nonzero and has ∫ f=0, it is a true compensated physical-resolution measurement: every fixed comoving resonant field component disappears, yet σ_ϑ(f)²>0. The latter follows since S_ϑ>0 almost everywhere in physical momentum and a nonzero square-integrable f has nonzero Fourier norm. Then the actual late detector Weyl family converges weakly to the scalar exp(−λ²σ²/2), so its probability distribution converges to a centered Gaussian in **every** normal state of the original representation, despite the state-dependent resonant field for uncompensated profiles. This is an operational criterion: fixed comoving spatial smoothing removes the high redshift part, while physical-resolution compensated measurements isolate that finite fluctuation. It is a consequence of the genuine linear dynamics and chosen smearing, not a postulated external random force.

## 5. The actual regular cycle curvature has the same all-mode law, with its source coefficient

The earlier original physical scalar readout constructed nonsingular weighted comoving curvature away from division at matter turns:
R=H Q/u with u=φdot wherever u≠0, and R_cycle(T) by weighting numerator H u Q and denominator u². Use now the same true smooth time window χ and define the actual mode/point or spatially smeared curvature detector
```
R_T(x) =
 [∫ χ(s) H(T+s) u(T+s) Q(T+s,x) ds]
 / [∫ χ(s) u(T+s)² ds].
```
The denominator is strictly positive for every sufficiently late T (indeed on any nonempty window of a nontrivial massive trajectory), because the physical u cannot vanish identically on an open interval. This is a regular actual weighted comoving-curvature measurement even across the recurring matter turns, not a pointwise extension of the singular R coordinate at u=0.

From the true massive background polar ODE and the prior sharp tail estimates,
```
H(t)=2/(3t)+O(t^-2),    u(t)=D t^-1 cos ψ(t)+O(t^-2),
D=(3πG)^-1/2 .
```
These expansions on a fixed bounded s-window hold also in each fixed finite s derivative with remainders O(T^-2): θ−ψ=O(T^-1), θdot−m and all higher fixed derivatives O(T^-1) by the exact polar ODE and bounded trigonometric derivatives; ρ~t^-2, its derivatives and √ρ derivatives follow from the exact density-loss equation; Hdot and higher fixed derivatives O(t^-2) by the true scalar equation. Leibniz and the actual a>0 make the stated estimates uniform on that window. The exact normalization of χ gives
```
∫ χ(s) u(T+s)² ds = D² T^-2 + O(T^-3).
```
Consequently as a compact smooth time profile, for each fixed derivative order j,
```
χ(s) H(T+s)u(T+s) / ∫χ u²
   = (2/(3D)) χ(s) cos(ψ(T)+ms) + O_{C^j}(T^-1).
```
No phase-dependent leading divisor remains because the chosen smooth window exactly removes the 2m harmonic in ∫χ cos².

The actual detector estimates of the preceding all-mode theorem are linear in any such smooth time profile, with constants controlled by its finitely many C^j norms: fixed/transition modes use the L¹ bound, and arbitrarily high physical momentum modes use repeated integration by parts against the original q equation. Therefore the O(T^-1) error profile gives O(T^-1) difference in the entire original point-detector one-particle norm, uniformly over spatial point and for bounded-L¹ spatial profiles such as the fixed-periodized physical shapes above. The same holds for fixed smooth comoving smearing. It follows that R_T is asymptotically the true D_T field multiplied by
```
2/(3D)=sqrt(4πG/3)
```
in this full all-mode measurement topology. Thus every joint limit above transports to the actual weighted curvature detector: the resonant readout is exactly sqrt(4πG/3) times D_∞ (the previously established finite-mode curvature coefficient), and the genuine residual covariance kernel is (4πG/3) K_ϑ for physical-resolution measurements. Fixed smooth comoving curvature profiles have strong Weyl convergence with no residual noise. This proves the complete regular late physical curvature reading in the original effective massive scalar evolution, rather than identify the singular instantaneous comoving coordinate with an everywhere-defined observable.

## Scope

The actual original linear massive scalar field admits full joint late-time detector laws on the compact torus with explicit physical separation and spatial-resolution dependence. The original true regular cycle-weighted curvature readout inherits the same all-mode strong/weak limit distinction with its exact source normalization. The finite Gaussian residual is computed from physically finite momenta redshifting into the detector while comoving labels escape, not a microscopic perturbation stress or a nonlinear source of curvature. No new initial quantum homogeneous state, no full signed constraint zero rigging, and no complete nonlinear backreaction claim. Lean checks finite sums/phases and curvature coefficient normalization; the actual lattice cancellation, all-mode uniform limits and positive Gaussian/Weyl laws are analytic.
