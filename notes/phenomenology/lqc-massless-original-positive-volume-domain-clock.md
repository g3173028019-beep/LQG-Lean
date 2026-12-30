[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual massless LQC positive-frequency scalar clock: positive volume moment domains at distinct clock times have trivial intersection

This concerns the precise original massless homogeneous model arXiv:1307.5222v2 Eqs. (39),(41)–(46), its **actual** original geometry operator Θ=aJ₀ on the chosen positive-volume semilattice, and the positive-frequency scalar-clock relational volume PVM constructed in lqc-massless-original-physical-clock-volume-scattering.md from rigorously equivalent ordinary undensitized/densitized zero riggings. The previous compact smooth momentum test class was shown to have all polynomial centered log-volume moments and genuine volume-probability scattering, but infinite positive powers of ordinary volume at every finite clock slice. Here remove that compact momentum restriction and prove a different sharp operator-domain statement for *arbitrary* states of this common physical Hilbert representation: a nonzero state can have a finite positive volume moment at at most one scalar-clock slice. This is a theorem about the particular original source and explicit normalized positive-frequency relational volume PVM we have constructed; it does not imply every alternative choice of microscopic LQG clock/volume observable has the same domain, nor that the exact unitary physical evolution or probabilistic bounce is ill-defined.

## 1. Actual physical representation and the positive volume moment condition

Recall a=12πG, V_n=V_*n, n≥1, and
```
(Θ f)_n=a[2n² f_n−t_n f_(n+1)−t_(n-1)f_(n-1)],
t_n=(n+1/2)√[n(n+1)], t₀=0.
```
The previous original-source spectral theory proved that this genuine geometry operator is nonnegative self-adjoint, simple purely AC on [0,∞); its actual cyclic first-volume spectral transform U_Θ uses the genuine real regular columns f_n(p) with f₁=1 and Θf=p²f. The true density w(p²)>0 for every p>0. In variable λ=p², original U_Θ maps ψ∈ℓ²(n≥1) into L²(R_+,w(λ)dλ). The equivalence of the **ordinary** undensitized and densitized raw zero riggings was shown for genuine compact-momentum finite-volume probes including p=0 and completed into the same actual positive-frequency geometry Hilbert representation. The exact scalar-clock evolution in this representation is
```
ψ(φ)=exp[i√Θ(φ−φ₀)] ψ(φ₀).
```
The physical volume observable at each scalar clock is the exact transported original diagonal multiplication V e_n=V_* n e_n. Thus for any ε>0 its positive spectral moment is finite at clock φ iff
```
Σ_(n≥1) n^ε |ψ_n(φ)|² <∞
```
(up to the finite constant V_*^ε), i.e. ψ(φ) belongs to the quadratic-form domain D(V^(ε/2)) of that positive geometric multiplication. This distinguishes finite moment from the stronger V^ε operator domain. No assumption about a finite or smooth scalar momentum support of ψ is made.

## 2. True actual regular source columns are even holomorphic with controlled growth in complex p

Each regular f_n(p) is a polynomial in p² by the exact genuine first-row boundary f₁=1 and the homogeneous recurrence. For the required uniform-in-n growth, put χ_n=√n f_n. Its literal true equation is
```
(n+1/2)χ_(n+1)+(n−1/2)χ_(n-1)−2nχ_n + (p²/(a n))χ_n=0,
χ₀=0, χ₁=1 .
```
Use ν=p/√a now as a complex parameter (no absolute value in this analytic continuation). Consider any compact subset of the strip |Im ν|<δ with fixed δ∈(0,1/4). Before choosing a narrower strip for a particular moment exponent, derive an actual tail basis uniformly there. Use
```
C_app(n,ν)=cos(ν log n),  S_app(n,ν)=sin(ν log n)/ν
```
with its removable value log n at ν=0. Both are even entire in ν and fixed finite n. Their magnitudes are bounded by C n^δ(1+log n) on that compact. Their two-row determinant is ±sin[ν log(n/(n−1))]/ν, asymptotic to ±1/n uniformly there; inverse matrix entries O(n^(1+δ)(1+log n)). Taylor of the **actual** row, using the same exact root identity s²+ν²=0 for s=±iν and the uniform difference quotient at ν=0, bounds the residual of each column by C n^(-3+δ)(1+log n). After division by n+1/2 and conjugation by the approximate two-row basis, the true corrected transfer has norm difference from identity bounded by
```
C n^(-3+2δ) (1+log n)^2 .
```
It is summable uniformly on the chosen compact complex parameter. The tail products and inverses thus converge uniformly there, producing actual analytic two-column tail bases (finite products analytic, uniformly converging in each compact; any finite initial determinant zeros of approximate basis can be excluded by starting sufficiently late depending the compact). The exact tail basis errors in corrected coordinates have the controlled tail product bounds, and their true values are bounded by C n^δ(1+log n). Values at a fixed finite large row are analytic; their determinant is nonzero because an invertible approximate transfer is corrected by invertible summable products. Propagating to any finite earlier row uses the genuine nonzero source links. Hence expressing the genuine regular boundary solution in that exact fundamental basis gives coefficients bounded on the compact. The genuine original polynomials themselves therefore obey
```
|f_n(p)| ≤ C_K n^(-1/2+δ) (1+log n)
```
for every n, uniformly on every such compact K in the complex p strip |Im p|<√a δ. This includes neighborhoods of p=0 without a singular 1/ν normalization. It is a source tail estimate from the exact difference row, not a bound guessed from its continuum limit or from real p only. Constants may depend on compact real part; the analytic strip itself is connected over the entire real axis.

## 3. Any actual finite positive volume moment imposes an even analytic representative

Suppose a physical normalized geometry vector ψ at one scalar-clock slice has some finite positive moment ε. Choose δ>0 strictly less than min(1/4,ε/2). For any compact K in the resulting connected p strip the exact finite-volume spectral series
```
G(p) = Σ_(n≥1) f_n(p) ψ_n
```
converges absolutely and uniformly on K. Indeed by Cauchy–Schwarz,
```
Σ |f_n(p) ψ_n|
 ≤ [Σ n^ε|ψ_n|²]^(1/2)
    [Σ n^(−ε)|f_n(p)|²]^(1/2),
```
and the second sum is dominated by C_K Σ n^(−1−ε+2δ)(1+log n)^2<∞, uniformly. The same argument gives the tail convergence. Each partial sum is an even holomorphic polynomial in p, so the uniformly locally convergent total is holomorphic and even in that connected strip.

On real p>0 this is a representative of the **actual** scalar-frequency spectral wavefunction U_Θψ evaluated at λ=p², not an independently assigned transform: finite-volume truncations converge to ψ in ℓ², so their exact spectral transforms converge in actual L²(w(λ)dλ); the uniform real-compact convergence just proved identifies their a.e. limit there with the displayed analytic series (the actual w>0 for every p>0 and is locally integrable). Thus every finite positive geometric volume moment state, however its momentum support, has this even analytic representative on a strip extending across the genuine zero scalar-frequency point. The statement does not assert every analytic transform has such a moment; this necessary implication suffices.

## 4. Exact positive-frequency clock phase prevents simultaneous finite positive moments

Suppose the same original nonzero physical state has a finite positive volume moment ε₁>0 at clock φ₁ and some finite positive volume moment ε₂>0 at a distinct clock φ₂ (the powers need not agree). Let G₁,G₂ be the corresponding even holomorphic representatives from the proved implication, on the common connected strip of any width strictly below √a·min(1/4,ε₁/2,ε₂/2). Their genuine positive-frequency scalar-clock dynamics implies
```
G₂(p)=exp[i p (φ₂−φ₁)] G₁(p),       p>0
```
almost everywhere in the actual geometry spectral measure. Since that measure has strictly positive density for every p>0, this equality holds on the whole positive real range by continuity of both analytic representatives (equivalently by uniqueness from an interval with accumulation points). It therefore holds throughout their common holomorphic strip by the identity theorem. On negative real p, evenness of each representative gives simultaneously
```
G₂(p)=e^(+i p Δφ) G₁(p) and G₂(p)=G₂(−p)=e^(−i p Δφ) G₁(−p)=e^(−i p Δφ) G₁(p).
```
Subtract:
```
2i sin(p Δφ) G₁(p)=0,    Δφ=φ₂−φ₁≠0 .
```
There are nonempty open real intervals where sin(p Δφ)≠0. Hence G₁ vanishes on such an interval and is identically zero on its connected strip. Its true positive spectral representative vanishes, so the actual geometry unitary implies ψ=0, contradiction.

Consequently for this genuine original physical scalar-clock representation,
```
D(V(φ₁)^(ε₁/2)) ∩ D(V(φ₂)^(ε₂/2)) = {0}
          for φ₁≠φ₂, any ε₁,ε₂>0 .
```
Each individual domain is dense (transport the actual densely defined positive diagonal volume-domain under the genuine unitary). This is not a contradiction: two dense linear operator/form domains can have trivial intersection. In particular any nonzero physical state has finite mean ordinary original volume at at most one scalar clock slice. There is no nonzero domain of common finite positive volume powers at two clocks, even with the moment exponents allowed to vary. It also precludes a common dense ordinary volume-operator domain on more than one time, but it does **not** obstruct the individual self-adjoint transported volume PVM or the unitary evolution.

The exact positive-frequency projection matters: the on-spectrum multiplier is e^{i|p|Δφ} when expressed on real p by its even regular spectral extension. A finite moment demands precisely an analytic even representative across p=0. Its nonanalytic time factor therefore prevents that analyticity from holding on both different clock slices. The original logarithmic massless spectral threshold and the genuine source volume-row growth are what make that reasoning applicable here, rather than a heuristic continuum analogy. The negative-frequency single sign gives the reversed phase and the same conclusion.

## 5. Relation to physical geometric measurements and what is not inferred

The ordinary physical volume is still the genuine positive self-adjoint observable at **each** scalar clock value, with its original discrete spectrum V_* n, well-defined PVM probabilities in every normalized physical state, and the exact ordinary undensitized/densitized physical equivalence already established. The probabilistic quantum bounce proved in the same original model remains valid for every normalized state: every fixed finite-volume window's probability goes to zero at both ends, and log N−√a|φ| has the true translated limiting probability laws. Its compact smooth scalar-momentum class has finite all polynomial log-volume moments at all clock times and the exact scattering phase-controlled mean/dispersion relation. None of these are contradicted by the sharp restriction on ordinary positive powers of volume.

The theorem makes a further concrete distinction if one tries to replace ordinary volume by a positive temporal average of its **unbounded moments**: for any nonnegative measurable scalar-clock weight g supported on a set of times of positive measure with g>0 there, the extended nonnegative form ∫ g(φ) ⟨V(φ)^ε⟩ dφ is infinite for every nonzero normalized state and ε>0, since the point moment can be finite on at most one time. This follows directly from the domain result and Tonelli (the spectral moments are measurable by approximating the positive multiplication by bounded truncations and continuity of the true clock unitary). This is not an obstruction to time averaging **bounded** original volume effects, such as finite-window PVM probabilities, or bounded/appropriate log-volume measurements: those have their usual meaningful positive effects. It says exactly which positive unbounded moment averaging is unavailable in this particular representation.

If a different relational volume observable, signed scalar frequency mixture, alternative physical Hilbert normalization, matter model or a modified choice of clock is proposed, its domains need their own proof. We do not infer from the present result that every LQC model or literature prescription for relational volume has the same domain, or that a semiclassical effective trajectory is inconsistent. We have used only the actual original massless homogeneous source, its completely specified ordinary positive-frequency scalar-clock PVM, and exact physical Hilbert norm equivalence previously established. The massive and full interacting inhomogeneous constraints remain different problems. Lean verifies the finite actual characteristic recurrence powers, equality and subtraction of clock phases and positive moment weighting identities; the uniform complex tail, holomorphic representative and domain-intersection theorem are analytic.
