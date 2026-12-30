[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# All scalar times in the original mLQC-I quantum-to-effective comparison

[Assanioussi, Dapor, Liegener and Pawłowski, arXiv:1906.05315v1, §IV.B and Fig. 6](https://arxiv.org/html/1906.05315v1#S4.SS2) compare trajectories of the compactified volume, matter density and Hubble rate. Their volume observable is exactly `θ_L=atan[V/(α L)]=atan(4N/L)` (HTML Eq. 68); it is bounded before the physical compression. Their Fig. 6 uses a selected Gaussian with fixed measurement scale. This note treats a family of actual physical packets and a detector whose scale grows with their mean scalar momentum, so the large-momentum comparison remains nontrivial even at the bounces. The result covers the entire noncompact scalar time axis, not only two compact intervals away from the conformal boundary, nor just fixed rescaled times at that boundary. There is an essential difference between the first two observables and Hubble.

## Statement

Set `u=√(12πG)(φ−φ_wall)`, `N=|v|/4`, fix E,γ,κ>0, and take the genuine normalized positive-frequency state of [the two-bounce construction](tr-two-bounce-wall-law.md) with spectral profile `K^(−1/4) F((k−KE)/√K)`, `k>0`, normalized after the positive half-line cutoff. Any fixed norm-one `F∈L²(R)` is allowed (in particular Gaussians), and any separated extension β modulo π. Define
```
 X(u)= E(1+γ²cosh²u)/(2γ |sinh u|),    X(0)=+∞,
 r(u)= γ²sinh²u/(1+γ²cosh²u)²,
 h(t)= cosh t (1+γ²−γ²sinh²t)/[√Δ (1+γ²cosh²t)²], t≥0.
```
In the true evolution ψ=ψ_{K,β}(u), writing Π for its positive-gravity spectral projector, the norm errors
```
 ||[ Π θ_(4κK) Π − atan(X(u)/κ) ] ψ|| ,
 ||[ Π(ρφ/ρc)Π − r(u) ] ψ||
```
go to zero **uniformly in u∈R and β modulo π**. The corresponding kinematic tests have the same mean-square limits, so this is not an inference about variances from a weak average. At the conformal boundary atan(+∞)=π/2. At either GR infinity it also tends to π/2, but the intermediate finite bounces remain distinguished.

Hubble does not resolve into a single uniformly sharp discontinuous trajectory. For *each* continuous test g on its fixed bounded spectral interval, let `Φ(s)=∫F(q)exp(iqs)dq` in the L² Fourier convention and `w(v)=∫_v^∞ |Φ(s)|²ds/(2π)`. Then the **physical** Hubble law satisfies, uniformly over the same u,β,
```
 ⟨ψ, g(Π H_r Π) ψ⟩ = w(√K u) g(h(|u|))
                     + [1−w(√K u)] g(−h(|u|)) + o(1).
```
The curve −sgn(u)h(|u|) is sharp on time sequences outside the boundary layer. Inside it the two signs need not coincide; the transition occurs at a width set by the prepared packet, not an arbitrary gluing convention. This uses the source's actual commutator `i[V,V⁻¹ΘβV⁻¹]/6`, not a derivative of mean unbounded volume. Neither the claim nor its proof requires a finite uncompactified mean at all u. No positive universal matter-density theorem follows for other states.

## Uniform control of the late GR wings and intermediate clock scales

Consider any sequence K→∞, β=β_K and t=|u| with `√K t→∞`; pass to a fixed sign of u. In the exterior chart `b(z)=π/2+atan(γ cosh z)` only the carrier σ=−sgn(u) has its packet near z=t. The other carrier's relative wave envelope is uniformly Schwartz-small there. For bounded Y=√K(z−t),
```
 b'(z)/b'(t)→1,              b'(t)=γ sinh t/(1+γ²cosh²t).
```
Indeed `|(log b')'(z)|≤3+1/z` for z>0. This crucial ratio is valid whether t vanishes with K, remains bounded or diverges without an upper bound. For each fixed cutoff 0≤χ≤1 smooth supported at |Y|≤M, the localized surviving bare wave A is an interior packet; its reflected mirror on the periodic angle circle has opposite signed momentum. On either arc separately, write D=−i∂b, ε for the signed carrier and `m=KE/b'(t)`. Changing variable to Y gives `||A||²_db=O(1/m)` and differentiation of the **actual** wave in tr-two-bounce-wall-law.md gives
```
 ||(D−εm)A||_db=o(√m).
```
The carrier's relative derivative error is `sup |b'(t)/b'(z)−1|=o(1)`, the envelope and cutoff derivative relative error is O_M(K^−1/2). Bounds for the two extension factors obtained from `cos β+iσ tanh(πk/2) sin β` divided by its modulus are uniform in β; their derivatives are uniformly exponentially small at k∼KE. The angular supports remain interior even on superexponentially late sequences: the distance to the far endpoint is comparable to b'(t) as t→∞, while the support width is O_M(b'(t)/√K).

A global bound on the unweighted angular L² norm of the *entire* true wave, relative to the arbitrarily fast growing m, is not available here. Instead replace |D| by a **local signed derivative in the true energy pairing**. For any actual folded wave B with norm one in the homogeneous half-derivative inner product, Cauchy–Schwarz on its nonzero periodic Fourier modes gives (fixed common normalization suppressed)
```
 |⟨B,(|D|−εD)A⟩_db|
   ≤ |||D|^(1/2) B||₂ [4 Σ_(εj<0) |j| |A_j|²]^(1/2)
   ≤ |||D|^(1/2) B||₂ ||(D−εm)A||₂/√m = o(1).
```
This is exact at the zero mode as well in the quotient by constants. Unlike |D|A, `εDA` is supported on the *same* angular arc. There the surviving orbital factor is the actual wave; the other has rescaled argument of size `2√K t+O(M)` and does not contribute. The localized unweighted L² norm of B is O(m^−1/2), so one may replace εDA by mA **on this support**. Reflection reproduces the correct Neumann norm, and the local normalization `(4/π) m db` against `K^−1/2/(8E) dY/√K` gives `dY/(2π)` after using b'(z)/b'(t)→1. Consequently the limits of the mixed physical pair ⟨B,A⟩ and the squared physical norm of A are respectively the integrals of χ and χ² against `|Φ(σY)|²dY/(2π)`. Here A denotes the even wave built from both arcs; the signed derivative is used *separately* on each arc, so its local cross term against the mirror is zero. Exhausting the line by χ proves the actual physical norm of B−A tends to zero in this successive-cutoff sense. This uses the exact normalized spectral resolution of the original volume tape; simply discarding a low-db-amplitude far sector would not suffice.

On the relative bad set `||j|−m|≥δm`, `δ² m |j|≤(1+δ)(|j|−m)²`; the two-arc estimate therefore gives vanishing *physical* energy there. Thus N/[KX(u)]→1 in probability even on these moving time sequences. Since `s↦atan(exp(s)/κ)` has derivative at most 1/2 on all of R, relative concentration gives the asserted absolute norm concentration for the compactified observable without any finite upper bound on X. Also `|√|j|−√m|²≤(|j|−m)²/m`, so the actual angular transform |D|^(1/2) of A may be replaced in unweighted norm by √m A. The density and signed Hubble stencils have uniformly bounded finite width, constant limiting coefficients and compact remainder. m→∞ on every such sequence; their compact remainders tend to zero on escaping Fourier modes. On the two correct oriented arcs, the limiting smooth shift symbols freeze to `r(u)` and `−sgn(u) h(t)` at b(t) or its mirror. This proves the scalar approximate-eigenvector limits both before and after physical compression. The bounded physical Hubble functional calculus then gives its displayed single-sign specialization.

## Close the complementary sequences, and the scope

If √K u remains bounded, pass to a subsequence converging to v. Evolving from v/√K to u changes the rescaled spectral profile up to a constant phase by `exp(iq(√K u−v))→1` in L². The existing [norm intertwiner and two-point law](tr-wall-hubble-profile.md) at fixed v therefore applies. Its estimates are uniform in β: on every compact wall subarc the actual carrier has a unit constant factor exp(iσβ), with uniformly exponentially small derivative corrections; opposite-sign mixed terms vanish by integration by parts independent of these constant phases. The wall volume law N/K^(3/2) has positive finite limit almost surely (L² Fourier intensity is an ordinary Lebesgue density), so N/K→∞ in probability and density→0 in norm. Since r(u)→0, h(t)→H_ds and w is continuous, this is precisely the second portion of each uniform limit. For uniformly bounded observables, approximating any norm-one F in L² by smooth compact F extends the proof: spectral isometry plus normalization makes the state errors uniformly small independent of clock/extension. Fourier intensities have the corresponding L¹ bound, in particular for all half-line weights w. The subsequence characterization proves the asserted sup norms and scalar uniformity.

The infinite-dimensional spectral identification, localization, physical compression and all-clock limits above are **analytic, not full kernel verification**. The target ThiemannUniformScalarClock formalizes the signed half-derivative energy comparison and relative-frequency escape for every finite Fourier table over an ordered field, plus the unweighted square-root defect. No full rebuild, Mathlib receipt, general anisotropic source or finite cosmic proper-time passage is asserted.
