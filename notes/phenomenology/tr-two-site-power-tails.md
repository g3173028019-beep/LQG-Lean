[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A finite volume variance at one scalar clock, and its exact loss

In the original positive 4n sector take γ=1, the vertical self-adjoint extension β=π/2, and exactly the two geometric sites e₁,e₂. Prepare g±=(e₁±√2e₂)/√3, project with the **full** Π⁺, and normalize to ψ±=Π⁺g±/√P±, where P+=7/8 and P−=5/24. Here pₙ is the probability of |ν|=4n, summed over the two orientations. At preparation time the exact high-label laws are
```
  lim n⁴ pₙ(ψ+) =12/(7π),      lim n² pₙ(ψ−) =16/(5π).
```
Thus ψ+ has finite mean and variance, in fact every power below 3, and no cubic or higher moment. The minus preparation has exactly the positive powers below 1 finite, not even its mean. By the independent [two-clock theorem](tr-volume-domain-escape.md), both lose **every** positive volume moment at every other clock, while remaining normalized and having ordinary bounded detector probabilities. No general moment law with these powers is asserted for an arbitrary state.

## Full projector in one complex variable
Write ℓ=asinh 1, x=e^(−2ℓ)=3−2√2, t=√(1+z²) positive at z=0, H=t+1+z, D=√2 t, w=D/(1+z). All generating functions start at n=1, exponent n−1, with weight √n. The negative bound modes have orders κ=2j, j≥1, and unit eigenfunction √(2κ)Jκ. Their overlap with g± is b_g(κ)=−(2/√6)e^(−κℓ)P±(κ), P+(κ)=2−√2 κ, P−(κ)=√2 κ. The radial Laguerre generating function for fixed κ is −2 E(z)^κ/[(1−z)D], with E=(1−z)/(1+z+D). These are the actual normalized radial bound overlaps; the combination G±(z)=Σ√n⟨eₙ,Π⁻g±⟩z^(n−1) sums 2κ b_g bₙ. At |z| small the exponential decay justifies exchanging the sums and the results extend in the disk. Since E²=(w−1)/(w+1),
```
 G±=8 A±(u)/[√6(1−z²) w],  u=x(w−1)/(w+1),
 A+=4u/(1−u)²−4√2u(1+u)/(1−u)³,
 A−=4√2u(1+u)/(1−u)³ .
```
These functions are the geometric sums of κP±(κ). The identities (1−x)²=4x, 1+x=√2(1−x) reduce A+/w=(1−w²)/(w+√2)³ and A−/w=(w²−1)(2w+√2)/[w(w+√2)³]. Hence the elementary **full** projector functions become
```
 G+(z)=−(2/√3)(1−z)/H³,
 G−(z)=−G+(z)·[2+(1+z)/t] .
```
At n≥3 the original g has no site, so ⟨eₙ,Π⁺g⟩=−⟨eₙ,Π⁻g⟩. In H^-3 rationalize (1+z+t)(1+z−t)=2z, then use (1+z−t)³=Q−At, Q=4+6z+6z²+4z³, A=4+6z+4z². The apparent low z poles cancel in the complete expression. Polynomials with support only n≤2 may be omitted only after selecting n≥3. This gives the exact positive projection rows for n≥3:
```
 4√(3n)⟨eₙ,Π⁺g+⟩ = −[z^(n+2)] (4+2z−2z²−4z³) (1+z²)^(1/2),
 4√(3n)⟨eₙ,Π⁺g−⟩ =  [z^(n+2)] (4−2z+2z²−2z³+2z⁴−4z⁵) (1+z²)^(−1/2).
```
For instance n=3 gives 3/16, −5/16 (before final physical normalization); n=4 gives −1/(16√3), −3/(16√3). The separate finite polynomial/Gram evaluator, which does not use these square-root series, agrees also at n=7 and 12 at more than 60 decimal digits.

## Exact all-label formulas, parity, and an actual detector prediction
Let m=⌊(n+2)/2⌋, Hₘ=(−1)^m binom(2m,m)/4^m. Put A=2m−3 and B=2m−1 temporarily. The extracted coefficient (including the minus sign for g+) divided by Hₘ is
```
          n even                          n odd
 +     12(m−1)/(AB)                       6/A
 −     4(m−1)(4m−3)/(AB)                 −2(4m−3)/A .
```
Divide by 4√(3nP±) to get normalized physical site amplitudes. Both parities contribute with the same asymptotic squared magnitude: |Hₘ|∼(πm)^(-1/2) and m∼n/2. Thus p⁺ₙ∼12/(7πn⁴), p⁻ₙ∼16/(5πn²). In particular the positive projected states have unavoidable tails with
```
 Prψ+{|ν|>4N} ∼ 4/(7πN³),    Prψ−{|ν|>4N} ∼16/(5πN).
```
For a detector reporting the moment only inside its finite range, the borderline cubic readout for ψ+ grows as [768/(7π)] log N and the borderline mean for ψ− grows as [64/(5π)] log N. This is a genuine large-cutoff measurement comparison, not assigning infinite output to a single bounded detector. It follows by summing the exact rows (Stirling even gives relative O(1/n)). Changing the preparation time translates, rather than removes, the exceptional clock.

Stock Lean 4.37.1 checks the all-input Möbius identities, square-root rationalization and both exact parity reductions, ThiemannTwoSitePowerTails, SHA256 c4b07666b169d6d4333c9834d1ac97e5be176fff33bfd16d4aff93a86461a41a, with the three standard axioms. These checks do not include a full kernel validation of Stone spectral completeness, analytic generating functions, Stirling or the extension of the two-clock theorem.
