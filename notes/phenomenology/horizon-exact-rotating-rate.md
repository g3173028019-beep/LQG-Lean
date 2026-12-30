[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact all-colour entropy at fixed macroscopic rotation, including the finite CS wall

This closes the upper/lower exponential gap recorded in
RotatingHorizonMacroscopicBracket for the **same** marked-charge
real-γ model. No analytic continuation of γ, proof of Kerr
thermodynamics in full quantum gravity, or identification of the
additional pole fields with all bulk microstates is involved.
See [Frodden–Perez–Pranzetti–Röken, 1212.5166, §II and §IV](https://arxiv.org/abs/1212.5166)
and [Ben Achour–Noui–Perez, 1607.02380, §II/III](https://arxiv.org/html/1607.02380v1#S3)
for the physical choices. The present count runs over **ordered,
individually labelled** punctures, all integrable colours 1≤a≤k, area
A_a=u√(a(a+2)), and their exact SU(2)_k fusion paths from 0 to the
marked integrable charge c=2J≤k. There is no area contribution from
c itself and no extraneous magnetic factor c+1.

## The rate

For ANY sequence A→∞, c∈N, k≥c with c/A→v in (0,1/u), and every fixed
δ>0, the actual integer number M_k([A−δ,A],c) satisfies
```
 lim A⁻¹ log M_k([A−δ,A],c) = s(v) = B(η_v)−η_v v.
 Σ_{a≥1} Σ_{m=−a,−a+2,...,a} exp(−B(η)A_a+η m) = 1,
 B'(η_v)=v, η_v>0.
```
The same limit holds for the cumulative area count. The formula covers
even **k=c**, when the final state touches the CS wall, not only regimes
where the level is distant/nonbinding. The logarithmic correction and
shell prefactor are not determined by this rate theorem. Degenerate
slopes v=0,1/u and above-capacity emptiness were handled separately
in the preceding archived results.

At η≥0 there is exactly one B>η/u solving the pressure: the tail of
the m=a terms diverges at B=η/u since A_a/u−a→1; the sum tends to
zero at large B and is strictly decreasing. Also B≤η/u+B(0), since
m≤a<A_a/u. Exponential tails locally justify repeated derivatives.
Writing p_am for the normalized tilted weights, one obtains
```
 B'=E_p[m]/E_p[A],     B''=E_p[(m−B'A)²]/E_p[A]>0.
```
Strictness holds already for the distinct magnetic labels of colour 1.
Parity gives B'(0)=0 and B even. Its convexity and
η/u<B(η)≤η/u+B(0) imply B'(η)→1/u. Thus every claimed η_v exists
uniquely, s'(v)=−η_v, s''=−1/B''(η_v)<0, and
s(v)=B(0)−v²/(2B''(0))+O(v⁴) near zero. In particular the loss is
strict but starts quadratically in small angular density.

## Upper bound by actual path injection, not a saddle assertion

If a fusion step h→h' uses puncture a, m=h'−h∈{−a,−a+2,...,a}.
The exact path is recovered by its ordered (a,m) word from height 0;
triangle and level restrictions may remove some words but introduce
no multiplicity (SU(2)_k fusion of two simple labels is multiplicity
free). The endpoint implies Σm=c. For each fixed length l, summing
the independent tilted probabilities over the injected words is at
most one. The raw count at area ≤A is therefore at most
(1+⌊A/A₁⌋) exp(B(η)A−ηc), giving the stated upper exponent at η_v.
This does not replace exact fusion by unrestricted magnetic counting
for the lower estimate.

## Constructing enough actual finite-level paths

Choose a finite rational type on letters (a,m), normalize its
frequencies by making a single block containing each letter with its
integer multiplicity. Let S>0, M>0, B>0 be, respectively, its total
physical area, total signed magnetic displacement and sum of colours;
let W be the exact number of distinct permutations. We will choose
such types with v₀=M/S arbitrarily close to v. The conserved block
displacement M is an integer, S−uM>0. Every permutation is a legal
path from any initial charge h satisfying B≤h≤k−B: at each step,
the remaining colour sum buffers the lower and upper walls. In
particular h≥a and h+a≤k at that step, so **each** m in the actual
weight interval is precisely an admissible fusion to h+m. Parity
is automatic. This handles the Weyl reflection/cancellation issue
without guessing that two large nearly equal magnetic counts subtract
with a nonzero leading constant.

Start with the single colour B from vacuum to height B. Insert t blocks,
independently choosing any of W permutations in each. Finish with
the *one* colour d=c−B−tM through the highest channel B+tM→c.
Impose tM≤c−2B. Then d≥B≥1, all blocks lie in the legal buffer,
every label is integrable, the final step is allowed even if c=k,
and the ordered paths are all distinct. Their common physical area
is A_B+tS+A_d ≤ u c+2u+t(S−uM). With a fixed reserve R choose
```
 t = floor min((c−2B)/M, (A−uc−2u−R)/(S−uM)).
```
Both arguments are positive and extensive eventually. This yields
```
 liminf log M / A ≥ (log W / S)
     min{v/v₀, (1−uv)/(1−uv₀)}.
```
For an arbitrary fixed narrow shell δ, take R large enough that every
residual area ≥R can be filled to within δ from below by a nonnegative
sum of two vacuum-return loops of areas L₁=2u√3, L₂=4u√2. They are
the genuine two-puncture (1,1) and (2,2) returns. The irrational ratio
L₂/L₁ gives a finite segment of residues j L₂ mod L₁ with all cyclic
gaps <δ; above a fixed R use this j and add a nonnegative integer
number of L₁'s to hit the shell. Prepend the same filling prefix to
every constructed word (their residual is identical), so no multiplicity
is lost. Eventual k≥2 is automatic. This works even at a chosen
sequence of exact area endpoints; no continuum approximation to
genuine area readouts is used.

Finally truncate p_am at a large finite colour cutoff and renormalize.
Its mean area, displacement and Shannon entropy converge to those of
p_am by the exponential tails. Approximate by a rational positive
type, then multiply all integer counts by a large common factor.
The multinomial formula and Stirling give log W / S arbitrarily close
to H(p)/E_p[A]=B(η_v)−η_v v while v₀→v. All chosen block parameters
are held fixed before A→∞; then take this approximation arbitrarily
close. This matches the upper bound on *all* allowed schedules and
does not exchange the level limit with the magnetic-walk subtraction.
The fixed reserve and endpoint handling are subextensive.

## Physical-size example

In dimensionless Y=A/u the pressure b(η)=uB(η) has b(0)≈0.8610064284.
If γ is calibrated to the nonrotating area law **in this same real-γ
puncture ensemble**, γ=b(0)/π≈0.2740668582. For the archived
Frodden-type subextremal schedule a★=8πℓp²J/A=1/4, Y=4n·2/γ,
c=2n, k=3n (the comparison nonrotating k₀=4n), the magnetic fraction
c/Y=γ/4≈0.0685167. Solving the displayed all-colour pressure gives
η≈0.05577934, u s(v)≈0.85909822: **the leading coefficient is about
99.7784% of the stationary coefficient**, not equal to it. The
microstate ratio nevertheless decreases exponentially with Y.
The standard-library horizon_polarized_pressure.py illustrates the
number; its positive omitted pressure tail at a>80 is bounded by
6.1×10⁻²⁷ (the quoted decimals are numerical, not a formal interval
certificate). This quantifies the previously strict but uncomputed
gap and does not invalidate the source's imaginary-γ construction,
isolated-horizon boundary conditions or the geometric Kerr area law.

**Verification boundary.** The actual finite-wall all-word
construction, exact endpoint charge and injection are targeted by the
stock Lean companion; pressure convergence, irrational-area filling
and the remaining entropy limit are analytic unless separately
verified by the earlier Mathlib dependencies, which are not rerun.

Stock Lean 4.37.1 receipt: RotatingHorizonPolarizedBlocks,
d62e796f277d7152868ef67f8dd72e6eea725183fdcdd356bae2c1a96d3ebf61.
