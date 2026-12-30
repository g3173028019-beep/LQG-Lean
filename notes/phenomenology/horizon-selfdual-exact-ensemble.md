[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Resumming the original continued residue: what an explicitly defined area ensemble actually does

Use the literal one-colour large-complex-level contour (2.7) of
[Ben Achour–Noui–Perez, arXiv:1607.02380v1, pp.5–7](https://arxiv.org/pdf/1607.02380v1#page=5),
not their deliberately simplified partition function (2.19). Fix
integer rotation J, d=2J+1. Same conventions and residue in
horizon-selfdual-residue-zeros.md. This note **defines the ensemble**:
odd puncture number, one common continuous colour with Lebesgue ds,
Boltzmann weight exp(−b n√(s²+1)), zero extra puncture chemical
potential, no n! and no replacement of the continued amplitude by its
absolute value unless explicitly stated. b=π is the nominal area-law
inverse temperature in these dimensionless true-area units. Different
statistics, measures, number weights, fixed angular density, summing
many independent colours, or analytic continuation of a divergent
series are genuinely different questions.

## Exact number-generating function, without a saddle

Let G(t)=Σ_n I_n(J,s)t^n. For small complex t at fixed positive s,
G has the following implicit single-variable expression. Let w(0)=0
be the analytic solution of sinh w=t sinh(s(π−iw)). Then
```
 G(t)= 2 sinh² w sinh(d w) / [cosh w+i s t cosh(s(π−iw))].
```
Take a small fixed circle centred at the original pole z=iπ, where
the fugacity-weighted ratios form a uniformly convergent geometric
series. Its sum after translation z=iπ+w has numerator
sinh²w sinh(dw) over the analytic denominator in the defining
equation. Rouché gives exactly one simple pole near zero for t small;
its derivative yields the displayed residue. The positive winding
normalizes the factor 2. On the real t-axis the genuine odd-n sum is
Re G(t), by the previously exact odd-real/even-imaginary rule, not
an independently imposed positive density. At t=0 both sides vanish.

## Exact exponential rate for infinitely many punctures at fixed microscopic colour

Write sinc x=sin(x)/x,
```
 Ψ_s(x)=sinh(s(π+x))/sinc x,     H_d(x)=sinc x ·sin(dx)/x.
```
The exact real coefficient A_n=i^(n−3)I_n/2 is
`[x^(n−3)] Ψ_s(x)^n H_d(x)` for n≥3. Ψ_s has strictly positive
Taylor coefficients to every order on 0≤x<π (Euler's sine product,
and positive coefficients of the numerator). There is a unique
τ=τ(s)∈(0,π/2) such that
```
 cot τ=s coth(s(π+τ)),
 R_s=sin τ/sinh(s(π+τ)),    V_s=τ²[csc²τ−s² csch²(s(π+τ))]>0 .
```
The left minus right side has strictly negative derivative: compare
sinh(s(π+y))>s(π+y)>s sin y. The endpoint signs ensure the root.
Equivalently R_s maximizes sin y/sinh(s(π+y)) over 0<y<π.
At fixed d and every s for which sin(dτ)≠0,
```
 A_n ∼ R_s^(−n) τ sin τ sin(dτ) /√(2π n V_s).
```
Proof: on the circle x=τe^(it), Ψ(τe^(it))/Ψ(τ) is the characteristic
function of the integer distribution with masses Ψ_j τ^j/Ψ(τ).
It has mean 1 (the saddle equation), variance V_s, exponential tail
and span one; indeed the masses at 0 and 1 are positive. Near t=0
its centred log is −V_s t²/2+O(t³), and the rest of the circle is
strictly damped. In the coefficient integral H_d(τe^(it))e^(3it)
tends to H_d(τ) locally. Gaussian scaling and restoring the factor
τ³ give the assertion with additive o(R_s^(−n)/√n), uniformly as
s varies in a compact subinterval of (0,∞). Thus opposite phases
were neither discarded nor taken as two independent counts. No fixed-n,
large-s result or nonuniform simultaneous saddle is used. Even on
resonance sin(dτ)=0 we have the uniform all-parameter upper bound
`|A_n|≤C_d R_s^(−n)` by positivity of Ψ and boundedness of H_d on
|x|≤π/2. A stronger asymptotic at that exceptional colour is not needed.

## Abscissa of the actual ds/odd-n ensemble in the static and first rotating sectors

Let b_s=log(1/R_s)/√(s²+1) and b_* = max_{s>0} b_s. This finite
maximum satisfies b_*>π. For the declared signed sum with J=0 or
J=1, and for the absolute-sum convention in those sectors, the exact
real abscissa is b_*: convergence is absolute for b>b_* and the
ordinary defining series does **not** converge for b<b_*. We do not
classify convergence at the endpoint or at other fixed J here.

The properties of b_s need no numerical global optimization. At s→0,
1/R_s=O(s) by testing y=π/4. At s→∞, the positive critical
τ~1/s, hence log(1/R_s)=πs+log(s/2)+1+o(1). The pressure therefore
tends to π from above; compactness gives its attained maximum. A
strict, convenient signed lower inequality at s=4 is
```
 1/R_4 ≥ (4e/2)(1−exp(−8π)) exp(4π),
```
since sin y≤y and exp(4y)/y≥4e. In particular b_4>π: for example
log(2e(1−e^(−8π)))>1 and π(√17−4)<1/2. Numerically b_4≈3.46092;
a numerical maximum occurs near s≈4.281, b≈3.46185 (not a certified
uniqueness or a numerical proof of the variational formula).

For b>b_* the uniform Cauchy bound dominates every signed term by
C_d exp(−n(b−b_*)√(1+s²)), integrable and summable. For J=0 every
real coefficient A_n>0 for n≥3: the exact pre-exponential is simply
`(x/sin x)^(n−2) sinh(s(π+x))^n`. In a compact neighbourhood with
b_s>b, the uniform saddle lower bound grows exponentially with n; thus
the odd-n signed terms, of alternating exact phases, do not approach
zero after integration. This is stronger than noting that absolute
values diverge. For b≤π, already an odd coefficient at fixed n=3
has a divergent large-s integral, for any J.

For J=1, d=3 and π<b<b_*, choose a compact neighbourhood with b_s>b.
It must be above s=1: for s≤1 testing y=π/4 gives
`b_s≤[(5π/4)s−(log2)/2]/√(s²+1)≤5π/(4√2)<π`.
For every s≥1, τ<π/4 by the saddle equation, so sin(3τ)>0. Choose
S>1 beyond which b_s<b separated by a fixed gap (using b_s→π).
On [1,S] the uniform Gaussian estimate therefore has positive sign
at **all** s for n large, so none of the exponentially growing
neighbourhood contribution can cancel there. Integrals from s≤1
and s≥S are bounded by exponentially decreasing elementary integrals
from the uniform Cauchy bound. The odd-n signed integrated terms
again fail to tend to zero. A physically motivated restriction of
the J=1 count to exact subextremality makes no difference: n≥3
already implies 2J<n√(s²+1).

Interpretation: at large s with n fixed the omitted prefactors are
subleading in the area; when n itself is summed their entropy per
puncture need not be. In the expressly chosen ensemble the schematic
Unruh pole is **not** the convergence abscissa of the literal series.
This is not a universal inverse temperature of LQG, and not a result
for a model that supplies a Gibbs factor, a chemical potential or a
different microscopic measure. The original 2016 paper calls its own
canonical illustration oversimplified; (2.19) is not an exact identity
for any ensemble evaluated above. No claim about the thermodynamics
of the true black hole follows from assigning signed complex continuations
as counts without a physical measurement prescription.

Stock Lean 4.37.1 `RotatingHorizonAbsolutePhase` 808580ccf495 checks
the key noncancellation assertion at every static puncture number.
It proves coefficient positivity of t/sin t from the formal tan',
sec' and exact doubled-angle recurrences, and transfers this through
the true two finite powers and residue coefficient. The Gaussian
coefficient limit, summability abscissa, and original contour are
analytic. Its positive interpretation with Gibbs factors, together
with what that change restores and what it does not, is in
[horizon-selfdual-area-with-statistics.md](horizon-selfdual-area-with-statistics.md).
