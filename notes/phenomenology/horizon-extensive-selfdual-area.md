[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Macroscopic rotation in a positive self-dual area measurement: entropy and puncture number

For the **exact** one-colour contour of [Ben Achour–Noui–Perez,
arXiv:1607.02380v1, printed PDF (2.7)](https://arxiv.org/pdf/1607.02380v1#page=5),
use the explicit positive ds/fugacity/Gibbs ensemble M^abs_J(Q) of
horizon-selfdual-area-with-statistics.md, Q=A/(4πℓp²), z>0 fixed.
One may select all odd n or just n≡3 mod 4. Let J be an integer that
may depend on Q and 2J/Q→a, with 0<a<1. Then for the **whole
macroscopic subextremal spin interval**,
```
 log M^abs_J(Q) = πQ+√(2z)(1+a²)^(1/4)√Q+o(√Q),
 n/√Q → √(z/2)(1+a²)^(1/4)   in the true conditional measure.
```
The leading area law is rotation independent in this prescription,
but both the first square-root entropy correction and the typical
number of punctures see rotation. These are sums over true area (or
its density per unit Q), not the largest exponential of an unsquared
saddle. In contrast the *individual* configurations can be exact
zeros on subsequences (horizon-selfdual-residue-zeros.md). Nor do we
assert this is the entropy of the signed oscillatory continuation,
all many-colour states, or a first-principles choice of statistics.

## A uniform two-parameter coefficient bound prior to phase cancellation

Write S=ns=√(Q²−n²), d=2J+1, U=S+id, m=n−2. The genuine residue
coefficient, exactly before any large-n limit, is
```
 B_n=i^(n−3)I_n/2 = 2^(−n)e^(πS) Im [x^m] exp(Ux) F(x),
 F(x)=(x/sin x)^(n−1) [1−exp(−2πs−2s x)]^n .
```
This follows from the finite coefficient in
horizon-selfdual-residue-zeros.md by writing sin(dx)=Im exp(i d x).
Here `Im` refers to Taylor coefficients on the real variable. Since
(x/sin x) has nonnegative coefficients, for r=m/|U|≤1/s the exact
finite falling-factorial identity gives
```
 | [x^m]exp(Ux)F(x)/(U^m/m!) − 1 |
  ≤ [r/sin r]^(n−1) [1+exp(−2πs+2sr)]^n − 1.                 (*)
```
Indeed the ratio is Σ_{j=0}^m (m)_j U^(−j) F_j; after subtracting
1 its modulus is bounded by the sum of absolute-value coefficients
of F−1, weighted by r^j. The triangle/Cauchy-product majorant of
F−1 is at most the positive product on the right minus one: first
majorize (x/sin x)^(n−1)−1, then add its positive coefficient norm
times the majorant of the other factor minus one. The constant 1 in
F is only approximate, which is included in this estimate. In the
relevant region m≈u√Q, u in a compact subset of (0,∞), n/s²=O(Q^−1/2)
and n exp(−2πs+2sr) is exponentially small. Thus (*) is O(Q^−1/2),
**relative to each single complex exponential**, not relative to its
small or vanishing imaginary part. It yields the actual oscillatory
coefficient
```
 B_n=2^(−n)e^(πS)|U|^m/m!
       {sin[(n−2)atan(d/Q)]+O(Q^(−1/2))} .                  (**)
```
Here n|atan(d/S)−atan(d/Q)|=O(n³/Q²). All bounds are uniform for
given compact u interval and all allowed d/Q in a compact interval.
In particular this analytic estimate does not assume the source's
printed saddle phase or require rotating that saddle past a pole.

## Why the true absolute sum attains this exponent despite exact zeros

At n=u√Q Stirling and S=Q−O(1) give for the positive envelope in
(**) including z^n/n! and the true Jacobian Q/(nS),
```
 [log(envelope)−πQ]/√Q = f_a(u)+o(1),
 f_a(u)=u[2+log(z√(1+a²)/(2u²))].
```
Its unique strict maximizer is u_a=√(z√(1+a²)/2); its value is 2u_a.
The two consecutive allowed numbers n,n+4 closest to u_a√Q have
phases separated by 4θ, θ=atan(d/Q). For any real t,
`|sin(4θ)|≤|sin t|+|sin(t+4θ)|` by the sine subtraction formula.
For a∈(0,1) the limit sin(4atan a)>0. At least one of these actual
terms therefore has sine modulus bounded below independently of Q;
the additive error in (**) tends to zero. This proves the lower
bound without evaluating log of a vanishing prefactor.

For an upper bound outside the compact u range one does not have to
assume (**) holds down to tiny colours. The simple Cauchy estimate
from horizon-selfdual-area-with-statistics.md is C d exp(dτ)R_s^(−n).
For s≥S₀≫1 one has τ≤1/s and dτ≤C n, since d=O(Q) and Q/(ns)
is uniformly bounded. Also R_s^(−1)≤C s exp(πs), s≤Q/n, so the
Gibbs-weighted density divided by exp(πQ) is at most a polynomial
in Q times [C'Q/n²]^n. For n/√Q→0 its logarithm is o(√Q); for
n/√Q sufficiently large it is exponentially below the maximum.
For s≤S₀, n is proportional to Q: the Cauchy bound and R_s^(−1)≤C s
absorb the 1/s Jacobian, and n! dominates all exp(O(Q)) factors,
even exp(dτ). Thus a fixed compact u interval suffices, where (**) gives
the exact envelope and strict off-maximizer exponential gap. There
are at most Q terms. These estimates prove both the entropy and
concentration. They are uniform under any bounded changes of Q with
the same limiting spin fraction, hence also give the same two orders
in a fixed-width physical area shell.

Checks: as a→0 the coefficient tends to √(2z), agreeing with the
independent neutral and diffusive-spin result. The above argument
uses sin(4atan a)>0 and does not assert its endpoint a=1 by continuity
of the coefficient alone. The full signed sum without absolute values
can exhibit cancellations across many values of n and has not been
equated to this positive result.

`RotatingHorizonExtensivePhase` stock Lean 4.37.1 receipt
33a3e9e33e29d70266a8668175d54c0ddd8e472151e78894106dd8e850caf063:
arbitrary-order falling-factorial transport of the actual exponential
coefficient including every term, exact phase-gap normalization
sin(4atan a)=4a(1−a²)/(1+a²)², and the two permitted puncture numbers'
noncancellation bound. Analytic coefficient majorant, contour, entire
statistical limit and final concentration are not marked kernel verified.
