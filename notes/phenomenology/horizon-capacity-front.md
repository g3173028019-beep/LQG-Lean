[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# All-colour rotating-horizon capacity: rare high spins and the polynomial staircase

Use dimensionless area Y=A/u, charge c=2J, label cost e_a=√(a(a+2)).
The capacity limit c/Y→1 is a statement about the adopted puncture
model, **not** the extremal Kerr bound a★=1. The earlier result
established only that exponential entropy per area vanishes at this
capacity. The actual cost deficit g_a=e_a−a is strictly increasing
from g₁=√3−1 to 1 and is always smaller than 1. Every true fusion
step can be assigned m=h'−h≤a, a−m a nonnegative even integer. This
resolves three inequivalent limits.

## Thermodynamic approach to the front

In these units write b(η)=uB(η)=η+q for positive η. Then as η→∞
```
 q∼e^(−η),   1−b'(η)∼q,   q a ⇒ Exp(mean 1).
```
The last law refers to the true tilted colour marginal for a puncture,
also obtained from the shell counting ratio in
horizon-physical-puncture-law.md. The probability of a nonmaximal
weight in the unconstrained bulk tilt is O(e^(−2η)).
For magnetic fraction 1−d, the area entropy coefficient obeys
```
 u s((1−d)/u)=d[log(1/d)+1+o(1)]    as d↓0.
```
To see this without termwise asymptotics in a divergent spin sum,
write the normalized colour weights as
exp(−qa−b g_a)(1−exp(−2η(a+1)))/(1−exp(−2η)).
One has 0<q≤b(0) and q→0 by dominated convergence on any subsequence
q bounded away from zero. The contribution of a≤η² is at most
Cη²e^(−ηg₁)=o(1). For a>η², b(1−g_a)=O(1/η) uniformly by
1−g_a=1/(a+1+e_a). Thus the remaining geometric tail is asymptotically
e^(−b)Σ_{a>η²}e^(−qa) and carries mass 1. This first forces
q=O(e^(−η)) and qη²→0, then q∼e^(−η). The same split gives the
exponential variable and q E[a]→1, with moment convergence (polynomial
moments of the discarded part after scaling vanish). The magnetic
defect has mean at most 2e^(−2η)/(1−e^(−2η))². Since E[g_a]→1,
1−b'=E[e_a−m]/E[e_a]∼q. Substitution in the exact Legendre rate
yields even the displayed constant inside the bracket.

## Noninterchanged joint limit in physically narrow shells

For arbitrary schedules k≥c→∞, let d=Y−c→∞ with d/Y→0. For **every**
fixed physical width ε>0 in Y units,
```
 log M_k([Y−ε,Y],c) ∼ d log(Y/d).
```
If log(Y/d)=o(d), the sharper additive relation is
log M_k=d[log(Y/d)+1]+o(d). No fixed-v saddle theorem is assumed
uniform near capacity. For the upper bound, every word has at most
d/g₁ punctures. Apply the previous exact one-length magnetic tilt
bound at η=log(Y/d), yielding
(1+⌊d/g₁⌋)exp(η d+qY); qY∼d as just proved.

For the lower bound fix a reserve R as in the irrational two-return
filling argument of horizon-exact-rotating-rate.md and set
n=⌊d−R⌋. Take all ordered positive compositions of **exactly c** into
n parts, each in its maximal fusion channel. They are genuine paths
for every k≥c; their areas are <c+n≤Y−R. Prepend a vacuum-return
prefix of colours 1 and 2 to fill the residual into [Y−ε,Y].
The residual can depend on the composition: injection still holds
because its last n colours recover the original complete composition.
Thus there are at least binom(c−1,n−1) such states. Stirling, with
n=d+O(1)=o(c), gives both assertions; rounding costs O(log(Y/d)),
which explains the additional condition for the additive second term.

## Fixed deficit: exact leading coefficient, not an entropy per unit area

Now keep d=Y−c≥0 **fixed** as integer c→∞, and take the cumulative
actual count M_k(≤c+d,c). If d<1 it eventually vanishes. Otherwise
let r=⌊d⌋≥1, z=d−r∈[0,1). Uniformly in all k≥c,
```
 M_k(≤c+d,c) ∼ [1+(r+1) floor(z²/(2(1−z)))] c^(r−1)/(r−1)!.
```
For r=1 the integer count is eventually exactly the displayed
constant. The order is polynomial and its exponent jumps at **integer
area deficits**. The leading coefficient changes additionally when
the unused fraction z is large enough for one more real puncture.
This is for a cumulative endpoint: a fixed narrow shell is the
difference of two such cumulative functions, and its highest
polynomial order may cancel. In particular no uniform smooth
shell approximation is assumed at bounded deficit.

Proof: the number of punctures is ≤d/g₁. Fix a colour cutoff T so
large that (r+1)g_(T+1)>d. There are at most r large labels >T.
With l≤r−1 large labels all smaller labels and magnetic defects have
bounded possibilities. The total colour is c+Σ(a−m)=c+O(1).
Assign their large sizes by compositions of this known integer:
for l≥1 this gives O(c^(l−1)), negligible at order c^(r−1).
l=0 is impossible eventually. This argument also proves the d<1
claim by taking T with g_(T+1)>d.

For l=r enlarge the fixed T if needed. The residual after the r
large defects is <1, so no nonmaximal magnetic step (cost ≥2) can
occur, and there can be at most one small puncture because 2g₁>1.
The finite set of allowed small colours is precisely g_a≤z:
choose T so that r(1−g_(T+1)) is smaller than the strict gap from
z to the next value g_a>z, and also so z+r(1−g_(T+1))<1.
Equality g_a=z is allowed because every finite large colour has
g_a<1. Conversely every listed composition with r large labels,
possibly one such small colour, is a valid maximal path, ends at c,
and satisfies the cumulative bound. The number of small choices is
floor(z²/[2(1−z)]), since squaring g_a≤z is equivalent to
2(1−z)a≤z². With no extra puncture, compositions into r labels >T
number binom(c−rT−1,r−1) for large c. With one specified small
colour there are r+1 positions and the same expression with c
replaced by c−a. Their common leading coefficient is 1/(r−1)!.
This proves the formula even if the CS ceiling equals c, since all
leading paths are monotone and cannot overshoot.

Scope: exact finite cost/charge/composition argument plus analytic
asymptotics for the same ordered real-area model, not Hawking flux
or a resolution of the quantization of rotating horizon boundary fields.

Stock Lean receipt `RotatingHorizonCapacityComposition` (ae10cc1dcd79):
boolean cuts and ordered positive compositions are mutually inverse; number
of punctures and exact total colour agree; the resulting encoding is
injective on **actual** SU(2)_k paths, admissible for every ceiling k≥c.
The same leaf proves the real-spectrum cutoff `g_a≤z ↔ 2(1−z)a≤z²`
including equality and the exact approach-to-one formula. Stirling,
renewal padding and the staircase limit remain analytic. For example
at fixed d=1.8, eventually exactly three configurations survive: the
single c puncture or the two maximal-channel words (1,c−1),(c−1,1).
At d=2.9 the cumulative count grows as 13c, not merely c.
