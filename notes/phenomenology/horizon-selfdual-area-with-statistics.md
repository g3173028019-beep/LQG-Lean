[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# What changes if puncture number really carries a Gibbs weight?

This question is **not** answered by just dropping a saddle prefactor.
Start with the exact one-colour residue of [Ben Achour–Noui–Perez,
arXiv:1607.02380v1, PDF (2.2),(2.5),(2.7)](https://arxiv.org/pdf/1607.02380v1#page=4)
and use the same continuous ds per distinct common colour and the
exact area Q=A/(4πℓp²)=n√(s²+1). Now explicitly insert fugacity
z>0 and a Gibbs weight z^n/n!. This changes the previously described
no-factorial model; it is not deduced from a quantum horizon Hilbert
space. A positive measurement/counting prescription must also be
specified because the exact continued amplitude can be signed. Two
well-defined tests are the absolute value, or (in the static sector)
retaining only n≡3 (mod 4) so the true residue is positive exactly.
Use that same congruence in the formulas below for all J, when the
weights may instead be signed; for the absolute-value entropy one
can equivalently use all odd n. This selection is deliberately stated,
not attributed to the 2016 paper.

## A positive genuine-area density and its thermodynamic prediction

At Q>3 set s_n=√((Q/n)²−1) when n<Q. For fibre n the density of
the measure ds in the true area coordinate is Q/(n² s_n). Set
```
 M_J(Q)= Σ_{3≤n<Q, n≡3(4)} z^n/n! ·I_n(J,s_n)·Q/(n²s_n),
 M^abs_J = the same expression with |I_n| instead.
```
At Q=n the corresponding one-sided limit is zero, not a missing
area delta (the residue vanishes at least as s^n for each fixed n).
For any sequence of integer J≥0 with J=O(√Q),
```
 log M^abs_J(Q)=πQ+√(2zQ)+o(√Q).                                 (1)
```
In particular this now **restores the usual leading area coefficient**
for the stated positive ensemble, with a determined square-root
correction and the true macroscopic puncture number
```
 n/√Q → √(z/2)  in probability.
```
These are statements on the unsmeared continuous area density, not
a guessed Laplace inversion. For J=0, M_0=M^abs_0 identically.
Changing to a fixed nonzero area-width shell gives the same two terms
by pointwise estimates uniform on bounded shifts of Q.

There is also a directly measurable finite-spin comparison within this
specified weight prescription. Write h(v)=sin(v)/v, h(0)=1. If
(2J+1)/√Q→a∈[0,∞), then
```
 M_J(Q)/[(2J+1)M_0(Q)] → h(a√(z/2)),
 M^abs_J(Q)/[(2J+1)M_0(Q)] → |h(a√(z/2))|.                      (2)
```
Thus the real n≡3 mod 4 rule really is positive at fixed microscopic
rotation at leading order, but need not stay positive at spins of
order √area; no positive-integer Hilbert degeneracy is inferred.
At the infinitely many sinc nodes the normalized response vanishes;
(1) still holds for the absolute prescription and does NOT claim a
relative asymptotic at a zero. This calculation is not the extensive
2J/Q→const rotating problem; the order of limits matters.

## Proof from the actual residue (no assumed uniform saddle)

Use the previously exact coefficient with τ,Ψ_s,V_s,R_s. At s→∞,
τ~1/s, V_s→1 and
```
 Ψ_s(τ w)/Ψ_s(τ) → e^(w−1)
```
locally uniformly for bounded complex w. This follows directly from
the ratio of the two hyperbolic sines, the cancelling common πs
factor, and (τ w)/sin(τ w)→1. Uniform positive bounds on the first
two Taylor weights at normalized radius and on a larger complex
circle now give a uniform aperiodic Gaussian coefficient estimate
for large s,n. Indeed the 0/1 probabilities imply characteristic
function modulus ≤exp(−c(1−cos t)); exponential moments bound the
centred Taylor remainder uniformly, establishing the local CLT by
Fourier integration. If d=2J+1 and dτ is bounded, the entire test
H_d(τ w)/d=sinc(τ w)sinc(dτ w) and its derivatives are uniformly
bounded, even at a zero of sinc. Consequently, additively and uniformly,
```
  i^(n−3) I_n /(2d R_s^(−n) τ³)
   = [sinc(τ)sinc(dτ)+o(1)] /√(2π n V_s).                     (3)
```
For J=0 the positive leading factor tends to 1; for other J this
is an additive estimate which does not divide by a potentially
vanishing spin response.

For n=u√Q with u in a compact subset of (0,∞), Stirling, s_n~√Q/u
and log(R_s^(−1))=πs+log(es/2)+o(1) give the exponential envelope
(including the Gibbs factor) relative to exp(πQ),
```
  (1/√Q) log[z^n/(n!) R_(s_n)^(−n) exp(−πQ)]
    = f(u)+o(1),       f(u)=u[2+log(z/(2u²))].
```
The true-area correction π(ns−Q)=O(1) here. All previously retained
factors d,τ³,1/√n,ds/dQ are polynomial and cause o(√Q) in the log.
f has a unique strict maximum √(2z) at u₀=√(z/2).
To lower bound the absolute measure, choose any fixed u near u₀,
round u√Q to n≡3 mod 4, and apply (3). If d/√Q→a and h(au₀)=0,
use h(au)≠0 and send u→u₀ after the estimate. For arbitrary
J=O(√Q) every subsequence has a further subsequence with d/√Q
convergent; this proves the full logarithmic lower bound.

Here are the needed tail controls rather than assuming a sharp
concentration. At s≥S large, fixing ε>0 and then S, the upper bound
for one coefficient is C d exp(dτ) R_s^(−n), since the sine character
in H_d has this supremum on |x|≤τ. Now τ≤C/s≤Cn/Q and d=O(√Q),
so exp(dτ)≤exp(O(n/√Q)). Also
`1/R_s≤(e/2) e^ε s exp(πs)`. Using s≤Q/n and n!≥(n/e)^n bounds
the size after e^(−πQ) by a polynomial in Q times
`[z e^(2+ε+O(1/√Q)) Q/(2n²)]^n` uniformly in all n of this range.
The Jacobian Q/(n²s)≤C/n. This gives the strict upper exponential
gap when u is outside any fixed neighbourhood of u₀ by choosing ε
sufficiently small. At 0<s≤S one has n comparable to Q,
R_s^(−1)≤C_S s from testing y=π/4, and dτ≤O(√Q).
Thus even the Jacobian 1/s is absorbed by s^n and the factorial
makes this region negligible. At most Q summands contribute.
Together the lower/upper estimates prove (1) and concentration.

Finally on a small compact u-neighbourhood of u₀, divide (3) by
the n-specific J=0 coefficient: the ratio after its d factor is
`sinc(dτ)+o(1)=sinc(au)+o(1)` uniformly. Outside any such
neighbourhood the preceding absolute estimates (relative to the
static density's main exponent) are exponentially small. Integrating
against the positive static n-distribution and then shrinking the
neighbourhood proves (2), also at its nodes.

**Canonical counterpart.** For any fixed integer J the absolute Gibbs
partition with ds has convergence abscissa π exactly. The uniform
coefficient bound C_d R_s^(−n), and R_s^(−1) e^(−b√(1+s²)) integrable
and bounded for b>π, permit the full n!/fugacity sum and the s integral.
For b≤π, the individual retained n=3 positive integral already diverges.
For J=0, or for any fixed J and the specified class n≡3 (4), (1),(2)
and one-dimensional Laplace maximization imply
`log Z(π+ε) ∼ z/(2ε)` as ε↓0, valid for either the absolute measure
or this eventual-positive sector. In particular a Gibbs factor and
a clearly specified positive area measurement really matter to the
canonical answer, rather than an oscillatory toy formula by itself.

**Verification boundary.** `RotatingHorizonAbsolutePhase`, stock Lean
4.37.1, SHA 808580ccf49555595a1bfe8166f3200ffa0045a190afe8a82e91228d0f060843,
proves the true dephased static coefficients positive for all n≥3
from trigonometric Taylor recurrences/positive puncture Taylor weights.
The area-density estimates, sinc ratio, Gibbs concentration and canonical
asymptotic above are independent analytic derivations, not kernel proofs.
