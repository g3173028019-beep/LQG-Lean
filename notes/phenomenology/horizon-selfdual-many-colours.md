[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Every puncture carries its own continuous colour: original self-dual rotating contour

This is the **many-colour** original [Ben Achour–Noui–Perez,
arXiv:1607.02380v1, PDF pp.4–5 (2.2),(2.5)](https://arxiv.org/pdf/1607.02380v1#page=4),
not its one-colour simplification (2.7). The choices of physical
measure and statistics are explicit: independent Lebesgue ds_i for
all positive colours, z^n/n! with fixed z>0, the absolute value of
the *whole* continued residue, true area Q'=Σ_i √(1+s_i²), and an
actual fixed-width closed shell Q≤Q'≤Q+δ, δ>0. There is no sum of
absolute values of individual saddles. Let d=2J+1 with integer J,
2J/Q→a, 0<a<1, and allow all odd n, or only n≡3 mod 4. Then
```
 log M_multi(Q,J;δ) = πQ+3 u_a Q^(2/3)+o(Q^(2/3)),
 n/Q^(2/3) → u_a=[z√(1+a²)/2]^(1/3),
 empirical distribution of n s_i/Q → Exp(mean 1)
```
in conditional probability for the stated positive measure. In
particular colours are typically of order Q^(1/3) and punctures of
order Q^(2/3), unlike n~√Q in the one-common-colour ensemble. Fixed
finite labelled samples in the fully symmetric measure have the
product exponential limit. For the all-odd convention the same proof
includes a=1 approached with 2J≤Q (no claim about a distinct exact
extremal isolated-horizon sector). Fixed J=0 separately has the same
area law/count concentration with u₀=(z/2)^(1/3). This resolves a
specific many-colour expectation in a declared ensemble; it is not a
derivation of its positivity prescription, its Lebesgue measure or
its choice of Gibbs statistics from a physical Hilbert space.

## The coefficient before its two phases are subtracted

Let S=Σ s_i, m=n−2, U=S+i d. For arbitrary s_i—not just equal
punctures—the exact formula from the real coefficient of the residue is
```
 B_n=i^(n−3)I_n/2=2^(−n)e^(πS) Im [x^m] e^(U x) F(x),
 F(x)=(x/sin x)^(n−1) ∏_i (1−exp(−2πs_i−2s_i x)).             (1)
```
For the macroscopic range n=uQ^(2/3) with u in a compact subset of
(0,∞), Q−n≤S≤Q+δ, r=m/|U|=O(Q^(−1/3)). The absolute-coefficient
norm of one colour factor at r is exactly
```
 1−p_i+p_i(e^(2s_i r)−1),    p_i=e^(−2πs_i).
```
It is at most 1 when 2s_i r≤log 2; otherwise it is bounded by
1+exp(−C/r). Thus even if many punctures really have tiny s_i, the
product costs at most (1+exp(−C/r))^n, not a spurious new exponential
in n. The inverse sinc costs exp(O(nr²))=O(1). By the exact
falling-factorial coefficient inequality in horizon-extensive-selfdual-area.md,
(1) is therefore at most a constant times
`2^(−n)e^(π(Q+δ))[(Q+δ)²+d²]^(m/2)/m!` in modulus.
The volume of the permitted s-simplex is at most (Q+δ)^n/n!.
Multiplying by the independent Gibbs factor proves the compact-u
upper exponent, relative to e^(πQ) and per Q^(2/3),
```
 f_a(u)=u[3+log(z√(1+a²)/(2u³))].                              (2)
```
Globally, n≤Q+δ, and a crude Cauchy circle r=c n/(Q+δ+d+1),
0<c<1/2, suffices for the tails: sinc is bounded away from zero,
the individual colour factors in the unexpanded integrand obey
|sinh(s_i(π+x))|≤exp(s_i(π+r)), and exp(d r)≤exp(Cn).
This gives at most a polynomial times `[C Q²/n³]^n` after integrating,
Gibbs division and removing exp(πQ). For u→0 its rate vanishes, for
u sufficiently large it is negative. Thus only the compact-u calculation
can set the largest exponent. The extra (n!) in the volume, in addition
to the Gibbs (n!) and the exponential jet m!, is essential.

## A true shell lower bound accounting for both real area and interference

Under s_i=S p_i, with p_i≥0, Σp_i=1, Lebesgue measure is
`S^(n−1)dS/(n−1)!` times uniform probability on the simplex. Fix
0<α<1: select p_i≥α/n for every i, of exact probability (1−α)^(n−1).
Independently of S the conditional shape is
```
 n p_i= α+(1−α) E_i/Ē,     E_i independent unit exponential.
```
The LLN and boundedness give, in probability,
`n^(−1)Σ1/(n p_i)→K_α=E[1/(α+(1−α)E₁)]`.
For fixed such shape, Q'(S)=Σ√(1+S²p_i²) increases continuously
from n; its derivative is positive and ≤1. Thus the S-interval for the
fixed true shell has length **at least δ**, including in the region
we use. Uniformly over it S∼Q and, for typical conditional shapes,
```
 Q'−S=(n²/(2Q))[K_α+o_P(1)].
```
Expand each root at S p_i≥αS/n→∞; the sum of remainders is
O(n⁴/Q³)=O(Q^(−1/3)) at fixed α. Replacing S by Q in the leading
coefficient has the same lower order. In particular the loss in
`exp(πS)` relative to `exp(πQ)` is exp(−O(Q^(1/3)))=
exp(−o(Q^(2/3))). The corresponding log correction in the simplex
volume is only O(n³/Q²)=O(1). **The phase needs more accuracy than
the exponential rate**, since multiplying the small true-area shift
by n is not negligible here.

On this chosen shape set min s_i≥cαQ^(1/3), so in absolute-coefficient
norm at 2r the product of small exponential corrections in F differs
from 1 by o(1), uniformly. For its geometrical factor G=(x/sin x)^(n−1),
write the normalized coefficient as
`Σ_{j≤m} G_j(m)_j/U^j`. It differs from G(m/U) by o(1): the
absolute weights G_j r^j are tight uniformly since G(2r)≤C,
and at each fixed j, (m)_j/m^j→1. Consequently
```
 [x^m] e^(Ux)F(x)/(U^m/m!)
   =exp[u³/(6(1+ia)²)]+o(1).                                   (3)
```
This time n r² is generally **not** small. Dropping the finite
complex factor in (3) would wrongly omit a phase of order one.
The physical area contributes a second phase. Put θ=atan(d/Q).
For typical conditional shapes and uniformly across the true shell,
```
 m arg U = mθ + [a/(1+a²)] u³K_α/2 +o_P(1).
```
This follows by first-order Taylor expansion in Q−S; its quadratic
remainder times n is O(n⁵/Q⁴)=o(1). Adding the argument of the
nonzero factor in (3) yields a deterministic common shift depending
on u,a,α, not on a parity choice or individual shape. These are
absolute approximations of the pre-cancellation factor, not relative
approximations of its imaginary part at a node.

Take the nearest allowed n,n+4 to the unique maximum of (2),
u_aQ^(2/3). Their deterministic shifts agree up to o(1), whereas
their principal phases differ by 4θ→4atan a∈(0,π). Since
`|sin(4θ)|≤|sin T|+|sin(T+4θ)|`, at least one entire selected
puncture fibre has a sine bounded away from zero on a set of
conditional shapes whose probability tends to one. For all odd n,
one may instead use n,n+2, covering 0<a≤1. This is essential:
keeping one arbitrary saddle or exactly one arbitrary n cannot rule
out the previously proved exact zeros. The chosen term integrated
over that true shell then contributes at exponent at least
`f_a(u_a)+u_a log(1−α)`. First take Q large at fixed α and only
then α↓0. This attains the upper rate. Strict uniqueness of (2)'s
maximum gives puncture-count concentration by the tail bounds above.

For fixed J=0 the real dephased contour is instead *strictly positive*
with coefficient `[x^(n−3)] (x/sin x)^(n−2)∏sinh(s_i(π+x))`.
Use the same preceding tilt at m=n−3 and U=S real for the main
coefficient on the α-shapes (so no imaginary cancellation or missing
1/Q factor is needed); (3) has real positive limit exp(u³/6).
The compact-range upper bound and the shape argument are unchanged.

## Typical independent-colour shape, not a mean inserted by hand

For any bounded Lipschitz test g and ε>0, uniform-simplex shapes
satisfying `|n⁻¹Σ g(n p_i)−E g(E₁)|>ε` have probability ≤C e^(−c n).
Indeed Ē and n⁻¹Σg(E_i) are exponentially concentrated by Chernoff;
normalizing by Ē costs at most Lip(g)|1−Ē| in empirical mean.
The unrestricted, uniform-in-shape compact-u upper bound above also
applies after multiplying the simplex volume by this exceptional
fraction (use S≤Q+δ, and integrate the homogeneous radial envelope).
It has an exponential-in-n deficit against the just matched unrestricted
lower bound. Count concentration excludes noncompact u. Since S/Q→1
uniformly in the remaining range, replacing n p_i by n s_i/Q does
not change bounded-Lipschitz tests in empirical mean. This proves
the empirical Exp(1) law; exchangeability then gives independent
finite marginal limits by sampling with or without replacement at
O(1/n) cost. The result concerns puncture colours in this ensemble,
not independent bulk quantum excitations.

Two physical consequences require no assumption on the unresolved
signed rotating sum. (i) There is no finite-fraction single-puncture
condensate: the sample mean of the scaled colours is S/Q→1, equal to
the mean of the limiting exponential law. Weak convergence plus this
mean identity gives uniform integrability in probability by clipping
at any fixed L and letting L grow. Each largest share of S is thus
at most a clipped O(L/n) plus the vanishing tail share. (ii) At J=0
in the exactly positive n≡3 (4) selection, Laplace summation of the
true fixed-width shell law gives `log Z(π+ε)∼2z/ε²` as ε↓0, not the
one-colour `z/(2ε)`. Split the integral into unit disjoint windows
and maximize `3(z/2)^(1/3)Q^(2/3)−εQ`; upper/lower estimates with
arbitrarily small coefficient errors have the same optimized limit.
The true area has no atoms in these continuous-colour measures.

Verification boundary: `RotatingHorizonManyColourArea`, stock Lean
4.37.1, SHA 8b2ad9941c29ff18236a96e86b83e9954f7fd60cffcf66eb72b9a1ab2f5e3fc7,
starts only from s_i>0, e_i≥0 and e_i²=1+s_i² and proves for every
finite colour word the first true-area correction with the cubic
inverse-spin remainder, as well as the bounds on the real radial
Jacobian used by the shell proof. No shape moment is assumed. The
exact arbitrary-order exponential coefficient and four-step relative
phase gap also have 33a3e9e33e29; Haar-simplex statistics, original
complex contour and ensemble limits are analytic, not entire Lean results.
