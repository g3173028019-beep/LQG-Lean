[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact zeros of the analytically continued rotating-horizon residue

This is a different primary model than the real-γ integrable SU(2)_k
counts. [Ben Achour, Noui & Perez, arXiv:1607.02380v1 (8 July 2016),
printed PDF pp.4–6, (2.5)–(2.7), (2.16)–(2.18)](https://arxiv.org/pdf/1607.02380v1#page=4)
define their large-complex-level continuation for γ=±i by a contour
around z=iπ; the origin, if enclosed, is removable. The exact area of
one colour is 4πℓp²√(s²+1) in (2.2); their large-s formula (2.6) uses
4πℓp²s. These give the same dimensionless spin limit when s→∞. Their
continued quantity is not an integer Hilbert-space dimension. Their
paper explicitly notes oscillations in its saddle estimate and suggests
canonical averaging. Below the **exact contour**, not that asymptotic
sine, is shown to vanish on legitimate subextremal semiclassical
sequences. Nothing follows about the true Kerr entropy, the positive
real-γ CS count, a fully integrated partition function, or coarse
area bins without further assumptions.

## Exact finite real coefficient, including every phase

Use integer J≥0 so d=2J+1 is odd, and n≥3 real positive colours s_j.
Shift z=iπ+w, then put w=i t in the pole-free numerator. Since both
sinh z and sinh(dz) change sign, and the minus signs in each numerator
and denominator cancel, the residue theorem gives EXACTLY
```
 I = 2 i^(3−n) [t^(n−3)]
       (t/sin t)^(n−1) [sin(dt)/t] ∏_j sinh(s_j(π+t)).          (1)
```
Orient the contour positively; reversing orientation changes the
common sign only. n≤2 gives zero directly (no pole). Each factor in
the coefficient is real analytic at zero. Thus every odd n gives a
real residue and every even n a purely imaginary residue, for **all**
colours and integral rotations, not just at a saddle. The odd-n rule
is a reality rule, not a positivity rule. For instance n=3 has
I=2d∏sinh(πs_j)>0, while at n=5,J=0 every positive-colour result is
strictly negative. Never identify the signed contour with a degeneracy.

## An actual zero at a specified finite integer angular momentum

For n=7 and equal s, write y=coth²(πs). Then (1) becomes
```
 I_7(J,s)= d sinh(πs)^7 /60 · Q(s,y,d),
 Q=(665+7140y+4200y²)s⁴ + (70+420y)(6−d²)s² +64−20d²+d⁴.    (2)
```
Indeed (t/sin t)^6=1+t²+8t⁴/15+O(t⁶). The log-free numerator factor
[cosh(st)+coth(πs)sinh(st)]^7 has second and fourth derivatives
7+42y and 133+1428y+840y² respectively in the variable st; the
independent sin(dt)/t supplies d,−d³/6,d⁵/120.
Take J=10 (d=21). Q(15/4,coth²(15π/4),21)<0 and
Q(6,coth²(6π),21)>0; even the bounds 1≤y≤1.03 and 1≤y²≤1.07
suffice by simple rational interval bounds. The coth estimate follows
from π>3, e>2 and coth x=1+2/(exp(2x)−1) on the entire interval.
Continuity yields an exact zero strictly between 3.75 and 6; one
numerical location is s≈4.10319527, not an input to the sign proof.
This is a nonzero integer macroscopic charge, inside the allowed
area–spin range for both the exact and large-s area conventions.

## Exact zero sequences at macroscopic area, with both n,s→∞

For any target 0<a₀<1 there are odd n→∞, integers J→∞ and s→∞
with 2J/(ns)→a₀ for which the unaveraged, actual I_n(J,s) vanishes
**exactly at every member**. The sequence can also be chosen with
distinct horizons exhibiting opposite real signs nearby in spin
fraction. Thus a universal pointwise limit for log|I|/A along all
allowed scalings is untenable. This is not a denial of the leading
area exponent of either individual saddle or of a suitably defined
canonical/coarse entropy. In particular it is a statement about
approaching a fixed spin ratio, not about every sequence clamped to
that ratio exactly at each finite n.

Proof without a large-order saddle. At fixed n consider s=S/n and
scale x=S t, a=d/S in an arbitrary compact subinterval of (0,1).
For S→∞ the rescaled analytic factor in (1), after removing
2^(−n)e^(πS)S, converges uniformly on every fixed complex x-circle to
`exp(x)sin(ax)/x`. Indeed (x/S)/sin(x/S)→1 and, exactly,
```
 2^n e^(−πS) sinh((S/n)(π+x/S))^n
      = exp(x) [1−exp(−2πS/n−2x/n)]^n .
```
This convergence is uniform also in the indicated compact set of a.
Cauchy's coefficient formula now gives, with m=n−2,
```
 2^(n−1) i^(n−3) e^(−πS) S^(−m) I_n
   = Im[(1+ia)^m]/m! + o_n(1).                               (3)
```
The zeros of the limiting factor inside (0,1) are simple, at
a_l=tan(lπ/m), 0<l<m/4. For arbitrary 0<a₀<1 choose odd m→∞ and
l=l(m) with lπ/m→arctan(a₀). Pick two angles on opposite sides,
for instance (l±1/4)π/m; they lie inside (0,π/4) eventually. For
fixed n=m+2 vary the continuous colour s at **fixed integral J**
so a=(2J+1)/(ns) runs between their tangents. By (3), for every
sufficiently large such J the two exact residues have opposite real
signs. The common phase i^(3−n) is just ±1. The IVT inside this
interval gives an exact zero of the ORIGINAL contour. Choose J large
enough at each successive n that s≥n as well. The new exact spin
ratio 2J/(ns) differs from a by only 1/(ns); using the true area
√(s²+1) instead additionally changes it by O(1/s²). Both converge
to a₀. This deliberately diagonal argument makes no unsupported
uniform-in-n saddle estimate or assumption about an approximate sine
vanishing. It only needs continuity within actual allowed colours.

The original work itself did not assert positivity of (2.5) and
explicitly described (2.19) as a simplified canonical surrogate.
What is established here is the presence of exact zeros even after
the odd-n reality restriction, which its displayed saddle cancellation
alone does not guarantee. Real-γ results/entropy are separate.

**Kernel boundary.** `RotatingHorizonSelfDualResidue` (stock 4.37.1,
fd188243f9510c25a55de5986a213a5018abf59636512c201171ce411565150e)
checks every derivative through fourth order of the actual normalized
puncture numerator at arbitrary integer multiplicity, assembles the
seventh-puncture sine/denominator/numerator jets, and proves strict
opposite endpoint signs by exact ordered-field arithmetic. Contour
identification, Cauchy coefficient limit, continuity, and the
all-subextremal diagonal result remain analytic.
