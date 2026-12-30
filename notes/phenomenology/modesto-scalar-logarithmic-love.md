[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact logarithmic scalar tidal response of the original self-dual loop quantum black hole

CP13 original physical calculation on the published Modesto–Prémont-Schwarz self-dual metric arXiv:0905.3170 Eq.3–4, Phys.Rev.D80.064041. Distinct from project AOS/KSW/ABV models. Existing works on logarithmic Love numbers in other covariant LQBHs (e.g. arXiv:2505.14784) are relevant context, not the model calculated here. We compute exact dipole and quadrupole logarithmic response coefficients, leading all-multipole small-polymer coefficients, and identify their precise physical scale dependence. Scope: minimally coupled static test scalar, not graviton/axial perturbation or dynamical gravitational Love number.

## Actual metric and exact static scalar reduction

Use original 0905.3170 Eq.3, visually/primary checked. Define q=r_star=sqrt(r_plus r_minus), S=r_plus+r_minus, Delta=(r-r_plus)(r-r_minus)=r²-S r+q², and
```
G(r)=Delta (r+q)²/(r⁴+a0²),
F(r)=Delta r⁴/[(r+q)²(r⁴+a0²)],
R(r)²=H(r)=r²+a0²/r²,
ds²=-G dt²+dr²/F+H dOmega².
r_plus=2m, r_minus=2m P², q=2m P, 0<P<1 .
```
Here a0 is the original minimal-area parameter and P the dimensionless polymer function of the source Eq.4. We use the asymptotically unit-normalized t and the exterior r>r_plus, where G,F>0.

For the actual minimally coupled scalar Phi=phi_l(r) Y_lm static, separation of the wave operator gives
```
d/dr[H sqrt(GF) d phi_l/dr] - l(l+1) sqrt(G/F) phi_l=0.
```
The two exact metric combinations simplify:
```
H sqrt(GF)=Delta,
sqrt(G/F)=(r+q)²/r².
```
Therefore
```
(Delta phi')' - l(l+1)(1+q/r)² phi=0.
```
The entire parameter a0 cancels exactly from the radial static test-field equation, not just at some perturbative order. This includes its horizon regularity at the fixed coordinate r_plus. Conversion to physical areal radius R=r+a0²/(2r³)+... is analytic in inverse r and does not alter the leading logarithmic response coefficient (it can affect analytic lower-order terms and finite scheme choices).

The radial horizon-regular solution exists and is unique up to amplitude: Delta has a simple zero and the second solution has the usual logarithmic endpoint singularity. Its coefficient of the applied growing tide r^l at infinity is nonzero. If it vanished for l>=1, its exterior solution would decay as r^(-l-1) (up to the Frobenius expansion); integrating the real equation against its conjugate gives
```
0 = int_(r_plus)^infty [Delta |phi'|²+l(l+1)(1+q/r)² |phi|²] dr
```
since both boundary terms vanish (regular horizon, decaying infinity). Positivity forces phi=0. Thus it is legitimate to normalize the actual horizon-regular tidal solution by its r^l growing coefficient one. For l=0 the exact horizon-regular scalar is constant, and the tidal local q-dependent result below is restricted to l>=1.

## Exact Frobenius recurrence and logarithmic response

The infinity indicial exponents are l and -l-1. Expand the growing sector
phi=r^l sum_n c_n r^-n, c_0=1, with a possible resonant log at n=2l+1. For L=l(l+1) the exact recurrence before resonance is
```
n(n-2l-1)c_n =
 [S (l-n+1)²+2L q] c_(n-1)
 - q²[(l-n+2)(l-n+1)-L] c_(n-2),
c_(-1)=0 .
```
To check it directly, on one monomial r^p the radial operator has coefficients
[p(p+1)-L] r^p, [-S p²-2Lq] r^(p-1), and q²[p(p-1)-L] r^(p-2). At the resonant n=2l+1 the left coefficient is zero. If the right hand side is R_l, then the growing solution residual at that order is -R_l r^(-l-1), while applying the leading Euler operator to B_l r^(-l-1) log r gives -(2l+1)B_l r^(-l-1). Hence the actual forced log coefficient is B_l=-R_l/(2l+1). Classical Frobenius theory at the regular singular infinity establishes a convergent local expansion with this log and the independent finite decaying coefficient. Horizon regularity cannot remove the log by adding the homogeneous decaying solution.

For l=1 the exact coefficients are
```
c_1=-(S+4q)/2, c_2=qS+3q²,
R_1=q(S+2q)(S+4q),
B_1=-q(S+2q)(S+4q)/3.
```
For l=2 the exact coefficients needed are
```
c_1=-S-3q,
c_2=(S²+15Sq+32q²)/6,
c_3=-q(S²+12Sq+23q²)/3,
c_4=q(S³+21S²q+122Sq²+180q³)/12,
R_2=q(S+2q)(S+7q)(S²+15Sq+32q²)/3,
B_2=-q(S+2q)(S+7q)(S²+15Sq+32q²)/15.
```
They are strictly nonzero and negative for the source's physical q>0. These are exact beyond a small-P approximation. The finite Lean companion checks the corresponding denominator-cleared recurrence row identities.

A tidal response written at an arbitrary normalization radius R_0 has the behavior
phi_l=r^l(known analytic coefficients)+r^(-l-1)[B_l log(r/R_0)+Q_l(R_0)]+...
Changing R_0 multiplies neither B_l nor the applied growing coefficient, but shifts the finite decaying coefficient Q_l by the logarithmic additive term. We establish the scheme-independent running coefficient B_l in this chosen normalization and not a unique finite Love number. The exact response is scalar; this is not a claim about gravitational-wave tidal deformability.

## Leading small-polymer logarithm at every multipole

Let q→0 with S>0 fixed. The outer horizon r_plus=S+O(q²) shifts only at quadratic order. At q=0 the regular solution normalized at infinity is
```
phi_0(r)=[S^l/binom(2l,l)] P_l(2r/S-1).
```
Indeed its leading coefficient is one and it is regular at r=S. Write the actual normalized static solution as phi=phi_0+q phi_1+O(q²). The local resonance coefficient is a polynomial in S,q by the exact finite recurrence (all denominators before resonance depend only on l), so this derivative is unambiguous. Equivalently differentiate the local Frobenius equations or the horizon-regular ODE at q=0. Since Delta has no linear q term, the differentiated equation is
```
L_0 phi_1 = 2 l(l+1) phi_0/r,
L_0=(r(r-S) d/dr)' - l(l+1).
```
The exact Wronskian identity with the unperturbed homogeneous polynomial is
```
d/dr [ r(r-S)(phi_0 phi_1' - phi_0' phi_1) ]
   = 2 l(l+1) phi_0²/r.
```
Because phi_0 is a polynomial, the only logarithmic contribution to the integral on the right comes from its constant term squared. At r=0 that constant coefficient (used algebraically, not asserting the exterior horizon solution is physical at r=0) is (-1)^l S^l/binom(2l,l). On the left, the leading log from the first-order decaying resonance is -(2l+1) B_l'(0) log r. No lower polynomial growing terms or independent homogeneous decaying term can produce a competing leading log here. Therefore for each integer l>=1,
```
B_l(q)= - [2l(l+1)/(2l+1)] q S^(2l)/binom(2l,l)^2 + O(q²).
```
The q=0 Schwarzschild limit has zero running exactly even if a0 is retained in the original static radial equation. The all-multipole leading result reproduces the dipole and quadrupole formulas.

## Physical scale dependence

At infinity the exact metric has
```
G=1-(S-2q)/r+O(r^-2),
F=1-(S+2q)/r+O(r^-2).
```
The ADM mass from the asymptotically Euclidean spatial metric is M_ADM=(S+2q)/2=m(1+P)², while the unit-time potential falloff mass is (S-2q)/2=m(1-P)². We use the actual ADM mass to normalize the static running coefficient, rather than ambiguously calling m both masses. The areal conversion has no impact on these first coefficients. For fixed P>0 both q and S are proportional to m; thus the dimensionless exact dipole/quadrupole B_l/(2 M_ADM)^(2l+1) depends only on P, not on a0/m² and not on large m. To leading small P, since q/S=P/(1+P²),
```
B_l/(2 M_ADM)^(2l+1)
 = -[2l(l+1)/((2l+1) binom(2l,l)^2)] P + O(P²).
```
For l=1 this coefficient is -P/3+O(P²); for l=2 it is -P/15+O(P²).

This is a concrete contrast with models whose only corrections carry an explicit inverse-mass-suppressed Planck-area parameter. The self-dual metric's dimensionless polymer function is an independent parameter: if P is selected small or made mass-dependent, the response can be correspondingly small, but increasing m at a fixed nonzero P does not by itself remove the relative scalar running. This is consistent with the fact that the original metric approaches Schwarzschild when its polymer parameter as well as a0 is removed; it does not assert that P has any particular physical renormalization prescription. We do not infer from this scalar coefficient an astrophysical gravitational-wave bound or claim the paper's entire heavy-hole phenomenology is wrong.

The exact reduction and logarithm analysis establish one concrete physical exterior response of the actual published self-dual model, rather than repeating a different effective LQBH example or fitting an arbitrary potential.
