[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original massive inflaton volume-pair physical clock: exact high scalar energy sign and compact relational evolution correction

Use the exact original source massive homogeneous volume recursion and coherent unitaries V_n,± obtained in inflaton-volume-lagrangian-clock.md (source arXiv:1307.5222v2 (43)–(46), IV.B). This derives a physically useful high-scalar-excitation property of those exact positive volume-pair readouts: at every fixed finite volume the coherent normalized map differs from its explicit constant sign/phase by a compact operator, and physical scalar readout transport has a compact correction. This is about the true source finite-volume quantum scalar dynamics, not an approximation obtained by freezing its noncommuting transfer factors.

## 1. True transfer principal sign and positive elliptic comparison

Recall T_n is the exact transfer from initial scalar f to Ψ_n, with B_j=2j²−π²/a−c j²φ², a,c>0, and leading coefficient of T_(n+1)
```
(-1)^n κ (∏_(j=1)^n (p²/a+c j² φ²)),   κ=1/∏_(j=1)^n a_j>0.
```
All lower-order noncommuting factors are actual differential polynomials. The coherent complex transfer Z_n,+=T_n+i T_(n+1) is invertible from oscillator graph H^(2n) onto L² by the preceding maximal Lagrangian and polar proof. For this sign normalize its principal phase:
```
Z' = (-1)^n (-i) Z_n,+ .
```
Its principal scalar polynomial q_n(p,φ)=κ∏_(j=1)^n(p²/a+c j² φ²) is real, strictly positive off the origin, homogeneous degree 2n with positive coefficients in monomials p^(2j)φ^(2(n-j)). For the minus coherent sign one instead uses (+i)(-1)^n. The normalized operator's lower-order terms can be complex/nonselfadjoint, as the exact transfer factors are not made commuting.

Construct positive scalar comparison P with the exact same principal polynomial by writing q_n=Σ_(j=0)^n d_j p^(2j)φ^(2(n−j)), d_j>0, and using the positive quadratic form on scalar Schwartz
```
p(f)=D||f||²+Σ_(j=0)^n d_j ||π^j φ^(n−j) f||².
```
Choose D sufficiently large. This form is equivalent to oscillator H^n norm squared. To see the lower bound, let H_osc=1+π²+φ². The expansion of H_osc^n after moving all π and φ factors to match the quadratic norm ordering has principal terms Σ binomial coefficients times (π^j φ^(n−j))* (π^j φ^(n−j)). Every commutator [π,φ]=-i decreases total degree by two; remaining terms therefore have graph quadratic form bound C||f||_(H^(n−1))² by splitting each polynomial word into factors of orders at most n−1. This lower-order term is absorbed by an arbitrarily small multiple of ||f||_(H^n)² and a constant ||f||² via oscillator spectral interpolation, so the positive principal coefficients give the desired comparison after adding D. The upper bound is immediate from the oscillator ladder estimates. Thus the Friedrichs operator P is positive self-adjoint with P≥1. On Schwartz its actual differential expression has principal polynomial q_n.

Moreover D(P)=H^(2n) with equivalent graph norm. Indeed its differential expression has the same principal part as the ordered product of fixed invertible shifted massive harmonic operators (compare the proof for T_n). All differences have order ≤2n−2. For a distributional f∈L² for which Pf∈L², the same inverse shifted-product bootstrap gains two oscillator orders repeatedly, giving f∈H^(2n). The Friedrichs graph domain obeys that distributional equation and thus lies in this space. Conversely H^(2n) lies in the operator domain by density of Schwartz in this graph norm, continuity of the expression and closedness of the Friedrichs operator. The graph equivalence follows from the earlier lower-order absorption. The comparison is chosen for proof of the principal sign only; it is not added to the source constraint.

It follows that R=Z'−P, and the corresponding formal adjoint difference R*, are differential polynomials of oscillator order at most 2(n−1), hence controlled by H^(2n−2). Their relative bound with respect to P has arbitrary small leading coefficient via oscillator interpolation. More quantitatively
```
||R f|| + ||R* f|| ≤ C ||P f||^α ||f||^(1−α),
α=(n−1)/n<1
```
(with the n=1 case simply bounded). This again uses the oscillator spectral interpolation and graph equivalence, without assuming the original T factors commute. Both P and Z' have the actual same graph domain H^(2n).

## 2. Compactness of the true polar correction without a symbol-level assumption

Consider the two self-adjoint graded operators on doubled scalar Hilbert space
```
D_Z=[[0,Z'^*],[Z',0]],   D_P=[[0,P],[P,0]].
```
D_Z is self-adjoint for closed Z', and invertible because Z' is boundedly invertible as an L² graph operator from the exact adjacent-volume construction. D_P is likewise self-adjoint and invertible. The relative graph estimate also gives D(Z'^*)=H^(2n): the formal differential adjoint has the same principal symbol and the maximal distributional domain bootstrap, with adjoint domain identified by scalar test pairings. Thus the difference of the actual block operators is made of the lower-order R,R* and is D_P^α-relative controlled as above. Both have compact resolvents by the oscillator-domain compact embedding.

For real t≥1, the self-adjoint resolvent identity gives
```
||(D_Z−i t)^-1−(D_P−i t)^-1||
 ≤ ||(D_Z−i t)^-1|| · ||(D_Z−D_P)(D_P−i t)^-1||
 ≤ C t^(α−2).
```
Indeed apply the interpolation estimate to f=(D_P−i t)^-1 g: its norm O(t^-1)||g|| and ||D_P f||≤||g||. The same estimate holds at −it. Since α<1 this is integrable at infinity. For t near zero both self-adjoint blocks have gaps at zero, so the resolvent differences are bounded. Each resolvent difference is compact. The exact sign function integral for invertible self-adjoint D,
sign D=(2/π)∫_0∞ D(D²+t²)^-1 dt in the strong sense,
has difference between D_Z and D_P converging in operator norm by the above integrable bound, using D(D²+t²)^-1=[(D−it)^-1+(D+it)^-1]/2. Therefore sign D_Z−sign D_P is compact. The off-diagonal blocks of these signs are the polar unitary of Z' and the identity, respectively. This proves the compact correction result rigorously without just replacing the full polar factor by its classical symbol.

Return to the actual coherent clock polar map:
```
V_n,+ = i (-1)^n I + K_n,+,
V_n,- = -i (-1)^n I + K_n,-,
```
with compact K_n,± on the exact original scalar Hilbert space. The statement includes any one-slice resonance, since Z_n,± remain invertible by the source maximal Lagrangian proof. A phase convention can multiply by the displayed scalar signs, but the content is the compact nonconstant part of the actual unitary readout.

## 3. True high scalar excitation relational consequence

For every normalized sequence f_l weakly converging to zero in the original initial scalar Hilbert space (in particular orthogonal harmonic excitation sequence, or high scalar oscillator spectral support escaping all compact levels),
```
||V_n,± f_l ∓ i(-1)^n f_l||→0
```
for any fixed finite n. Thus the positive normalized actual volume-pair scalar readout of very high scalar excitations is asymptotically the original scalar state up to its definite transfer phase; it is not affected at leading order by the lower-order noncommuting factors. For any two finite volumes n,m the exact coherent relational representation transfer V_m,± V_n,±* differs from (-1)^(m+n) I by a compact operator; for bounded scalar observable O, V_n,±* O V_n,±−O is compact. Consequently high-excitation relational expectation changes tend to zero for any fixed bounded coordinate or momentum effect or Weyl observable. The sign-symmetric pair POVM has the same property by its exact average formula. No statements about unbounded scalar energy expectation follow automatically because compact conjugation in bounded-observable topology does not preserve all unbounded domains.

This clarifies an exact feature of the chosen original positive volume-pair physical clock: leading scalar high-frequency behavior is a phase, while finite oscillator content retains genuinely noncommuting quantum volume dependence. It does not identify geometric proper time or claim a global n→∞ estimate; the constants and compact operators need not be controlled uniformly as n grows. Nor does it identify the regular undensitized zero spectral norm or full inhomogeneous hybrid physical Hilbert space with this initial-data clock.

Lean boundary: InflatonVolumeClockHighScalarLimit.lean checks exact principal sign/product, positive phase cancellation and inverse resolvent identities. Positive oscillator graph comparison, graded resolvent sign/compact proof and actual relational high-scalar limit are analytic proofs.
