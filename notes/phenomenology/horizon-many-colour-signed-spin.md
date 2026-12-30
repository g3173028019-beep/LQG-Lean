[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Signed angular response of the actual many-colour horizon

Keep the independent continuous-colour, true fixed-area shell and
Gibbs z^n/n! measure in horizon-selfdual-many-colours.md. In this
note n≡3 (mod 4) so the static residue is strictly positive **without
any absolute value**, while the rotated residue is left signed.
M_J^sgn denotes this integral of the actual [BNP (2.5)](https://arxiv.org/pdf/1607.02380v1#page=4).
For d=2J+1, suppose d/Q^(1/3)→a≥0 and set u₀=(z/2)^(1/3). Then
```
 M_J^sgn /(d M_0) → sinc(a u₀),
 M_J^abs /(d M_0) → |sinc(a u₀)|,       sinc t=sin t/t.
```
For fixed integer J≥1 the first departure from the purely magnetic
multiplicity d has a sharper, actual coefficient:
```
 1−M_J^sgn /(d M_0) ∼ [(d²−1)/6] (z/2)^(2/3) Q^(−2/3).
```
No independence, positivity of a rotating measure, or replacement
of a signed trace by a sum of saddle magnitudes is assumed for the
first result. The scale J∼Q^(1/3) is parametrically different from
the one-common-colour response scale J∼√Q. At a sinc node this is
an additive, not relative, limit. It does not determine the fully
signed extensive-spin entropy.

## Arbitrary shape: the actual reference saddle and a uniform positive baseline

At a fixed actual shape s_i≥0 write S=Σs_i, m=n−3. Exclude the
Lebesgue-null event of a zero colour. Up to the common factor two
and the known phase, the static positive coefficient and the rotating
coefficient divided by d are respectively those of
```
 G(t)=(t/sin t)^(n−2) ∏ sinh(s_i(π+t)),
 G(t) H_d(t),    H_d(t)=sin(dt)/(d sin t).
```
The probability-generating function G(ρw)/G(ρ) has nonnegative
coefficients. Here n=u Q^(2/3), u varying in a fixed compact positive
interval, and Q≤Σ√(1+s_i²)≤Q+δ. Uniformly S=Q+O(n). Choose the
actual positive radius ρ solving
```
 ρ G'(ρ)/G(ρ)=ρ Σ s_i coth(s_i(π+ρ))+(n−2)(1−ρcotρ)=m.
```
The mean on the left is strictly increasing (its logarithmic derivative
is the positive tilted counting variance); it starts at zero. Since
0<s_i[coth(s_i(π+t))−1]≤1/(π+t) at t≥0, comparison at t=m/(2S)
and 2m/S gives a unique root with `ρ=(n/Q)(1+O(n/Q+1/n))`, uniformly
in *every* shape, even microscopic colours much smaller than Q/n.

For precision write log G(t)=const+St+E(t), with the nonconstant
part of E given by the n−2 inverse-sinc logs and the log ratios
```
 L_s(t)=log[(1−e^(−2s(π+t)))/(1−e^(−2πs))].
```
On |t|≤c<π/2 each L_s is analytic with all fixed derivatives bounded
independently of s>0: L_s'=2s/[exp(2s(π+t))−1] is bounded using
|exp(2s(π+t))−1|≥exp(2s(π−c))−1; Cauchy bounds higher derivatives
on slightly smaller disks. The logs have real Taylor coefficients
and L_s(0)=0; the inverse-sinc log begins at order t². Consequently
if E(t)−E(0)=Σ e_j t^j then Σ j^p |e_j|ρ^j=O_p(nρ) at small ρ,
for every fixed p. The exact tilted variance V is m+O(nρ²): in its
difference from the tilted mean the j=1 contributions cancel.
Moreover on the full circle
```
 |G(ρ e^(it))/G(ρ)| ≤ exp(−[Sρ−C nρ](1−cos t)),
```
since |cos(jt)−1|≤j²(1−cos t). The Taylor expansion of the centred
log characteristic function at zero is −V t²/2+O(n|t|³) uniformly.
This establishes by a Gaussian Fourier integral the following
shape-uniform local coefficient statement. For any family of analytic
multipliers H(ρw) uniformly bounded, with uniformly bounded first
derivative for |w|≤1+ε,
```
 [t^m](GH)/[t^m]G = H(ρ)+o(1).
```
The positive reference is itself asymptotic to G(ρ)ρ^(−m)/√(2πV),
so it does not conceal a denominator zero. A bounded multiplier in
the same class also has uniformly O(1) coefficient ratio. The result
applies without replacing any s_i by its mean.

For d/Q^(1/3) bounded the multiplier H_d(ρw)=sinc(dρw)/sinc(ρw)
meets these requirements. On the compact-u range it gives the uniform
per-shape additive ratio sinc(a u)+o(1). Under the static *positive*
shell law n/Q^(2/3) concentrates at u₀. Absolute numerator tails
outside any neighbourhood of u₀ are exponentially smaller: the
unrestricted shape upper bound in horizon-selfdual-many-colours.md
works with d/Q→0 as well (the lower bound is only needed for the
static denominator). For compact-u subsets away from u₀ use its
uniform envelope with a=0; for the two extreme tails use the same
noncompact bound. Integration of the shape-uniform ratio therefore
proves both signed and absolute assertions, even when the limit
vanishes. For the fixed nonzero d correction apply the same multiplier
estimate to t²/ρ² and to the bounded normalized Taylor remainder in
H_d(t)=1−(d²−1)t²/6+O_d(t⁴). This gives the leading deficit
(d²−1)ρ²[1+o(1)]/6 on compact u, uniformly in shape. The tail gap
beats polynomial normalization; concentration now yields precisely
the displayed fixed-J coefficient, not an uncontrolled Taylor expansion
of the limiting sinc law.
