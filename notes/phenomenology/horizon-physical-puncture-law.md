[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# From the actual microcanonical horizon to individual puncture areas and fusion channels

A leading entropy alone need not tell which microstates a uniform
counting measure actually selects. Here the preceding full shell
prefactors give the **last puncture law**, joint with its previous
intermediate representation, and by iteration the law of every fixed
finite terminal part of the coupling tree. Use the same real-γ,
ordered marked-charge model. A magnetic increment below is the
difference of adjacent **coupled representation labels**; it is not
asserted to be a single puncture's independently measured magnetic
z-quantum number.

## Finite-distance CS wall at nonzero macroscopic rotation

Take A→∞, (c−vA)/√A bounded with the limit convention of
horizon-rotating-shell-prefactor.md, 0<v<1/u, and k−c→D a fixed
nonnegative integer (or →∞). Let b=B(η), B'(η)=v and
χ_j(η)=sinh((j+1)η)/sinhη. Working backward from the final charge,
let a be the removed genuine puncture colour and D' its new
distance from the upper wall. For fixed D, the **actual limiting
transition probabilities** are
```
 K(D;a,D') = e^(−b A_a) χ_(D')(η)/χ_D(η),
 D'=|D−a|, |D−a|+2, ..., D+a ; otherwise zero.
```
The marginal distribution of a is **independent of D** and equals
(p_a=e^{-b A_a}χ_a(η)). Consequently the colours in every fixed
finite terminal segment become independent, with this same
all-colour law, even though their coupled channel increments are
generally correlated and wall-sensitive. At D=0, a removed colour
a forces D'=a, i.e. the last forward fusion is its highest channel;
nevertheless the colour distribution is unchanged. For D→∞ the
increments m=D'−D instead have the uncensored joint tilt
p_(a,m)=exp(−b A_a+ηm), m=−a,−a+2,...,a. For example the typical
colour distribution responds to the *magnitude* of the extensive
rotation: at zero tilt it was (a+1)e^(−b₀A_a), not a pure spin-1/2
population.

This is a true removal probability, not a putative thermodynamic
assignment: exactly the states ending in (a,h=c−m) are counted by the
same k, the shell shifted by A_a, and marked charge h, provided a
fuses h to c. Divide their count by the original one. Actual fusion
imposes m≥a−2D, giving precisely the above set for D'. All common
normalizations, the finite δ factor and the Gaussian centered offset
cancel. The remaining weight is
```
 e^(−b A_a+ηm) (1−e^(−2η(D'+1)))/(1−e^(−2η(D+1)))
      =e^(−b A_a) χ_(D')(η)/χ_D(η).
```
The elementary hyperbolic character identity
Σ_(D'∈D⊗a) χ_D'=χ_D χ_a proves both normalization and the marginal.
Pointwise convergence already gives total variation on this countable
space: the limiting probabilities sum to one, so there is no escape
of probability to unbounded puncture colour. Iterated joint shell
ratios telescope, giving the stated finite-segment Markov law. If the
limit is D→∞ follow any fixed finite sequence of increments; each
intermediate distance still tends to infinity.

At fixed length and fixed list of colours the total fusion
multiplicity is invariant under permuting those colours by
commutativity of the underlying SU(2)_k fusion characters. Thus the
colour-only statement also applies to any fixed finite set of
distinct deterministic positions (or positions counted from the
end) once the count's length exceeds them. Do not extend this symmetry
claim to the ordered intermediate-channel sequence. The horizon area
itself is the sum of genuine puncture areas; the marked c contributes
no extra area in this reasoning.

## Slow or fixed level: true quantum dimensions, not classical orientations

At fixed k≥2 the stationary/small-level shell law gives a different
fully normalized limiting backward kernel for all 0≤c≤k:
```
 K_k(c;a,h) = e^(−b_k A_a) sin((h+1)π/K)/sin((c+1)π/K),
 h=|c−a|,|c−a|+2,...,min(c+a,2k−c−a), K=k+2.
```
The positive sine eigenvector is exact for every fusion colour, so the
colour marginal is d_(a,k)exp(−b_k A_a) for **any** endpoint c.
As before every fixed set of terminal colours is independent
asymptotically, although the intermediate channel is not: a simple
case is c=k, for which h=k−a is forced. The same kernel approximates
the true finite terminal data on growing subdiffusive schedules
k=o(√A), for the fixed colours/steps, by the relative shell formula.
Both kernels derived here are measurements in this specified ensemble,
not a universal quantum-gravity radiation/evaporation spectrum or
a chemical potential postulated independently of the counts.

Historical/source scope: the integrable SU(2)_k channel and real
area spectrum are inputs. Conditional laws follow from the actual
fixed-window prefactors and the exact finite-level recurrence. Lean
checks for the recurrence and true permitted channels are
RotatingHorizonAllColorImages and RotatingHorizonPolarizedBlocks;
the companion kernel binds hyperbolic-channel weight normalization
at arbitrary D,a. The distributional limit is analytic.

RotatingHorizonPunctureKernel stock Lean 4.37.1 receipt
a966e4729084a6fc4b1671a320bcdf7f385b43a51f212e3945d494d2d698abb8
proves the exact q-polynomial sum on D'=D+a,D+a−2,...,|D−a| for
all input labels, including the undeformed q=1 limit.
