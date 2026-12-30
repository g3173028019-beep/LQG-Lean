[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# More than half the real area discarded, yet the finite horizon remains NPT

The [exact half-puncture threshold](horizon-finite-bath-threshold.md) applies to a spin-½ bath. Here is an explicit counterexample to extrapolating it to equal-capacity or physically larger mixed-colour baths. Use the same ordinary real-γ SU(2) maximally mixed invariant horizon with a common magnetic frame. A and B each consist of **one spin-3/2**; C consists of **three spin-one** punctures. C has three of five punctures, the same maximum angular spin as A+B, and strictly more than half the area: in the common area unit its area is 3√8 whereas A+B has 2√15. Yet
```
   spec(ρ_AB^(T_B)) = { 1/28 (×1),  −1/140 (×3),  1/28 (×5),  113/980 (×7) },
   E_N = log(73/70) > 0 .
```
Replacing that bath by six spin halves of the **same angular capacity** yields a genuinely separable A|B state under the exact prior theorem. This is a counterexample to a tempting *project generalization*, not a claimed error in a published paper. The effect persists in a family with uniformly bounded spins and arbitrarily many punctures.

## Finite magnetic source, independently recomputable at arbitrary colours

Ordinary fusion gives environmental multiplicities n_C(J)=(1,3,2,1) at J=0,1,2,3. Since each retained spin is fixed and there is one copy of each paired J, the original normalized AB state has those probabilities divided by 7, with identity on each spin sector. In the product-twirl basis T_d used in [the full qubit calculation](horizon-complete-bath-negativity.md), the four diagonal J probabilities of aT₀+bT₁+cT₂+dT₃ are
```
 a/4,   9a/20+3b/10,   a/4+b/2+c/2,   a/20+b/5+c/2+d .
```
The actual original coefficients are (4/7,4/7,−2/7,1/7). Reversing them is the true local partial time reversal T_d↔T_(3−d); divide the new J probabilities by 2J+1 to get the signed eigenvalues above. In particular simply replacing the three spin-one sites by their six constituent qubits without the local symmetric-spin projections changes the physical answer. The [exact short evaluator] (archive reference: horizon_magnetic_transpose.py) performs the triangular Clebsch inversion, reversal and optional ordinary fusion for **any fixed pair of local spins and any finite bath word**; it never forms the full tensor magnetic matrix.

## An all-integer complement diagnostic directly from the original Gauss word

More generally, take equal retained local spins j in one physically occupied pair of local sectors. Suppose the environment consists of integer spins s_i with total angular capacity H=Σs_i=2j. Then all of its occupied spins K≤H fit the AB product. Put d=2j+1, S=Σ_i s_i(s_i+1), and Z=Σ_K n_C(K) (the zero magnetic weight multiplicity). The first two actual partial-time-reversed eigenvalues at total J=0 and J=1 are
```
   λ₀=1/(dZ),
   λ₁=[S−2j(j+1)]/[2d j(j+1)Z].
```
In particular when the bath's integer spin shares satisfy Σ_i s_i² < H²/2, its J=1 magnetic partial-transpose level is strictly negative, despite equality of angular capacity. No J≥2 criterion is inferred from its sign or absence.

To derive it, Π₀ is the true two-spin singlet projector and Π₀^Θ=F/d, with F ordinary swap and Θ the partial time reversal. The three vectors (J_A^i⊗I)|singlet⟩ are orthogonal with squared norm j(j+1)/3 and span spin one; hence Π₁^Θ=[3/(d j(j+1))](J_A·J_B)F. On original spin K the dot product is [K(K+1)−2j(j+1)]/2 and swap has sign (−1)^(H−K). Thus these two eigenvalues require the complete signed zeroth and Casimir moments of the original environmental multiplicities, not its largest spin alone. On each actual ordinary integer-spin fusion a⊗b, grouping the allowed J=|a−b|,…,a+b in adjacent alternating pairs gives
```
 Σ_J (−1)^(a+b−J)=1,
 Σ_J (−1)^(a+b−J)J(J+1)=a(a+1)+b(b+1).
```
The signs telescope along any fusion path; induction over the entire word proves the moments 1 and S. Equivalently the character and its second derivative at a physical π rotation give exactly those same signs. The congruence counts differ for half-integer environmental factors, so this is not a capacity-only rule for them.

For a family take **n spin-3/2 sites in each retained region and M=3n spin-one sites in C**, and measure both retained local spins at their maxima j=M/2. These flags occur with nonzero multiplicity one on each side. Their actual environment Z=[x^M](1+x+x²)^M gives
```
       λ₁=(2−M)/[(M+1)(M+2)Z] <0,     M=3n≥3 .
```
Because local flags remain orthogonal upon transposition, the whole unconditional finite AB state is NPT, not only a fictitious conditional state. Every n has discarded area 3n√8>2n√15 and 60% of the punctures. The flags need not be typical; the [quantitative many-colour recovery](horizon-physical-coherent-recovery.md) still forces the full log negativity to zero as n grows. Thus the collective magnetic structure of the environment decides exact finite separability, even in a model with the same κ-area spectrum and the same ordinary SU(2) Gauss law.

**Verification.** Native stock `RotatingHorizonColouredBathCounterexample` 726cd8cef773 builds the real fusion range and proves its signed mass/Casimir for every integer-spin word, checks both full five-puncture rows, its exact trace norm, the arbitrary-size family coefficient and its strict physical-area comparison. Spin-representation/projector identifications are the explicit finite argument above. This finite effect is specific to the static gauge-invariant mixture, not a claim about the full horizon dynamics.
