[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual Schwarzschild interior mass fibre: uniform gap for the studied schemes, versus punctured-analytic accumulating shells

Primary source: Zhang et al., *Loop quantum Schwarzschild interior and black hole remnant*, PRD 102 041502, arXiv:2006.08313v4, https://arxiv.org/pdf/2006.08313 Eqs.(6),(8)–(13),(17)–(20). We work precisely with the source operator (10) in the source's explicitly selected ε_b=0 and ordering constant b_b=0 (see text before Eq.11). We prove a quantitative analytic near-zero exclusion for both of their explicit δ_b choices and a limitation of extending this conclusion to arbitrary positive schemes analytic only away from m=0. The mass-shell accumulation example modifies only the allowed holonomy-parameter function, not the factor ordering, Hilbert lattice, constraint or mass variable. It is not proposed as a physically preferred regularization. The result concerns the model's mass-shell spectrum, not evaporation dynamics.

## 1. Exact source fibre, orientation sector and self-adjointness

Use the source p_b eigenvalue p_b=γℓ_p² µ/2, µ=2δ_b n. Put κ=γℓ_p²>0, l=L0γ>0 and δ=δ_b. Then p_b=κδ n. Eq.(8) with zero chosen ordering constant gives B=β_δ/δ independent of δ in this canonical identification of the lattices. On the positive orientation halfline n∈N0 its ket action is

    B|n>=(κ/(2i))[(n+1)|n+1>−n|n−1>],

with absent lower term at n=0. The row action is (B f)_n=κ/(2i)[n f_(n−1)−(n+1)f_(n+1)]. The displayed cross-term sign in source Eq.(11) instead corresponds to B↦−B relative to this Eq.(8) ket-to-row convention; complex conjugation makes those two versions spectrally equivalent for real m, so it is immaterial to the results below. We use the literal Eq.(8) convention consistently.

The original fibre Eq.(10) is exactly

    h(m)=B²+2ml B+γ²κ²δ(m)² n²
        =(B+ml)²+γ²κ²δ(m)² n²−m²l².

The negative orientation branch n≤−1 is decoupled in the actual source, as stated after Eq.(11). For each fixed δ>0, B itself is essentially self-adjoint by the half-line Jacobi Carleman condition after removing the off-diagonal phases (link magnitude κ(n+1)/2, reciprocals have divergent sum). The h(m) graph on c00 also has the self-adjoint extension used by the source and compact resolvent. One direct way to see this is to separate the positive diagonal D_n=κ²[(n+1)²+n²]/4+γ²κ²δ²n² of B²+γ²p_b². The two next-neighbor off-diagonal terms of B² have magnitude asymptotic κ²n²/4 each, giving total asymptotic κ²n²/2; the first-neighbor 2mlB term is only O(n). The tails of the row and column sums for the product of off-diagonal operator with diagonal inverse D^-1 are therefore asymptotically bounded by

    (κ²/2)/(κ²/2+γ²κ²δ²)<1.

Finite rows and columns outside the tail can be treated as bounded finite-rank off-diagonal corrections. The Schur estimate then gives relative bound strictly below one with respect to D, and the Kato–Rellich theorem yields essential self-adjointness on c00 and the diagonal domain D(n²). Equivalently its closed semibounded quadratic form is specified on D(n), since B is bounded by a constant times n+1 and δ>0. Compact embedding of that form domain into ℓ² proves compact resolvent. This is the actual source h(m), not a finite numerical matrix.

## 2. Quantitative uniform gap for regular bounded-below holonomy lengths, including both source examples

Suppose δ(m)≥δ_*>0 whenever 0<|m|<m_*. This holds near zero for both explicit source schemes (constant δ=√Δ, and δ=√Δ/(2|m|), the latter diverging at m=0). This condition does not require analytic continuation through m=0.

For a normalized f in the positive orientation branch put τ=||1_(n≥1) f||. If τ≥1/4 then

    γ²κ²δ²||n f||²≥γ²κ²δ_*²/16.

If τ<1/4 then |f_0|≥√15/4 and |f_2|<1/4. The actual B component at n=1 has magnitude (κ/2)|f_0−2 f_2|, which is ≥(κ/2)(√15/4−1/2)>κ/8. Thus ||B f||²≥κ²/64 in this case. The elementary completed-square inequality

    ||Bf||²+2ml <f,Bf>≥(1/2)||Bf||²−2m²l²

now gives the explicit uniform bound

    h(m) ≥ [c_*−2m²l²] I,
    c_*=min{κ²/128, γ²κ²δ_*²/16}>0.

(The two constants are conservative.) The negative orientation branch has |n|≥1 so the same lower bound follows immediately from the potential. Thus for both full source orientation sectors there is no zero mass-shell root whenever

    0<|m|<min{m_*,sqrt(c_*/(2l²))}.

This proves a genuine quantum mass gap for the source's two explicit schemes, analytically and without the incorrect step of using local perturbation around m=0 for the explicitly singular δ∝1/|m|. It is only a sufficient bound, not the optimum numerical remnant mass. It also does not imply a dynamically stable remnant under coupling to Hawking radiation.

## 3. Different behavior allowed by mere punctured local analyticity

The preprint claims its remnant conclusion for all schemes with δ_b locally analytic in the mass spectral parameter. If analyticity is required at m=0 together with δ(0)>0, the preceding argument verifies the desired near-zero exclusion. But one of its explicit schemes is itself not analytic at zero, suggesting that a statement about general positive functions locally analytic at nonzero masses needs an additional growth condition near zero. Here is an explicit admissible function under that weaker punctured interpretation for which the same source operator has mass-shell roots accumulating to zero.

For m>0 choose

    δ(m)=δ_0 exp[−(m_0/m)^2]

with fixed δ_0,m_0>0 to preserve units. It is positive and real analytic at every positive m (and even analytic on each negative half-axis after extending by |m|), but not analytic at zero. The construction is deliberately chosen to test the broad claim, not one of the standard physical choices.

Fix any desired finite k. We construct a k-dimensional negative spectral subspace of the actual h(m) for all sufficiently small m>0. Put q=log n on n≥1, choose k smooth compact cutoffs in disjoint log windows centered at q∈[C_1/m,C_k/m], all of width W=A/m with fixed large A; arrange gaps of order 1/m. Let normalized continuum envelopes in those windows be

    ψ_j(q)=W^(-1/2) χ((q-a_j)/W) exp(i k_m q),
    k_m=ml/κ,

with fixed χ∈C_c∞((0,1)), ||χ||₂=1. Define actual finite-support lattice states before normalization by f_j(n)=n^(-1/2)ψ_j(log n) on n≥1, f_j(0)=0. Their norms tend to one as m→0 by the Riemann sum ∑n^-1|ψ(log n)|²; the logarithmic spacing log[(n+1)/n] is n^-1+O(n^-2) and the support n starts at exp(C_1/m).

The B row action has controlled first-order limit on these particular states. Setting t=1/n, its difference inside κ/(2i) is

    n f_(n−1)−(n+1) f_(n+1)
      =sqrt n [(1−t)^(-1/2) ψ(q+log(1−t))
                   −(1+t)^(1/2) ψ(q+log(1+t))]
      =−2 n^(-1/2) ψ'(q) + O(n^(-3/2) sup_local(|ψ|+|ψ'|+|ψ''|)).

Indeed both prefactors have the same first-order expansion 1+t/2 and the derivative changes sign. Therefore B f_j=iκ n^(-1/2)ψ_j'(q) plus a norm error exponentially small in C_1/m (polynomial envelope factors harmless). With the adopted carrier, the phase derivative gives exactly −ml f_j, while the envelope derivative costs O(κ/W)=O(κ m/A). After normalization choose A fixed sufficiently large that

    ||(B+ml) f_j||≤ ml/3

for all small m. (For the alternate row sign convention in Eq.11 use the conjugate phase.)

On the union of the k windows n≤exp(C'_k/m) with fixed C'_k. Hence the actual diagonal potential numerator obeys

    γ²κ²δ(m)² ||n f_j||²
       ≤ C exp[−2(m_0/m)^2+2C'_k/m] = o(m²).

The completed constraint square therefore gives q_m(f_j)<−(m l)²/2 for every j and all sufficiently small m. Their supports and the one-step B enlargements are disjoint for small m. Consequently all cross form terms vanish and *every* vector in their k-dimensional span has negative h(m) quadratic form. By the min-max theorem, the number of negative eigenvalues of the actual compact-resolvent h(m) tends to infinity as m→0 along this scheme. No finite cutoff or guessed effective density is part of this construction.

## 4. Exact shell accumulation at zero

For any compact positive mass interval [a,b], δ(m) has a strictly positive minimum, so

    h(m) ≥ γ²κ²(min_[a,b] δ)^2 n² − b²l²

gives a uniform finite upper bound on the number of nonpositive eigenvalues on that interval (count both decoupled orientation halves if desired; it suffices to use the positive branch). The ordered eigenvalues of h(m) are continuous on such an interval by the common D(n) closed form with continuously changing coefficients and uniformly coercive positive δ. More concretely the small coefficient differences are bounded by a small multiple of the form plus a scalar, which gives upper/lower min-max comparison and continuity.

Fix any m_ref>0. For arbitrarily large j, the jth ordered eigenvalue is positive at m_ref while the preceding negative-subspace result makes it strictly negative at some smaller m_j>0. The intermediate value theorem yields an actual positive mass shell s_j with zero eigenvalue. Since on every [a,m_ref] there is uniformly a finite upper bound on the index of a nonpositive eigenvalue, these shell values must tend to zero as j→∞ after selecting the corresponding crossings. Every s_j is an actual square-summable fibre zero eigenvalue. In particular the zero-shell set has zero as an accumulation point despite δ locally real analytic for every nonzero mass.

If the source's mass Hilbert prescription (17)–(20), i.e. counting Hilbert space over these shell values, is used for this punctured-analytic scheme, multiplication by m then has zero in its **spectrum as a limit point**, whether or not there is a state exactly at m=0. Any physically different rigging/measure or domain excluding all these shell solutions requires its own specification; this note does not assert that every such scheme has a sensible Hawking remnant model.

The two families demonstrate precisely what hypotheses matter: the positive near-zero lower bound on δ suffices for the original order's mass exclusion, while punctured local analyticity alone is insufficient. The source's two explicit studied schemes satisfy the former and are not refuted. If its phrase locally analytic is intended specifically to include a positive analytic value at zero, the accumulating-shell example lies outside that stronger hypothesis. The distinction is important because one explicitly studied δ∝1/|m| is itself singular at zero, and the original proof appeals to perturbation around zero without addressing that. No universal claim about black-hole mass spectra across different quantizations is made.

## Lean boundary

KSInteriorMassGapAnalytic.lean checks the exact source quadratic completion, elementary near-gap estimate algebra and finite stencil diagonal normalization. Full operator domains, log-envelope B quasimodes, min-max and shell accumulation are analytic proofs, not claimed full Lean verification.
