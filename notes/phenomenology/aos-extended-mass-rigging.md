[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Extended-phase-space AOS black hole: exact growing recurrence modes, critical norm moments and rigging distinction

Primary source: *Extended phase space quantization of a black hole interior model in Loop Quantum Cosmology*, arXiv:2306.06090 (https://arxiv.org/pdf/2306.06090), Eqs.(2.7),(3.6)–(3.9),(3.12),(4.1)–(4.15),(5.1)–(5.6). The authors deliberately use the algebraic dual to allow continuous mass values outside the discrete normalizable shell spectrum, and propose absorbing growing norms. Here we derive the exact discrete asymptotic of their actual b-sector recurrence (not just a WDW differential ansatz), its weight threshold and a precise distinction from ordinary spectral group averaging. The latter does not prohibit an explicitly different physical inner product.

## 1. Actual MMO recurrence and its two exact asymptotic transport equations

On the positive b-sector source semilattice let µ~=ε~+2n, n≥0 with a=ε~/2∈(0,1]. Then Eq.(2.7) gives p̃_b=γ(n+a). The actual Ω_b row from Eqs.(3.9),(3.12), ω_b=1/8 and f±=2sqrt(µ~(µ~±2)) away from the first site, is

    (Ω ψ)_n = i/2 [sqrt((n+a)(n+a+1)) ψ_(n+1)
                    −sqrt((n+a)(n+a−1)) ψ_(n−1)],

with the lower term absent on the first site because of the source sign factor. The full zero equation (4.1), with mc=mL0, is

    (Ω²+2mc Ω+γ²δ_b²(n+a)²)ψ=0.

Here γ>0 and d=γ|δ_b|>0; this is the literal flux normalization in (2.7) and operator (3.6). If the symbol δ_b is instead defined to include γ, write d=|δ_b|; the derivation is unchanged. Eqs.(4.9)–(4.10) of the identifiable source text display δ_b without this explicit γ, while (2.7) and (4.14) retain γ. The following formulas specify the direct operator convention rather than assuming that possible notational difference away.

On the tail seek a formal leading component ψ_n=r^n n^s. Define

    C(r)=i(r−r⁻¹)/2, E(r)=i(r+r⁻¹)/2.

Using sqrt((n+a)(n+a±1))=n+a±1/2+O(n^-1) and ψ_(n±1)=r^±1 ψ_n[1±s/n+O(n^-2)], we obtain

    Ω(r^n n^s) = r^n n^s [ n C + a C + (s+1/2)E + O(n^-1)].

Applying Ω once more to these two leading terms, with the shift s→s+1 on the nC term, gives the n² and n coefficients of h:

    n²(C²+d²)
     + n[2a(C²+d²)+C((2s+2)E+2mc)].

Hence the exact characteristic and first transport conditions for every tail root are

    C²+d²=0,
    s=−1−mc/E,

because C≠0. With R=sqrt(1+d²)+d>1, there are four separate characteristic roots

    r ∈ {R, −R, R⁻¹, −R⁻¹}.

Their E values are ±i sqrt(1+d²), with sign matching r>0 or r<0. Thus all transport powers have real part −1 and imag parts ± b with b=mc/sqrt(1+d²). The precise exponential rate in the original µ~ coordinate is (1/2)log R in the growing amplitude, while the leading modulus power is µ~^-1. These are derived from the actual difference coefficients, not assumed from smoothness of an interlaced branch.

## 2. Existence of four actual recurrence modes, including the growing pair

At n sufficiently large the source five-term equation has nonzero outer coefficients and defines an invertible four-dimensional first-order transfer recurrence X_(n+1)=T_n X_n. Dividing coefficients by the nonzero leading n², all entries admit expansions T_0+T_1/n+O(n^-2). The characteristic roots above are four distinct nonzero eigenvalues of the companion matrix T_0; none coincides because d>0. Diagonalize T_0. A near-identity substitution I+K/n then removes every off-diagonal 1/n term: entry j,k of the required commutator solves a linear scalar equation with coefficient r_j−r_k, nonzero. The transformed recurrence is

    Y_(n+1)=[diag(r_j(1+s_j/n))+R_n]Y_n,
    ||R_n||=O(n^-2).

The diagonal s_j coincide with the first transport values computed above; this can be checked by substituting the companion vector of r_j^n n^s and matching the order 1/n coefficient. All s_j have equal real part −1. Thus for any pair j,k the quotient of their normalized diagonal products has magnitude bounded by constant times |r_j/r_k|^(n−m) between two tail sites. Indeed real powers cancel, and the residual logarithm of the product ratio beyond the leading 1/n term is summable O(n^-2). This is the simple dichotomy case of discrete asymptotic integration (cf. Benzaid–Lutz, Studies in Applied Mathematics 77 (1987), 195–221, https://doi.org/10.1002/sapm1987773195).

For completeness an elementary construction is available here. For each fixed j divide Y_n by its scalar diagonal product d_j(n). Seek a bounded vector z_n tending to e_j. The diagonal homogeneous ratios are r_k/r_j times their 1/n factors, and the transformed error remains summable. For components k with |r_k|<|r_j| use the forward variation-of-constants sum from a sufficiently large n0 with zero initial component; its exponential stable kernel is bounded and gives limit zero. For the other components k≠j use the negative backward variation-of-constants sum from infinity; the inverse-product kernels are uniformly bounded because their modulus is either contracting or of bounded product at equal modulus. For component j use 1 minus the tail sum. These formulas define an affine contraction on bounded vector sequences when n0 is large, since the sum of the error norms there is arbitrarily small and all the kernels have a common bound. Its fixed point tends to e_j: each backward sum vanishes at infinity by summability, and the forward stable sum vanishes by splitting at a fixed tail index and exponential decay of the initial part. Transforming back gives four independent actual solutions (the normalized columns approach the diagonal eigenbasis) with asymptotic

    ψ_n^(j)=r_j^n n^(s_j)(c_j+o(1)), c_j≠0.

This argument applies on every compact positive d-range separated from zero and bounded mc; the error constants and contraction tail can be chosen uniformly on such compact parameter sets. It is not a claim made in the singular δ_b=0 limit. In particular the growing/damping alternatives of the source are exact for the original recurrence, with the above explicit normalization convention.

## 3. Critical exponential weight and its sharp first-moment limitation

The two source lower-end recurrence relations restrict the four-dimensional tail solution space to a two-dimensional space of actual solutions on the halfline. The normalizable branch requires the two growing coefficients to vanish. If a nonzero lower-end solution is entirely in the pair of decaying modes, it is exponentially decaying and belongs to D(n²), hence is a genuine square-summable zero eigenstate of the original compact-resolvent self-adjoint fibre. At any fixed *off-shell* mass (zero not in the fibre spectrum) this is impossible. Every nonzero algebraic-dual solution satisfying the lower-end equations therefore has a nonzero growing pair.

Absorbing nonzero normalizations into constants A,B, its growing part has

    ψ_n = R^n n^-1 [ A n^(ib) + (-1)^n B n^(-ib) + o(1) ],

plus a decaying term, with at least one of A,B nonzero. Exact parity phases can exchange the names A,B; this does not affect the following estimates. For n and n+1 together, the second bracket approaches the sum/difference pair of the same two complex amplitudes up to o(1); |n^ib|=1. The parallelogram identity gives

    |A n^ib + (-1)^n B n^-ib|²
      + |A n^ib − (-1)^n B n^-ib|²
          = 2(|A|²+|B|²)>0.

Consequently the consecutive-pair norm, after multiplying each squared amplitude by R^-2n at its own index, lies between positive constants times n^-2 for all sufficiently large n. This controls interlaced phase cancellations exactly; pointwise growth of each individual coefficient is not required.

Thus the minimal natural exponential b-weight which cancels the growing rate gives the precise moment threshold

    Σ_n R^-2n (1+n)^p |ψ_n|² < ∞   iff   p<1

for every off-shell nonzero lower-end solution, p≥0 (also finite for negative p). In other words, the critically damped norm itself exists, but the first positive b-label moment already diverges logarithmically, and all higher moments diverge. With any strictly stronger exponential suppression all polynomial moments are finite at that fixed mass; with weaker exponential suppression even the squared norm diverges.

The mass-dependent critical weight is the direct counterpart of the source proposal following Eq.(5.5). The source's alternative fixed bound B in Eq.(5.6) produces finite norm when its exponent dominates the actual d=γ|δ_b(m)| exponent; a strict inequality gives stronger damping. The moment threshold is a statement about the b-coordinate conditional distribution of that proposed weighted geometry norm. It is *not* a claim that p_b itself is a Dirac observable on the full constrained space (a physical relational triad measurement needs a specified clock). It identifies an actual distinction between making generalized states normalizable in a new weight and obtaining finite geometric moments there.

## 4. Why a mass-independent removal of the divergent counting norm cannot recover all such states

For a chosen nonzero lower-end data branch depending continuously on m off shell, the tail mode coefficients depend continuously on the parameters on compact nonzero d-ranges. This follows from finite transfer products and the uniform tail contraction above. In particular on any compact off-shell region with normalized nonzero boundary data, the sum of growing coefficient squares is positive and has a positive lower bound (after shrinking to compact if needed). The consecutive-pair estimate therefore gives the truncated original counting norm through n=N comparable to R(m)^(2N)/N², with constants uniform on such compact sets; the final pair gives the lower bound and geometric tail sum plus compact initial terms the upper.

Suppose the mass-dependent δ_b on shell (as in the large-mass AOS scaling) is nonconstant. Choose two disjoint compact positive-measure mass intervals off shell, with R in the first bounded above by R_low and in the second bounded below by R_high>R_low, and smooth nonzero mass profiles supported there. Their raw geometric norm cutoff contributions from (5.4) have ratio bounded by a constant times (R_low/R_high)^(2N), hence tending to zero. Thus no *single mass-independent scalar sequence* multiplying the raw cutoff norm makes both classes converge to finite positive numbers. A mass-dependent renormalization or a genuinely changed measure is necessary; a global normalization constant cannot remove the divergence uniformly across the proposed continuous mass family. This gives exact growth-based content to the source's suggested mass-dependent redefining procedure.

If a particular physical model has a constant δ_b, this specific exponential-rate comparison does not apply; phase/boundary data considerations may still matter, but are not claimed here.

## 5. Standard spectral group averaging versus the alternative weighted dual space

The source Eq.(4.1) itself acknowledges a positive compact-resolvent b-fibre Q_b(a) and discrete normalizable zero-shell condition. In the original counting Hilbert space with the usual self-adjoint fibre and the source Ω_c Lebesgue spectral parameter, on-shell δ functions reduce the geometric constraint to a direct integral over mass of these fibres. On any compact mass interval off the usual shell set with δ_b smooth positive and uniformly bounded away from zero, continuity of the compact-resolvent spectrum in the form sense gives a uniform gap in absolute value around constraint energy zero (shrink interval if needed). Indeed bounded mass and δ on a compact interval provide common form coercivity in n and uniform finite number of eigenvalues near zero; continuity then bounds their distance to zero positively.

For states supported there the original self-adjoint constraint spectral projection onto sufficiently small |h| is exactly zero. Therefore any standard spectral group-averaging zero-energy rigging (regularized δ of that original operator) gives no physical norm on such off-shell mass profiles, irrespective of the availability of nonnormalizable algebraic-dual zero solutions. The alternative norm (5.5)–(5.6), with a deliberately enlarged dual solution habitat and damped b weights, can instead assign positive mass norms there. It is a different physical rigging choice, not the original counting-Hilbert spectral projection with its delta normalization. An actual continuous-mass physical Hilbert space with that choice is not logically ruled out by this comparison, but requires justification of which observable adjoints/constraints and physical predictions that changed inner product is intended to implement. The earlier discrete-mass and continuous-dual constructions should not be treated as simply contradictory spectra of the same spectral reduction.

## Lean boundary

AOSExtendedMassRigging.lean contains the exact first transport cancellation, characteristic algebra and consecutive-pair norm identity. The actual recurrence diagonalization, uniform growth/weight threshold, geometric cutoff comparison and original spectral rigging distinction are analytic proofs, not a claim of full Lean verification. The normalization distinction is scoped to the identifiable original displayed equations.
