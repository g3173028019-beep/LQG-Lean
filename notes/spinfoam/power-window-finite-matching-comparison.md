[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A true polynomially growing finite-J window has the compact charged pressure coefficient

We improve the preceding log window to an **actual fixed positive power** of J. There exist constants λ_0>0, c_1>0 (at the fixed equatorial ratios and fixed γ) such that, for every 0<λ<λ_0, with true low cutoff L=⌊J^λ⌋ and every actually allowed matched source/target offset,

    || Z_J P_{J,L} Φ_J P_{J,L} − M̂_L ||
                ≤ C (J^(-41λ)+J^(-λ)+J^(-c_1)).         (1)

In particular on every previously proved genuinely unbounded κ<1/3 charge region one obtains an honest positive-power finite-J norm convergence to its fixed nonzero compact pressure operator T_κ and hence its exact leading coefficient. The new step is uniform polynomial control of the rectangular high-pair residual against the original high-overlap Gaussian. The exponent λ_0 is not claimed large or sharp; this is not the unrestricted polynomial/macroscopic sector.

## 1. Polynomial residual estimates, without discarding the true high Gaussian

Consider the physical coherent residual from ChargedHighPairCofinalPressure. Write n=2s=p+q for the 2s spinor slots left after the common high singlets at a pair have been contracted, with p=s+d, q=s−d, d the signed high-spin difference. In a frame at the first normalized spinor u, write the dual of the second unit spinor as c u_perp + z u with |c|²+|z|²=1; thus |z| is precisely the misalignment sinus between the two original normalized spinors. Up to a unitary rotation/duality and the known b_s≤1, the actual residual is the vector

    √binom(n,p) Sym[u^⊗p ⊗ (c u_perp+z u)^⊗q].

The coefficient on normalized magnetic weight d+l is

    [(q(q−1)…(q−l+1))( (p+1)…(p+l) )]^(1/2)/l!
                     × c^(q−l) z^l.                     (2)

This follows by expanding the q slots and evaluating the orthogonal symmetric projection on a normalized magnetic word. In (2) both length-l factors are ≤n^l on 0≤l≤q. Summing absolute coefficients gives ≤exp(n |z|), a crucial improvement over the earlier exp(Cs) bound when the true high rays nearly agree. For any fixed mixed derivative order k in c,z the same bound is C_k(1+n)^k exp(n|z|): derivatives of c remove at most k powers with coefficients ≤n^k; derivatives of z shift the factorial l! to (l−k)! and give at most n^k exp(n|z|). The statement also holds at c=0,z=0 from the polynomial itself. Frame rotations give fixed-order derivatives of the actual spin-s unitary with norms ≤C_k(1+s)^k by its infinitesimal SU₂ generators, not a dimension-exponential normalization. One may use the smooth unitary frame (u,Ju) on unit spinors without polar-coordinate singularities.

In the high CP1 kernel at a compact normal X these rays are u=unit(X†z_1), v=unit(X†z_2), with y=|det(u,v)|. Their genuine common factor has modulus (1−y²)^(n_0/2) with n_0∼J. Combining it with every fixed-order residual multiplier derivative from (2) gives

    (1−y²)^(n_0/2) exp(C B y)
       ≤ exp(−n_0 y²/2+C B y)
       ≤ exp(C' B²/J),                                   (3)

where B=2+K+L bounds twice-spin labels up to a fixed constant. The last factor is uniformly bounded if B≤c√J. Thus the apparent exp(CB) cost of the compact proof was an artefact of discarding the common high-ray modulus first.

Every remaining finite-order derivative on support radius ≤T+1 now costs only (1+B)^M exp(C T) for fixed M,C. For low magnetic wavefunctions this can be checked directly: the unit vector u^⊗(2j) in the symmetric power and all fixed-order real derivatives at a smooth frame have norms bounded by C_k(1+j)^k times fixed-order spinor derivative bounds. Its scalar product against any unit magnetic vector cannot cost a binomial exponential. The original Lorentz norm modulus is a fixed inverse norm squared and its real γj phase has modulus one; derivatives of that phase cost polynomial powers of j and of the appropriate derivatives of log norms. Hyperbolic matrices, smooth boosts on the positive chart, their inverses, normalized spinors and denominators contribute only exp(C_k T) for a fixed number of derivatives. Residual bounded positive overlap powers of degree ≤CB have the same fixed-order polynomial cost (a derivative at a zero removes a power, never divides by a possibly zero overlap). The constants cover the compact low-edge integrations, magnetic sums and derivatives requried at A/B/C; the number of fixed finite representation indices on the 24-cell graph is polynomial in B once the high core has been removed.

On the compact two-ray IBP tails retain (3) **after** the stabilizer integrations by parts: as in the original physical two-ray proof, the stabilizer generator differentiates the complex high overlap by a pure scalar phase, leaves both true spinor norms fixed and hence preserves its modulus. The k integrations therefore leave the full common high modulus in the final integrand; the differentiated smooth residual is bounded by the right side of (3) times (1+B)^M exp(C T) and the known |det(z_1,z_2)|^-k. This yields the same integrable rescaled near-ray tail with only the claimed polynomial label cost. For limiting compact Fourier tails the rays are already aligned, so (2) and its derivatives have the polynomial bound without requiring (3).

On the near Fourier box |t|,|v|≤n_0^(1/20), the actual transformed rays differ by ≤C exp(C T) n_0^(1/20−1). Along the short comparison interpolation this remains true. If B exp(C T) n_0^(1/20−1)≤c, the exponential in (2) is bounded even *without* (3) while comparing the unmultiplied residual to its aligned value. The quantitative b_s replacement, relative prefactors, Jacobians and high-phase Taylor remainders are then precisely the previous powers with the new polynomial derivative bound. In particular with T≤c' log J sufficiently small and this near-box condition, the compact full-graph error after Z_J is

    ≤ C (1+B)^M exp(C T) J^(-1/20).                      (4)

This estimate uses only finitely many derivatives (e.g. k≥10 for angular tails) and finitely many cells/kernels in the genuine 24-flag network. The compact normal volume and number of partition cells in a ball cost exp(C T), NOT exp(C B T); the argument above supplies a polynomial for every remaining label occurrence. A product of 24 such bounds merely increases the fixed M,C. This justifies an honest positive-power window rather than inferring it from unspecified fixed-representation convergence constants.

## 2. Actual finite-J scale choice and restored norm

Retain the true radial and normal omissions from LogWindowFiniteMatchingComparison, respectively C(1+L)^409 K^-45 and C(1+L)^424 exp(−cT) after normalization. Choose a fixed A with c A>425 and set

    L=⌊J^λ⌋,  K≈J^(10λ),  T=A λ log J.

For λ>0 sufficiently small the true radial band threshold K≥C_0(1+L) holds at large J; B=O(J^(10λ))≤c√J. Choose λ_0 so that 10λ_0<1/2, Aλ_0 is within the compact Fourier Taylor range, 10λ_0+C'Aλ_0<19/20 for the near-box condition, and (10M+CA)λ_0<1/40 in (4). All are genuine fixed inequalities with positive solutions; no numerical physical critical exponent is inferred. The compact error is O(J^-1/40), the radial omission O(J^-41λ), and the normal omission O(J^-λ). The original radial domain and noncompact groups are restored in (1). One may take c_1=1/40 with these choices.

On the charge-κ physical region compressing the error by the true orthogonal exterior projection cannot enlarge it. The infinite charged compact tail adds C_δ J^(-λ[(1−3κ)/7−δ]) to comparison with T_κ for any 0<δ<(1−3κ)/7, proving convergence of the actual pressure coefficient there. With NO restriction on matched offsets, (1) compares to the larger M̂_L but does not settle whether sup_L||M̂_L|| is finite. It does not bound the unrestricted complementary original transfer, or say the whole original principal state is selected by these windows. Numerical values of M,C and a practical lower numerical bound for λ_0 have not been optimized.

## Verification scope

PowerWindowFiniteMatchingComparison.lean checks both degree-n falling/rising factors in the actual off-pole coefficient, the cleared Gaussian completion of the square and the arithmetic of the restored finite-J tail and positive-power choice. The spinor derivative and noncompact integral bounds remain analytic as explicitly stated.
