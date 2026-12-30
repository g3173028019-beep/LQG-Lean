[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# At fixed graph and Planck, regular finite-volume weight of true near-kernel states tests actual zero-state overlap, with finite rectangular certificates

The previously established full gapless essential spectrum of the actual original signed scalar/vector master does not decide whether the near-zero spectrum contains regular geometry at fixed physical scale. Those Weyl sequences use diverging physical spin and volume. Here a genuinely regular finite-volume condition permits exact finite-rank filters, and thereby gives a direct necessary and sufficient kernel-overlap criterion plus a quantitative energy/leakage certificate using only TRUE finite signed-word matrix actions. This is an actual operator statement at fixed graph and fixed ħ, rather than a further classical moment or new constraint choice. It also shows precisely what would have to be calculated to exclude regular zero states of an original finite graph. We do not claim the required finite compressed gap has been verified for every regular graph filter or that the full true kernel has now been classified.

## Regular finite volume is a finite-rank condition only with a genuine shape constraint

Fix the original finite cubic connected graph, β>0 and physical area quantum λ>0. On the actual Gauss Hilbert space let A_e=λ sqrt(J_e²) be the true edge spin Casimir area. At each vertex let A_v=Σ_{e incident v} A_e. All these commute strongly with exact original local AL volume V_v (the latter is finite spin-block geometry), and the volumes of distinct vertices commute on the spin-network direct-sum decomposition: left and right edge source angular momenta commute and the corresponding intertwiner spaces factor at fixed spins. In each finite spin block we can therefore use the joint ordinary spectral resolution. Fix a nonzero constant c>0 and V_max<∞. The exact projection R_reg requiring

    V_v² ≥ c² A_v³ at every occupied vertex,
    Σ_v V_v ≤ V_max

is a gauge-invariant joint spectral filter. It is not a universal identity of the AL operator; it is explicitly the resolved noncollapsed shape condition. Since V_v≥0, every A_v ≤ (V_max/c)^(2/3); every individual A_e is bounded by one such incident sum. Every edge representation j_e is therefore bounded by a finite j_max at fixed λ, even if some vertices are unoccupied. A finite graph admits then only finitely many Peter–Weyl representation blocks with finite multiplicity, so R_reg has finite rank. The conclusion would be false if only V≤V_max were used, since high-spin zero/near-zero volume sectors are possible. Additional exact bounded or smooth shape, Gram and holonomy constraints may be tested inside this finite-dimensional sector by compressions; the finite rank of the actual common invariant representation cap suffices. No global spin cutoff of the physical time evolution is asserted.

## The actual zero-sector criterion, despite the essential spectrum touching zero

Use the previous genuine unweighted closed signed scalar/vector master M on this fixed graph. Let T be the closed joint graph operator u↦(C_v u,D_{a,v}u/2) on the intersection of the original word domains with its finite sum norm; it is closed and dense, with actual positive master M=T* T. Equivalently use the restriction of the gauge-invariant form on the full Hilbert space, since the vector target transforms covariantly. Let P₀ be its exact kernel projection, P_ε=1_[0,ε](M). For the fixed finite-rank regular geometry projection R, the spectral theorem gives P_ε→P₀ strongly as ε↓0. Compressed to finite rank this is automatically OPERATOR NORM convergence:

    ||R P_ε R−R P₀ R|| → 0.

The maximum possible regular weight of a unit state ψ in P_ε is exactly ||R P_ε||²=||R P_ε R||. This is just the norm identity for the product of orthogonal projections and includes noncommuting projectors. Thus the sharp maximal near-zero regular probability tends to ||R P₀ R||, not to one simply because the essential spectral set contains arbitrarily small positive numbers. In particular if P₀ has zero overlap with the regular subspace, all actual near-zero spectral states lose their full bounded regular geometry probability. Conversely positive overlap provides an actual exact zero state with positive regular probability (the finite compression attains its nonzero eigenvalue, and its normalized P₀-projection attains the norm). If the maximum tends to ONE, the true kernel contains an exact normalized vector entirely in R. There is no existence claim until the compressed P₀ is determined.

The same conclusion holds for arbitrary unit form-domain states with q_M(ψ)→0, not just spectral-band states. Given any such sequence choose ε_k↓0 with q_M(ψ_k)/ε_k→0; the spectral tail outside [0,ε_k] then tends to zero by Markov, and the bounded R probability approaches that of the projected normalized states. More generally uniformly small norm of the separate original positive forms H_G,H_B can be represented by their positive form sum on the actual common domain if its density is checked (the finite spin test core is included). Its zero sector is the exact intersection of the genuine local positive-root kernels. The same finite-rank criterion applies to that precise sum, without equating its kernel with a different signed scalar/vector master. For nonnegative physical observables with small separate mean energies, the sum form expectation tends to zero and gives exactly this result. In particular no premise of exact strong commutation of the two clocks is needed.

An actual finite matrix criterion for the master overlap is

    B(s)=R s(M+sI)^(-1) R,      s>0.

It is positive, monotone decreasing in s→0 and converges in finite operator norm to R P₀ R. Each finite matrix element comes from the true master resolvent, not the finite square compression of an unbounded operator. The previously established rectangular fixed-output spin enlargement and Mosco/strong-resolvent convergence for the actual primitive joint form applies, hence it can be approximated at fixed s by the genuine enlarged-output spin cutoffs (in the regular finite range all matrix elements converge and finite operator norm convergence follows). The limits are ordered: first enlarge the true signed-word input caps with the full enlarged outputs at fixed s, then s→0. No universal rate of these ordered limits is asserted. For any δ>0 the exact positive spectral inequality

    P_δ ≤ (1+δ/s) s(M+sI)^(-1)

supplies an upper bound on every low-energy regular weight by (1+δ/s)||B(s)||. A rigorously upper-bounded resolvent block can therefore exclude low-energy regular probability to that accuracy. Merely observing convergence of several finite approximate eigenvalues is not such a bound; this criterion identifies the necessary extra extrapolation/analytic control.

## A directly finite quantitative certificate avoiding unknown resolvent tails

There is also a different, entirely finite test for states of very high regular cap probability. The true signed words and their formal adjoints have finite bounded spin shifts. R is finite rank inside a fixed spin cap, so both T R and M R map into actual fixed finite enlarged spin ranges. In particular the actual finite compression RMR=(TR)*TR and the bounded finite-rank M R can both be found using rectangular TRUE signed-word outputs rather than discarding higher-spin children. Let

    λ_R = smallest eigenvalue of (TR)*TR on Ran R,
    a_R = ||T R||,      b_R=||M R||.

If λ_R>0 (a concrete finite matrix certificate), this yields a true energy constraint bound for arbitrary normalized u in Dom T, even if u itself has arbitrarily high spins outside R. Set s=||R u||, t=||(1−R)u||, e=||T u||. Since Ru belongs to Dom M with true finite output, the exact form pairing obeys

    λ_R s² ≤ ||T Ru||²
             = Re〈M Ru,u〉−Re〈M Ru,(1−R)u〉
             ≤ ||T Ru|| ||T u|| + ||M Ru|| ||(1−R)u||
             ≤ s (a_R e + b_R t).

No global commutation of M and R occurs and no unbounded word is applied to an uncontrolled norm-small difference. For s>0 divide by s:

    λ_R s ≤ a_R e+b_R t.

Since a_R>0 under the positive certificate, for regular probability p=s² this yields the quantitative lower bound on the true master form

    〈u,M u〉_form ≥ [ λ_R sqrt(p)−b_R sqrt(1−p) ]_+² / a_R².

This is nontrivial in a specified neighborhood of probability one on the finite regular shape/volume subspace. In particular if p→1 the constraint expectation cannot go to zero while λ_R>0. Conversely any unit exact kernel vector satisfies λ_R sqrt(p)≤b_R sqrt(1−p), i.e. p≤b_R²/(b_R²+λ_R²) with no spectral-gap hypothesis on the full master and no statement that its entire kernel vanishes. This is a genuine finite sufficient criterion for excluding nearly wholly regular, nearly constrained states. Unlike arbitrary square truncation it includes all true shifted spin outputs and their actual adjoints, even in b_R computed with two-word enlarged outputs.

There are nonzero finite genuine examples of positive λ_R: take any finite-spin regular packet with strictly positive true scalar/master norm, such as the earlier homogeneous actual finite-spin quasimodes centered at a positive original master value, and let R project onto its one-dimensional span (or a finite set with positive compressed Gram of the true residuals). The quasimode provides a nonzero λ_R for such a specified test filter. That is only a demonstration of the sharp applicability of the finite certificate to the original words. We have not obtained positive λ_R for the entire joint regular finite-volume filter on all its possibly degenerate blocks; even a nonzero λ_R there would exclude only near-total probability in that filter, while zero or partial overlap requires the actual resolvent criterion. This is precisely the distinction between essential gaplessness, regular vacuum support, and classification of the actual original exact quantum constraints at fixed Planck.

**Proof scope:** Lean verifies the explicit finite energy/leakage inequality, positivity threshold, true scalar spectral resolvent factor, and area spin-bound precursor. The joint area/volume spectral finite rank, norm convergence of exact low-energy spectral projectors after compression, actual word domains and finite rectangular quantitative bound are the full analytical proof above.
