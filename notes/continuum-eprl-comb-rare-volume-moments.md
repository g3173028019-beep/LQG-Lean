[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True finite-boundary mean and variance convergence in the original fixed-Planck rare-volume limit

CP16 continuum #355. Complete #354's compound-Poisson **distributional** quantum cut-volume limit by proving uniform fourth moment control under the actual normalized finite comb with its original terminating leaf vectors. Thus its first and second true total physical volume moments converge, not just its bounded test functions. This requires a separate nontrivial treatment of the genuine nonvacuum endpoint fragments of the original amplitude (total variation comparison alone is insufficient for unbounded volume). At fixed G,gamma the result is a finite strictly positive limiting total volume expectation and variance in a sparse original quantum-geometry scaling; it is not a smooth fixed-volume spacetime or a proper-time result.

## Strengthen only the fixed reference summability, not the physical model

Use exactly #354's physical rare-success scaling: true normalized comb transfer \(\tilde B_m\), its true leaf \(\tilde u_m\), positive Perron radius rho_m, normalized \(T_m=\tilde B_m/\rho_m\), and nonvacuum block D_m with \(\|D_m\|\to0\). Its endpoint column b_m and nonvacuum leaf component \(u_{Q,m}\) tend to zero in l² because the original vacuum term dominates the spectral atom sum. The actual new mark at every transition is its genuine intrinsic volume measurement in the complete true center Gauss trace and ordinary spin/leaf sum; positive volume requires both spine labels nonzero. Thus marks on transitions into or out of vacuum are **exactly zero**, not just suppressed. Write \(D_m^{[k]}\) for the genuine nonvacuum-block transfer with insertion of the k-th power of the actual local volume (normalized by rho_m and the same ordinary common vacuum scalar factors). These real nonnegative matrices include all actual unbounded physical p and side spin sums and the true volume spectral resolutions.

Choose once a larger finite reference rim \(m_0\ge16\) in the actual same family. The ordinary operator norm of intrinsic volume grows at most as max-spin^(3/2), so its fourth power is bounded by a sixth power of the true maximum spin. The genuine center+leaf marked estimate from #342 extends directly to this exponent \(r=6\) at such m0: its three-interval tail calculation uses \(\sum_{c>b}c^{3-2m+r}\), finite with the same power estimate when m>=16,r<=6, and gives the actual marked entry upper bound \(C_m\max(a,b)^{5-m+r}\), of inverse-power at least 5 for r=6 and m0>=16. This is summable over both actual independent spine labels (so also Hilbert–Schmidt). All constants here are for one fixed finite reference m0. The genuinely positive spectral atom expansion of #354, with true normalized eigenvalue bases in [0,1], now bounds all corresponding marked operator norms uniformly for m>=m0: adding real rim factors never increases a given normalized atom, and rho_m>=1. This gives \(\|D_m^{[k]}\|\le C\) for k=1,...,4 (using the actual sixth-power upper moment at the reference). There is no change of boundary state, face weight, Planck scale or moment-generating role of the actual parameter m.

As before we may increase reference m0 finitely until the unnormalized nonvacuum block has norm strictly less than one. For a real successful excursion of length ell, the true total fourth volume is bounded by \(\ell^3\sum_i\nu_i^4\) by the ordinary power convexity inequality for nonnegative physical volume marks. In the reference atom sum this means insert one actual fourth-mark matrix in the nonvacuum path, keep the same true endpoint columns, and multiply by a polynomial in ell. The norm-convergent geometric-series estimate of #354 therefore supplies
\(\sum_{\omega\,{\rm successful}} c_\omega \beta_\omega^{m_0}\nu_\omega^4<\infty\).
No additional internal-label weight is introduced. Consequently the exact same leading maximal successful atom base \(\beta_*\) and its finite physical mark law \(J_*\) from #354 satisfy convergence of conditional successful excursion moments through order four, by the same dominated convergence with \(\beta_*^{-m_0}\) factor. In particular their fourth moments are uniformly bounded as m→∞. This only raises the fixed proof reference rim, not the actual chosen double-growth scaling \(n_m s_m\to\lambda\).

## Uniform fourth moment for vacuum-start paths of at most n_m steps

The genuine independent complete return excursions from vacuum have total volume X_m with success probability s_m. Their nonzero marks have law J_m as in #354. Thus for k=1,...,4,
\[
 {\bf E}X_m^k=s_m\,{\bf E}J_m^k\le C_k s_m.
\]
For n independent genuine complete excursions, expand the fourth power of their nonnegative accumulated volume. By independence, every monomial involving r distinct excursions, 1<=r<=4, has expectation at most C s_m^r; the number of its placements is O(n^r) (explicitly the ordinary five partitions of four with coefficients 1,4,3,6,1). Since \(n_m s_m\) stays bounded, the first n_m excursion total has uniformly bounded fourth moment.

For any k<=n_m actual center transitions of the genuine original Markov chain started at vacuum, its accumulated true nonnegative volume is bounded by the total of its first k **complete** future return excursions: each excursion lasts at least one step, and if the kth actual transition lies inside an incomplete excursion that excursion is among the first k. Including its whole future mark only increases volume. Hence all these vacuum-start k-step true mark totals have fourth moments bounded uniformly in m and k<=n_m. The unnormalized vacuum-to-vacuum bridge path weights are exactly the original \((T_m^k)_{00}\) transition weights with their true marks (Perron vector ratios telescope between the two vacuum endpoints), so their unnormalized volume moments obey the same upper bounds without dividing by any return probability. Since the genuine return probability tends to one at n_m as #354 proves, their normalized fourth moments are likewise uniformly bounded. This controls the entire middle part of the actual finite cylinder without assuming it was a stationary law from the first step.

## True nonvacuum end leaves: physical first/last vacuum fragment control

The original finite comb weighting uses **both actual terminating leaves** \(\tilde u_m\), not imposed vacuum endpoints. We prove separately that its unbounded volume moments are controlled, beyond the bounded-event total variation comparison of #354. Decompose the genuine label paths according to their first and last occurrences of vacuum. For a path that contains at least one vacuum cut, this yields a prefix from its actual initial leaf to its first vacuum, a genuine vacuum-to-vacuum middle (possibly zero steps), and a suffix from its last vacuum to its final actual leaf. The unique prefix/suffix may be empty if that endpoint is vacuum; otherwise it is entirely in the nonvacuum block until its last transition to zero. This is simply partitioning the actual positive full spin trace, with its true center spectral mark insertions.

For a nonempty prefix of length r>=1 the genuine unnormalized weight, summed over all its actual internal signs/spins, is
\[
 \langle u_{Q,m},D_m^{r-1} b_m\rangle .
\]
The last step into vacuum contributes zero volume. Summing r>=1 and using the strict current nonvacuum norm \(\|D_m\|\le1/2\) for all sufficiently large m gives total prefix weight
\(L_m^{[0]}\le C\|u_{Q,m}\|_2\|b_m\|_2\to0\).
For its total true volume k-th moment, k<=4, the inequality
\((\sum_{i=1}^r\nu_i)^k\le r^{k-1}\sum_i\nu_i^k\)
and the exact marked path product let us replace one nonvacuum transition by the actual \(D_m^{[k]}\). For r>=2 its summed contribution is bounded by
\[
 r^k\|u_{Q,m}\|_2\|b_m\|_2
             \|D_m^{[k]}\|\|D_m\|^{r-2}.
\]
For r=1 it is exactly zero. The sum over all r is uniformly controlled by a polynomial-length geometric series and the genuine fixed-reference marked norm bound. Thus \(L_m^{[k]}\to0\) for k<=4. The actual suffix satisfies the identical estimate by true symmetric transfer and volume insertion. The empty fragment weight is exactly the vacuum leaf component \(\tilde u_m(0)=1\), with zero volume moments. 
These are unnormalized positive fragment weight bounds, with no assumption about the distribution of a last return time under the full finite coefficient. In the unique first/last-vacuum decomposition, all actual path weights and mark probabilities factor across these three contiguous pieces by the original matrix contraction; the true middle is a vacuum-to-vacuum bridge of length <=n_m, whose fourth moment is bounded as in the previous section. For their accumulated physical volume use \((a+b+c)^4\le27(a^4+b^4+c^4)\), with actual nonnegative fragment volumes. Summing over all allowed prefix/suffix lengths and using the unrestricted upper bounds above shows the total unnormalized fourth moment of paths with at least one nonempty fragment tends to zero (one fragment's weight or its actual fourth moment tends to zero, the other and the middle are bounded). The same statement follows for lower moments. For the paths with both endpoints vacuum, this is exactly the genuine middle contribution already uniformly bounded. We do not normalize prefixes as independent probability preparations; the argument is on their true original positive weights and the exact physical mark transfer.

The remaining actual paths never visit a vacuum cut; their total weight is \(\langle u_{Q,m},D_m^{n_m} u_{Q,m}\rangle\). The fourth-power inequality along n_m transitions and the actual marked matrix bound give
\[
 {\rm fourth\ moment\ weight}\le
 n_m^4\,\|u_{Q,m}\|_2^2\,\|D_m^{[4]}\|\,
            \|D_m\|^{\,n_m-1}.
\]
This tends to zero, even at exponentially growing n_m, because \(\|D_m\|\le1/2\) eventually and \(\|u_{Q,m}\|_2\to0\). All actual side/base/invariant labels and quantum volume spectra are included in these exact matrix products. Combining the cases yields a uniform bound on the **full original unnormalized** finite-path fourth moment, and in fact the contributions with nonvacuum exterior endpoints (internal cut states coupled to the true end leaves) are negligible for moments through order four. Its normalization \(\langle\tilde u_m,T_m^{n_m}\tilde u_m\rangle\to1\) by #354, so the complete normalized true finite comb has uniformly bounded fourth total spatial-volume moment.

## Genuine finite nonzero total-volume mean and variance

The ordinary original cut volume is exactly the sum over the n_m center tetrahedra, with all actual leaves of this cut having zero intrinsic volume. The complete normalized finite law has the compound-Poisson weak limit already proved in #354:
\[
 V_{{\rm cut},n_m,m}\ \Longrightarrow\ Y=\sum_{i=1}^{\mathcal N_\lambda} J_i ,
 \quad\mathcal N_\lambda\sim{\rm Poisson}(\lambda),\quad J_i\sim J_* .
\]
Together with the new genuine uniform fourth-moment estimate this gives uniform integrability of the actual first and second total-volume powers. Therefore their true finite-law expectations converge to those of Y, and
\[
  \lim_m {\bf E} V_{{\rm cut},n_m,m}
       =\lambda\,{\bf E}J_*>0,\qquad
  \lim_m {\rm Var}(V_{{\rm cut},n_m,m})
       =\lambda\,{\bf E}J_*^2>0 .
\]
Both are finite since J_* has finite support of true nonzero physical volume outcomes, with no scale change of G or gamma. The Poisson variance formula here uses the independent excursion limit, not an independence assumption on native center tetrahedra. The actual endpoint weights and events are all accounted for in the uniform integrability proof; the result is stronger than weak convergence alone, and strengthens the constructive finite total spatial-volume quantum limit as requested.

The actual sparse geometry has finite volume excitations in a growing number of genuine physical inner-edge stars; local smooth shape-regular 4D metric/spacetime, global EPRL continuum and proper-time evolution remain separate unresolved goals. This moment completion neither modifies original spin-foam weights nor inserts damping into inner sums. Lean EPRLCombRareVolumeMoments verifies the actual sixth-power reference budget and exact fourth-power/compound-Poisson variance arithmetic; the genuine boundary-fragment moment estimates are the above analytic consequence of the established positive complete original transfer and actual physical marks.
