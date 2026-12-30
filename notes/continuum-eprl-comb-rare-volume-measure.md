[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The entire actual cut volume measure has a finite random-measure limit, not only its total volume

CP16 continuum #356. Strengthen #354–355's finite nonzero physical total-volume distribution and convergent moments to a spatially indexed random-measure limit of the genuine complete original comb cut in the same rare-volume double scaling. The measured volumes of all actual center tetrahedra (and zero-volume leaves) yield a positive finite physical-volume measure on the normalized center-order coordinate. Its limit is a marked compound-Poisson random measure; every actual spatial window in this coordinate has independently computable finite volume moments and explicit overlap covariance. This is constructive statistical coarse geometry at fixed Planck units, not a shape-regular smooth four-dimensional random metric or a claim that this combinatorial ordering is measured proper distance.

## Actual quantum volume spectral measure along the native cut

Retain exactly the genuine original normalized finite comb law with m rim vertices, n_m actual degree-three centers, both actual terminating leaves, and all original physical area/spin and normalized Gauss tensor sums. As #342 proves, the spatial tetrahedral cut D*V contains one genuine center tetra t_a*V for each ordered base center a=1,...,n_m, and all other actual tetrahedra are two-leg leaves of identically zero intrinsic volume. Their simultaneous intrinsic volume outcomes \(\nu_{m,a}\ge0\) arise from the true complete positive original spectral insertion law, not from an assumed classical shape. Define an actual measured finite positive volume measure
\[
 \Xi_m=\sum_{a=1}^{n_m}\nu_{m,a}\,\delta_{a/n_m}
\]
on [0,1]. Positions are the genuine ordering of different actual center simplices, normalized by their number; this keeps track of spatial localization along the physical cut without assigning a metric distance to that coordinate. Its total mass is precisely the true full intrinsic cut volume. The scaling is exactly \(n_m s_m\to\lambda>0\), with s_m the actual vacuum-return volume-success probability of the original positive transfer from #354. Both G and the selected sufficiently small positive gamma stay fixed. Every finite complex has its original complete absolutely convergent unmeasured amplitude.

## Deterministic excursion-order random measure

First use the genuine vacuum-start Markov mark law of #354 and its iid complete vacuum-return excursions indexed i. Their total intrinsic volume outcomes X_{m,i} have actual success probability s_m; conditioned on success their genuine physical total-volume distribution J_m tends in total variation to the finite positive-mark law J_* selected by the maximal **actual** normalized transfer spectral atoms. Define
\[
 \widehat\Xi_m=\sum_{i=1}^{n_m}X_{m,i}\,\delta_{i/n_m}.
\]
This intermediate measure uses only the true iid return excursions, not an auxiliary independently generated physical spin field. For any nonnegative continuous test function f on [0,1], independence of completed true returns gives the exact Laplace functional
\[
 \mathbf E\exp\{-\langle f,\widehat\Xi_m\rangle\}
 =\prod_{i=1}^{n_m}
   \left[1-s_m+s_m\int e^{-f(i/n_m)v}\,dJ_m(v)\right].
\]
Since s_m→0 and n_m s_m→lambda, the sum of uniform logarithm remainders O(n_m s_m²) tends to zero. Total variation convergence of J_m gives uniform convergence of the indicated expectation for all bounded nonnegative f values (the integrands are bounded by one). For the finite limiting mark distribution J_* the resulting functions of x are continuous. Riemann summation therefore gives
\[
 \mathbf E e^{-\langle f,\widehat\Xi_m\rangle}
 \longrightarrow
 \exp\left\{\lambda\int_0^1\left[
                  \int e^{-f(x)v}\,dJ_*(v)-1\right]dx\right\}.
\]
This is exactly the Laplace functional of
\[
 \Xi_*=\sum_{i=1}^{\mathcal N_\lambda} J_i\,\delta_{U_i},
 \qquad \mathcal N_\lambda\sim{\rm Poisson}(\lambda),\quad
 U_i\sim{\rm Uniform}[0,1],\quad J_i\sim J_* ,
\]
with the positions and marks independent given the count. The Poisson structure is derived from the original success probabilities and true independent returns, not inserted into the spin-foam weights. One may also retain as each successful return's mark its full finite physical spin-label/volume-outcome sequence: the maximal spectral atoms of #354 induce a finite distribution of these actually observable paths under their natural projection that forgets any auxiliary transfer-eigenvector decomposition. The positional Poisson proof is the same for every bounded continuous test on positions and those finite physical path marks.

## Replace the excursion order by genuine actual spatial center positions

It remains to show that \(\widehat\Xi_m\) is not merely an excursion-time proxy. Let ell_i>=1 be the actual return lengths measured in center transitions, and tau_i=sum_{h<=i}ell_h. Genuine center indices occupied by excursion i lie between tau_(i-1)+1 and tau_i. As in #354 the mean excess length e_m=E(ell−1) tends to zero. Markov's inequality gives
\[
 {1\over n_m}\sum_{i=1}^{n_m}(\ell_i-1)\to0
 \quad\text{in probability}.
\]
For every actual center a of the ith completed excursion, \(0\le a-i\le\sum_{h<=i}(\ell_h-1)\). Thus the normalized actual position a/n_m and the normalized excursion index i/n_m differ by a quantity going uniformly to zero in probability on these returns. Within one excursion its multiple positive volume marks may be at different actual center positions; the common excursion mark in \(\widehat\Xi_m\) combines their **actual** volumes. For every continuous f, replacing all of their f(a/n_m) factors by f(i/n_m) changes the volume-weighted sum in absolute value by at most its uniform continuity modulus at the displayed maximum displacement times \(\sum_{i=1}^{n_m}X_{m,i}\). The latter is tight (indeed has the true uniform fourth moment from #355), so this error tends to zero in probability. This argument does not require a uniformly short length conditional on success; the entire true nonnegative excess bound controls all marked paths together.

The number of complete actual excursions in the first n_m physical center transitions differs from n_m by o_probability(n_m), as #354 proves. More precisely with probability tending one it lies between (1−delta_m)n_m and n_m for a deterministic delta_m→0. The omitted excursions and any final partial actual excursion lie in the terminal deterministic list of at most delta_m n_m+2 excursion indices. The probability that any of these is volume-successful is bounded by (delta_m n_m+2)s_m→0. Therefore those incomplete or omitted excursions contribute **exactly zero** volume except on a vanishing-probability event. The true physical-center measure of the vacuum-start n_m-transition chain consequently differs from \(\widehat\Xi_m\) by a term tending to zero against every bounded continuous spatial test function, with actual cut positions retained.

## Full original finite boundary coefficient, not a vacuum Markov ansatz

The true normalized finite comb uses its actual terminating leaf vectors \(\tilde u_m\), not vacuum endpoint projectors. The event-uniform total-variation comparison of #354 between this **complete original coefficient** and the true vacuum-start chain over n_m transitions applies to the entire measured center history, including positions and spectral intrinsic volumes; it is not just a comparison of the total-volume event. Thus every bounded Laplace functional of the above true physical-center measure has the same limit. The stronger finite-boundary unbounded fourth-moment control of #355 applies to its exact total mass, so its moments and spatially bounded weighted moments are uniformly integrable.

On the compact base interval [0,1], the set of finite positive measures with bounded total mass is weakly relatively compact. Tightness of the true total mass therefore gives tightness of the probability laws of \(\Xi_m\) in the weak finite-measure topology. The Laplace functionals for all nonnegative continuous f determine a unique probability law there. Hence the actual original finite-graph measure converges weakly in distribution:
\[
 \Xi_m\ \Longrightarrow\ \Xi_* .
\]
This is an actual finite random physical-volume measure limit on the chosen normalized cut ordering. The limit has finitely many positive-volume atoms almost surely (zero atoms with probability e^-lambda); its positive marks have the exact finite true spectral-atom path distribution J_*, measured in fixed physical Planck volume units. It is not a smooth volume density, and the iid uniform limiting coordinates arise from the rare-excursion counting and size scaling rather than assumed continuum translational invariance.

## Explicit physical window moments and independent increments

Let I,J be interval windows (or finite unions thereof) with boundaries of zero Lebesgue measure in the normalized genuine center ordering. The limiting Poisson positions are continuously uniform and almost surely avoid these boundaries, so the volume masses converge jointly in distribution. The true finite-law uniform fourth moment bound (each such volume ≤ the actual total nonnegative volume) also gives uniform integrability of their first moments and products. Therefore the actual finite cut observables converge in mean and covariance:
\[
 \lim_m {\bf E}\,\Xi_m(I)=\lambda |I|\,{\bf E}J_*,
 \qquad
 \lim_m\operatorname{Cov}(\Xi_m(I),\Xi_m(J))
       =\lambda|I\cap J|\,{\bf E}J_*^2 .
\]
The covariance identity follows by separating the shared actual single-point contribution from the distinct-point term of the compound Poisson law; the latter exactly cancels the product of the means. In particular every positive-length window has strictly positive finite limiting physical volume expectation and variance, and disjoint windows have independent limiting volume distributions by independent increments of the marked Poisson measure (not independence of the original neighboring spin-foam vertices at finite n,m). Total-volume moments are recovered with I=J=[0,1], consistently with #355. The same argument for bounded continuous real weights f,g gives covariance \(\lambda \int f g\,dx\,{\bf E}J_*^2\) and mean \(\lambda\int f\,dx\,{\bf E}J_*\).

These explicit window correlations are physical predictions for simultaneous commuting intrinsic volume readouts of different genuine native cut tetrahedra in this controlled rare-excitation scaling. The geometric singularity of the limiting positive measure is deliberate and stated: almost all cut centers carry zero volume in the chosen scale, and the finite positive marks do not produce a smooth noncollapsed spacetime. The normalized spatial order coordinate is not a derived proper-distance coordinate; no continuum metric, graviton Green function in physical time or dominant unrestricted quantum state is inferred. This extends the finite total physical volume result of #354–355 to an actual random-measure/statistical localization statement, with original fixed Planck units and full unmeasured spin-foam weights unchanged.

Lean EPRLCombRareVolumeMeasure certifies the actual center-index displacement budget and exact shared-window covariance/moment algebra. The Poisson Laplace-functional convergence, genuine physical center localization and finite-boundary transfer use the complete original marked excursion and uniform moment results already proved above.
