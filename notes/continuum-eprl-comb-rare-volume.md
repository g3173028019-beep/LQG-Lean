[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A genuine finite nonzero total spatial-cut volume distribution at fixed Planck scale from the original complete comb amplitudes

CP16 continuum #354. The previous fixed-rim comb LLN and joint CLT have growing extensive volume. Here establish a different controlled double thermodynamic scaling **without changing fixed G, real gamma, original face weights, original normalized invariant sums or physical zero-exterior boundary coefficient**. Increase the actual rim length m, for which the normalized local original transfer has a strict nonvacuum spectral suppression. Simultaneously grow the number of distinct actual comb-center inner edge stars to the reciprocal of the *true original probability of a nonzero-volume return excursion*. The full normalized finite original spatial-cut volume distribution converges to a finite nonzero compound-Poisson law with explicitly defined finite true physical mark support. No interior spins or volume are measured to define the state, no stochastic noise/Poisson counts are imposed, and no n-dependent Planck scale is introduced. This is a genuine finite-total-volume distribution limit of an actual quantum cut observable, though its geometry is a sparse collection of nonzero-volume excitations, not a shape-regular smooth fixed-volume four-dimensional continuum or proper-time dynamics.

## Uniform strict actual spectral gap of a nontrivial local label tuple

Use exactly the zero-exterior original disk-join lower structure and normalized center kernels of #340/#346:
\[
 K_t(p,j)=\left(\prod_{d\sim t}d_{j_d}^{1/2}\right)V_t(p,j).
\]
All q<=3 true diagonal-rim bivalent tensors are unique in this sector and their normalized d_j^-1/2 factors cancel the displayed original face halves. After that cancellation the active endpoint operator on the actual Gauss space is a tensor product of the compressed projected transfer along the actual direct base p link and those along the actual two-link paths (one for every incident diagonal j). Each such path is a product of two true projected transfer matrices, with the consistent physical dual pairing; the other actual links are all the truly trivial spherical phi factors. For normalized endpoint invariant vectors, the absolute matrix-element bound (uniform over the vectors) is the product of these operator norms. The sharp original projected op envelope #324 is phi on each actual link, and strictly uniformly smaller on nonzero spins at any fixed rapidity-separated positive region of the real Lorentz domain. Thus
\[
 \|K_t(p,j)\|_{\rm op}\le A_0,
\]
where A0 is the single original all-trivial K5 vertex integral, and for **every nonzero physical label tuple**
\[
 \|K_t(p,j)\|_{\rm op}\le \theta A_0,\qquad 0<\theta<1
\]
with the same strictly uniform theta (the integrated true nontrivial-link gap from #324). Indeed the whole genuine middle/endpoint domain is integrated; any nonzero actual active edge supplies that uniform strict factor on a fixed positive-measure rapidity region, all other ten-link envelope factors identical. Relabeling the chosen edge leaves the standard K5 envelope integration unchanged. This works also at q=3 with five true interior tensor nodes: endpoint op norms and the bivalent identity removal took no exterior kernel approximation. It does not introduce an unphysical face normalization: K_t includes precisely the already established split halves of the original diagonal face weights. All other base face dimensions stay as actual p-face weights. At all zero labels the true Gauss space is one-dimensional and K_t=A0; the normalized matrices \(K_t/A_0\) at all labels are positive semidefinite by #340.

Fix the same strictly positive physical G and one fixed small positive real gamma for the finite half-spin nonzero volume witnesses. No parameter gamma approaches zero. For each integer m>=12 let
\[
 \tilde u_m(l)=d_l t_l^m,\qquad
 \tilde C_m(j,k,l)=\sum_p d_p\operatorname{tr}(K_3(p;j,k,l)/A_0)^m,
\]
where \(t_l\) is the genuine normalized leaf scalar \(K_1(l,l)/A_0\). The leaf's true p=l is forced by its normalized invariant. The physical original comb transfer normalized by the common vacuum factor is
\[
 \tilde B_m(j,k)=\sum_l \tilde u_m(l)\tilde C_m(j,k,l).
\]
This is exactly \(B_m/A_0^{2m}\), with end leaves \(u_m/A_0^m\), so the complete normalized probabilities of the original finite comb are unchanged. Tildes distinguish only this convenient common scalar normalization, not changes in physical weights.

## True spectral atoms and their uniform finiteness

Diagonalize each finite-dimensional physical positive normalized center matrix:
\(K_3(p;j,k,l)/A_0\, e_\alpha=\lambda_\alpha e_\alpha\),
\(0\le\lambda_\alpha\le1\). Then
\[
 \tilde B_m(j,k)
 = \sum_{l,p,\alpha} d_l d_p
                (t_l\lambda_\alpha(p;j,k,l))^m .
\]
These are actual nonnegative spectral atoms of the original integrated matrix, not invented eigenvalues. Every atom base \(z=t_l\lambda_\alpha\) lies in [0,1]; the all-zero label tuple gives the single z=1 atom of weight one in (j,k)=(0,0). Every other atom has z<=theta by the uniform strict actual gap above, including those with j=k=0 but a nonzero side/base label. For a fixed center volume spectral outcome nu, its mark weight adds exactly the factor \(\langle e_\alpha,\Pi_\nu e_\alpha\rangle\) to that atom, where \(\Pi_\nu\) is the actual intrinsic Gauss volume spectral projection. These factors are nonnegative, independent of m, and sum to one over the finite set of outcomes. This uses the true trace insertion \(\operatorname{tr}(\Pi_\nu K^m)\) and does not assume K commutes with the volume operator.

Choose one fixed sufficiently large integer m0>=12. The #342 absolute marked-entry estimates give
\(\sum_{j,k}\tilde B_{m0}(j,k)<\infty\), and for volume-squared insertion the analogous true marked matrix is also entrywise summable (the max-dimension inverse power at m0>=12 is at least 4). These estimates apply after the harmless fixed common scalar normalization. Hence the sum of *unmarked* weights \(d_l d_p z^{m0}\) over all j,k,l,p,alpha is finite. In particular only finitely many unmarked atoms have z>=b for any b>0: their dimension weights satisfy d_l d_p>=1, and each would contribute at least b^{m0} to that finite sum. For each such unmarked atom the true quantum volume spectral outcomes are a finite set. This fact will prevent the rare-event limit from being carried by arbitrarily large spin labels or unbounded path length merely as artifacts of the m-dependent normalization.

It follows directly, by taking out \(\theta^{m-m0}\) from every nonvacuum atom, that
\[
 \|\tilde B_m-|0\rangle\langle0|\|_{HS}
   \le C\theta^{m-m0},\qquad
 \|\tilde u_m-|0\rangle\|_2\le C\theta^{m-m0}.
\]
The same estimate holds for the entrywise absolute sum of the first matrix. Its positive simple Perron eigenvalue rho_m tends to one from above (the true vacuum entry is at least one), its normalized strictly positive eigenvector psi_m tends in l² to |0>, and its absolute non-Perron spectral radius tends to zero. This is the genuine complete positive comb kernel with both genuine side label and base-spin sums retained; no approximation is used to define the original state.

## True vacuum-return excursions of the original positive physical state

Normalize \(T_m=\tilde B_m/\rho_m\) and form the actual stationary spin transition \(P_m(j,k)=T_m(j,k)\psi_m(k)/\psi_m(j)\). This is the same original Perron-state transformation used in #342, at the corresponding m. Its positive chain is irreducible because the vacuum row is genuinely positive. With respect to the vacuum j=0 and all nonvacuum j>0 write
\[
 T_m=\begin{pmatrix} a_m&b_m^t\\ b_m&D_m\end{pmatrix},
 \quad \|b_m\|_2+\|D_m\|\le C\theta^{m-m0}.
\]
All entries are nonnegative. A *vacuum-return excursion* starts with j=0 and ends at its first subsequent j=0, including the one-step vacuum self-loop. Given the original spine labels, keep their actual independent center mark outcomes from the positive trace law. Starting at vacuum, the consecutive marked return excursions are independent and identically distributed by the true Markov and conditional mark decompositions. A nontrivial excursion with r>=1 nonzero visited spins before returning has length r+1 and total probability \(b_m^t D_m^{r-1}b_m\). The psi ratios telescope to one between its two vacuum endpoints, so this expression and the corresponding marked path weights are exact products of actual normalized transfer entries. The top eigenvector identity gives \(a_m+b_m^t(I-D_m)^{-1}b_m=1\), consistent with first-return normalization. Hence its mean length exceeds one by a number e_m tending to zero, with e_m=O(theta^(2(m−m0))) for large m by summing the geometric tail (a nontrivial excursion probability is O(||b_m||²)). The same bounds show these excursions all return almost surely.

Let its total nonnegative physical volume mark be \(\nu_{\rm exc}\), and let s_m be the actual probability that this total volume is strictly positive. A positive volume-mark transition must have two nonzero spine labels j,k: the intrinsic triple-grasp chosen on legs p,j,k is identically zero whenever one of these two actual spins is zero (independently of all other legs). Therefore both transitions to or from vacuum have zero volume; a successful positive-volume excursion must visit the nonvacuum subspace and contain at least one nonvacuum-to-nonvacuum step. It is not an artificially inserted rare volume excitation.

There is a legitimate finite successful path \(0\to 1/2\to1/2\to0\) of strictly positive weight. In the two endpoint transitions choose the true bivalent/triangle allowed leaf-type witness with side l=0 and p=1/2; the actual active triangle gives nonzero weight. At the central positive-volume transition j=k=l=p=1/2 the genuine center matrix is positive at our fixed gamma, the side leaf weight positive, and the actual volume spectral value is \(v=\kappa_\gamma(3/16)^{1/4}>0\). Its actual original spectral atoms contain strictly positive bases and coefficients. Consequently s_m>0 for every finite m and at least one successful excitation has strictly positive finite spectral base product. Conversely, success requires a nontrivial excursion, so s_m→0.

## Leading true rare excursion atoms and their finite volume distribution

Expand every transition of a successful vacuum-return excursion into its actual spectral atom and mark outcome as above. Call such an entire marked path an atom omega. It has a finite length ell_omega>=3, a positive coefficient c_omega (product of the unmarked transition dimension factors and actual nonzero spectral outcome weights), its total physical volume nu_omega>0, and a base
\[
 \beta_\omega=\prod_{\rm its\ transitions} z_i,\qquad
 0<\beta_\omega\le\theta^{\ell_\omega}<1 .
\]
Every transition in a nontrivial excursion has a nonzero spine endpoint, so none uses the all-zero z=1 atom. Its exact excursion probability from vacuum is \(c_\omega\beta_\omega^m/\rho_m^{\ell_\omega}\). There is at least one such successful atom by the preceding actual half-spin witness.

Choose m0 larger if necessary so that the nonvacuum block of the **unnormalized** \(\tilde B_{m0}\) has norm less than one; this follows from its vacuum convergence. Then the total unnormalized weights at this fixed m0 over every nontrivial excursion are finite, by the ordinary positive sum \(b^t(I-D)^{-1}b\) using the corresponding unnormalized endpoint column and nonvacuum block. Hence 
\(\sum_{\omega\,{\rm successful}}c_\omega\beta_\omega^{m0}<\infty\).
The volume-squared weighted version is also finite: at path length ell, use \((\sum_i\nu_i)^2\le \ell\sum_i\nu_i^2\), replace one internal occurrence by the true volume-squared marked matrix (which is bounded), and bound the other nonvacuum occurrences by its strict norm <1. Both endpoints have zero volume. The resulting polynomial-in-length factor times a geometric series is summable. This uses the original genuine m0 marked moment estimates, not an assumed finite moment of a continuum mark process.

For any fixed threshold b>0, the successful atoms with beta_omega>=b form a finite set: their lengths are uniformly bounded by the strict product bound theta^ell, and each participating unmarked transition atom must itself have z_i>=b (all factors <=1). There are finitely many such unmarked atoms globally from the m0 summability/dimension-weight argument, and each allows finitely many physical volume outcomes. Thus the positive maximum
\[
 \beta_*=\max_{\omega\,{\rm successful}}\beta_\omega\in(0,1)
\]
is attained by a finite nonempty set of actual paths, with no accumulation of other near-maximal bases at that positive value. This is an existence/selection statement from the true convergent spectrum, not a numerical claim of which particular path wins. All original additional large-spin or longer paths have their exact weights included in the following limit.

Since rho_m>=1 tends to one, dominated convergence using the above m0 successful atom sum gives
\[
 s_m/\beta_*^m
 =\sum_{\omega\,{\rm successful}}
 c_\omega(\beta_\omega/\beta_*)^m \rho_m^{-\ell_\omega}
 \longrightarrow s_*=\sum_{\beta_\omega=\beta_*}c_\omega>0 .
\]
The conditional law of the true positive total volume of a successful excursion converges in total variation to the finite distribution on actual maximal atoms, with weights c_omega/s_* (combine equal physical volume values if desired). The same weighted domination gives convergence of its first and second moments, since the true marked squared-weight reference sum was finite. Denote this finite positive-volume law by J_*. It is an actual distribution on finite genuine physical volume outcomes, all strictly positive, not a Gaussian or imposed spike process. All constants use the fixed Planck normalization; beta_* depends only on the fixed original transfer values.

## True double-scale finite-volume distribution on the complete original growing spatial cut

For any prescribed finite lambda>0, choose the number of actual comb spine centers n_m so that \(n_m s_m\to\lambda\), for example floor(lambda/s_m). These are growing actual distinct physical diagonal-edge stars at each m (not repeated independent measurements of the same tetra). The strict beta_* exponent gives n_m growing on its corresponding inverse rare-event scale. The two geometric-size parameters are chosen using a probability of the original amplitude, not by assigning an interior density or rescaling G. Consider first the original positive Markov/mark law started at vacuum. The first n_m **complete return excursions** are genuinely independent and identically distributed. Their total volume characteristic function is
\[
 \left(1-s_m+s_m\int e^{izv}\,dJ_m(v)\right)^{n_m}
 \longrightarrow
 \exp\!\left(\lambda\left[\int e^{izv}\,dJ_*(v)-1\right]\right),
\]
where J_m is the genuine conditional successful excursion law. This is the standard exact rare-event limit of our original excursion distributions.

We must use n_m actual center transitions rather than n_m abstract excursions. Let K_m be the number of complete excursions by that physical center count. Each length is at least one, and its mean excess is e_m→0 as proved above. Hence K_m<=n_m and with probability tending one K_m≥floor((1−delta_m)n_m) for some delta_m→0 (e.g. sqrt(e_m), adjusting to cover rounding), by the ordinary nonnegative excess-length Markov bound on the first floor((1−delta_m)n_m) excursions. The missing complete excursions and any final partial excursion then lie among the deterministic excursion indices from floor((1−delta_m)n_m)+1 through n_m+1. The probability that any of them is a successful positive-volume excursion is at most (delta_m n_m+2)s_m→0, regardless of correlation between a return length and success within that excursion. On its complement the partial and omitted excursions contribute exactly zero volume. Therefore the same compound-Poisson distribution limit holds for the actual n_m center-transition accumulated volume, starting at vacuum.

Finally transfer to the exact **complete original finite comb coefficient with its own terminating leaves**, not a vacuum-conditioned Markov ansatz. For any event in its actual marked center history let T_m^{(event,n)} denote the nonnegative matrix of total event path weights in n spine steps using the normalized true transition-weight kernel T_m (including mark sums). It is entrywise dominated by T_m^n, hence has operator norm at most one by positive kernel domination and \(\|T_m^n\|\le1\). The unnormalized true finite event weight is
\(\langle\tilde u_m,T_m^{(event,n)}\tilde u_m\rangle\).
Replacing \(\tilde u_m\) at both ends by the vacuum basis vector changes it by at most
\[
 \|\tilde u_m-|0\rangle\|_2(\|\tilde u_m\|_2+1)\to0
\]
uniformly in the event and in n. Its total normalization has the same comparison. Between vacuum endpoints the positive path weights are precisely those of the genuine Markov chain started at vacuum conditioned on vacuum return at step n, since the true eigenvector ratios telescope. At n=n_m, and indeed uniformly for n>=1,
\[
 P_m^n(0,0)=\langle0,T_m^n0\rangle\longrightarrow1
\]
by the exact top eigenprojection and the absolute non-Perron spectral radius tending to zero (psi_m(0)^2→1). Conditioning on this final vacuum event changes the law by vanishing total variation. It follows that the **original complete normalized finite comb law**, with both original natural terminal leaf factors and every true interior spin, has the same distributional limit without any imposed vacuum cut measurement. All label constraints used above are actual normalized SU(2) tensors.

The true total intrinsic spatial-cut volume of this finite geometry is exactly the sum of its n_m center marks, since every actual side/end tetrahedron has only two potentially nonzero flux legs and zero intrinsic volume. Hence under the complete original normalized zero-exterior coefficient at the chosen (n_m,m) sequence,
\[
 V_{{\rm cut},n_m,m}\ \Longrightarrow\
        \sum_{i=1}^{\mathcal N_\lambda} J_i,\qquad
 \mathcal N_\lambda\sim{\rm Poisson}(\lambda),
 \quad J_i\ {\rm i.i.d.}\sim J_* .
\]
The limiting actual total measured spatial volume distribution has finite support per jump, a finite strictly positive mean and variance, probability \(1-e^{-\lambda}\) of being strictly positive, and nonzero size in fixed physical Planck volume units. The claim here is this distributional limit; although the reference excursion moments are controlled, no unproved convergence of all finite-boundary unbounded moments is inferred merely from total-variation comparison for bounded events. This is a controlled sparse finite-total-volume statistical limit from genuine original unmeasured amplitudes, at fixed positive G and gamma, with both actual graph directions growing. It is not the sought shape-regular smooth continuum of a fixed noncollapsed four-volume region: typical local tetrahedra are in vacuum in this scaling and the nonzero volume appears in isolated finite-excursion clusters. It does not provide smooth metric recovery, proper-time propagation or quantum amplitudes for arbitrary boundary states. It demonstrates a concrete original finite-physical-volume distribution mechanism rather than a parameter-scaled Planck law or imposed internal volume measure.

Lean EPRLCombRareVolume certifies the exact nonnegative excursion spectral-product bound, the genuine nonzero-volume native half-spin path witness and strict summable reference moment budget. The original sharp projected op norm gap, all-spin complete positive amplitude, compact spectral atoms, genuine Markov excursion decomposition and conditioned-boundary comparison are the analytic arguments and earlier proofs identified above.
