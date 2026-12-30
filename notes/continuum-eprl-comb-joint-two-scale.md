[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Joint original two-scale coarse geometry: Gaussian area background and independent finite-volume clusters

CP16 continuum #358. The strict distinction between the genuine area and volume excitation scales of #357 need not leave the finite-volume interface with only an unspecified divergent area. In the actual original finite-volume scaling \(n_m s_m\to\lambda_V\), center the genuine total physical area by its exact return-reward rate and use its ordinary fluctuation scale \(\sqrt{n_m r_m}\). Its centered area fluctuations converge to a nondegenerate Gaussian, jointly and independently in the limit with the genuine finite-volume compound-Poisson excitations. This is a quantitative two-scale statistical description of the original full physical cut, with fixed positive G,gamma. Independence is a **limit theorem for the measured coarse observables**, not an assumption of independence of original vertex/shape/volume data. Centering a spatial observable does not change any original amplitude or claim restoration of a finite smooth absolute area geometry.

## Genuine two rates and their common original excursion law

Use exactly #354–357's complete original positive zero-exterior comb amplitudes at m actual rim vertices and n_m genuine different center tetrahedra. The ordinary fixed-Planck geometric readout at each center consists of the actual area mark
\[
 H_{\rm area}=\tfrac12(a_j+a_k)+a_l+a_p
\]
and its true local intrinsic volume spectral mark nu, with precisely the same original constituent labels and quantum Gauss tensor density. Full true diagonal, side/base and intertwiner resolutions are already summed. The **same** vacuum-return excursion from the original Perron-transformed physical chain therefore has a joint triple \((L_m,X_m,Y_m)\): true number of center transitions in the return, its total true H_area, and its total nonnegative actual volume. The complete successive returns from vacuum are iid for this genuine joint law, not two unrelated renewal descriptions.

Let r_m=Pr(X_m>0), s_m=Pr(Y_m>0). Any volume-success return is area-successful, as its actual volume requires nonzero real spin labels. The preceding original spectral atom discrimination shows \(s_m/r_m\to0\) exponentially; r_m→0, s_m→0. In the chosen finite-volume scaling \(n_m s_m\to\lambda_V>0\), one has \(n_m r_m\to\infty\). The conditional area-success mark \(I_m\) tends to the finite positive physical spectral-path area law I_* of #357, and the conditional volume-success mark tends to J_* of #354.

The same finite reference m0>=16 spectral-atom proof also gives joint conditional moments of genuine return lengths and area/volume rewards needed here. On each success condition the actual maximal spectral base is attained by a finite number of true finite paths. The reference per-length sum with an extra fixed polynomial in L_m is summable, because the nonvacuum block has norm strictly smaller than one. For area/volume moments through fourth power use the genuine marked-entry max-spin exponent plus the ordinary path inequality \((\sum_{i=1}^{L}\nu_i)^4\le L^3\sum_i\nu_i^4\) (or the corresponding area inequality). Dominate by the summable reference marked transfer with at most one such insertion and a polynomial length factor, exactly as in #355. Thus on the area-success condition the first four length and area moments are uniformly bounded and converge to those on its finite maximal-path distribution. On the volume-success condition the length, area and volume first moments (and required higher bounded orders) are uniformly bounded by the same reference argument with its success base beta_V. This does not ask the joint rewards to be independent. It just uses actual original spectral atom selection for the genuine two different success events.

If \(L_m>1\) then a nonzero spine label was visited, so necessarily \(X_m>0\). Therefore every unconditional moment of \(L_m-1\) through fourth is O(r_m). Put
\[
 \ell_m=\mathbf E L_m=1+O(r_m),\quad
 a_m=\mathbf E X_m=r_m(\mathbf E I_*+o(1)),\quad
 R_m=a_m/\ell_m .
\]
R_m is the exact original area renewal-reward rate per actual center transition. It is not the mean reward per excursion incorrectly treated as an area density. It also equals the genuine stationary expected mark on one center by the return-cycle occupation identity (sum of actual stationary visits/regenerative rewards between consecutive vacuum returns). In particular \(R_m=O(r_m)\) and \(n_m R_m\to\infty\). Centering by this exact rate on the physical number of centers is necessary because the total expected excursion-length corrections at the much larger n_m need not be small on the Gaussian scale.

## True iid-return array: asymptotically independent centered area and positive volume marks

Define the actual centered return reward \(U_m=X_m-R_m L_m\). By the exact definition \(E U_m=0\). Since \(E X_m^2/r_m\to E I_*^2>0\) and \(\operatorname{Var}(L_m)=O(r_m)\), the corrections due to the centered return length do not affect the leading variance:
\[
 \mathbf E U_m^2/r_m\longrightarrow E I_*^2 .
\]
For example \(\operatorname{Var} U=\operatorname{Var}X+R_m^2\operatorname{Var}L-2R_m\operatorname{Cov}(X,L)\); the cross covariance is bounded by O(r_m) by Cauchy--Schwarz, and R_m=O(r_m). The higher moment bounds give \(E|U_m|^3=O(r_m)\) and \(E U_m^4=O(r_m)\): \(E X_m^k=O(r_m)\), \(E L_m^k=O(1)\), and \(R_m^k=O(r_m^k)\). These are properties of the complete original return probabilities.

Consider one genuine iid return's joint characteristic factor at real t,z:
\[
 \mathbf E\exp\{itU_m/\sqrt{n_m r_m}+izY_m\}.
\]
Its area-only part has expansion \(1-t^2 E I_*^2/(2 n_m)+o(1/n_m)\) by the centered second moment and the third-order Taylor remainder \(O(n_m E|U_m|^3/(n_m r_m)^{3/2})=O((n_m r_m)^{-1/2})\to0\) after multiplication by n_m. For the true volume part, since Y_m=0 outside its rare successful return event,
\[
 \mathbf E(e^{izY_m}-1)
 =s_m(\phi_{J_*}(z)-1+o(1)).
\]
The possible mixed term is exactly
\[
 \mathbf E[(e^{izY_m}-1)
                 (e^{itU_m/\sqrt{n_m r_m}}-1)] .
\]
On the actual volume-success condition its absolute value is bounded by \(2|t|s_m\, E(|U_m|\mid Y_m>0)/\sqrt{n_m r_m}\). The conditional expectation is uniformly bounded by the true joint finite maximal-path/marked reference moments discussed above, because both X and L have finite first moments there and \(R_m=O(r_m)\). Hence after multiplication by n_m the mixed term tends to zero: \(n_m s_m\) bounded, \(n_m r_m\to\infty\). This is the actual asymptotic decorrelation calculation, despite possible strong physical area-volume correlations in each original active return.

The joint characteristic limit for n_m complete independent genuine returns is therefore
\[
 \exp\{-\tfrac12 t^2 E I_*^2\}
 \exp\{\lambda_V(\phi_{J_*}(z)-1)\}.
\]
It is the product of a centered nondegenerate Gaussian (its variance is the **second moment** of the positive area-success mark, reflecting rare count fluctuations, not merely the conditional mark variance) and the genuine positive finite-volume compound-Poisson law. No Gaussian approximation was inserted into any original path weight. The characteristic limit establishes independence only after this disparate-scale normalization.

## True physical center count, random return stopping, and finite original boundary

We need the actual n_m center transitions rather than n_m complete returns. Let K_m be the number of completed vacuum-return excursions in that prefix of the genuine vacuum-start physical chain. Each return length≥1; its mean excess \(E(L-1)=O(r_m)\to0\). Thus \(K_m/n_m\to1\) in probability by the same direct excess-length bound as #354. This alone is insufficient for the centered area, since the difference of average (uncentered) area rewards from a large random number of returns could exceed its fluctuation scale. The exact rate R_m above resolves it.

Because the true centered rewards U_m of distinct iid returns have mean zero and variance O(r_m), their partial sums over a deterministic final list of delta n_m returns obey the ordinary independent centered maximal-variance inequality (Kolmogorov's inequality): the probability of a maximum centered sum exceeding epsilon sqrt(n_m r_m) is O(delta/epsilon²). Choose delta→0 with the probability that \(K_m<(1-\delta)n_m\) also tending to zero. Therefore
\[
 \frac{\sum_{i\le K_m} U_{m,i}
             -\sum_{i\le n_m} U_{m,i}}{\sqrt{n_m r_m}}
       \to0\quad\hbox{in probability}.
\]
The dependence of K_m on return rewards and lengths causes no problem, since this is a deterministic-window maximum bound. For a possible final *partial* genuine excursion, the difference between its physical area reward and R_m times its used length has absolute value at most \(X_{m,i}+R_m L_{m,i}\) for that complete excursion. Across the first n_m+1 true returns the probability that such a maximum exceeds epsilon sqrt(n_m r_m) vanishes by the union bound and fourth moments: the X term contributes O(1/(n_m r_m)), and the R_m L term contributes O(r_m²/n_m). Thus the actual area sum over n_m genuine center transitions, minus exactly \(n_m R_m\), differs in its normalized centered fluctuation from the complete-return sum of U_m by a term tending to zero in probability. Meanwhile the genuine total volume differs from that over the first n_m complete returns only on the same vanishing terminal success event already bounded in #354, because n_m s_m is bounded and the terminal return window is o(n_m). Both comparisons hold jointly.

Finally the original actual finite boundary coefficient uses its genuine leaf vectors, not fixed vacuum endpoints. The event-uniform total-variation comparison of #354 applies to the **entire** marked physical transition path through n_m centers. Its true u_m tends to vacuum and the genuine vacuum-start probability of vacuum return at step n_m tends to one. Therefore the convergence in distribution of these joint centered/rescaled observables transfers to the normalized complete original finite comb coefficient. The ordinary total **unshared** spine area differs from its half-shared center incidence sum by two actual endpoint half-face areas, zero with probability tending to one in this finite-state comparison, so the same Gaussian holds for that actual ordinary area sum combined with the side and center-base contributions. No endpoint-dependent arbitrary normalization enters R_m. We make no new claim of convergence for every unbounded centered moment under this boundary comparison; the original total-volume moment convergence has its separate rigorous proof in #355.

In summary, with \({\cal A}_m\) the measured ordinary area sum just described and \(V_{{\rm cut},n_m,m}\) the complete true total intrinsic cut-volume outcome (leaves zero), the genuine original finite normalized law obeys
\[
 \left({{\cal A}_m-n_mR_m\over\sqrt{n_mr_m}},
               V_{{\rm cut},n_m,m}\right)
 \Longrightarrow
 \left(G_A,\ \sum_{i=1}^{\mathcal N_{\lambda_V}}J_i\right),
 \quad
 G_A\sim {\cal N}(0,E I_*^2),
\]
where the two limiting quantities are independent and the volume marks have the true finite positive law J_* of #354. The absolute area background itself diverges (as #357 established); it is not an ordinary finite jointly smooth cut geometry. Centering and scaling here describe a measurable fluctuation observable, not a renormalization of the EPRL action, face weights or inner spin sums. This gives a precise original coarse stochastic relation between widespread area excitations and sparse genuine physical volume clusters on the same fixed-Planck geometry. Their limiting decoupling is a derived asymptotic physical statement, not a claim of finite-scale independence or proof of continuum gravity.

Lean EPRLCombJointTwoScale verifies the genuine reward centering, adjacent-return additivity and small mixed factor arithmetic of the joint proof. The actual conditional marked spectral atoms, original iid-return decomposition, maximal centered-sum estimate and complete finite-boundary comparison are the detailed analytic arguments above, on the unchanged native unmeasured original amplitude.
