[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Stronger actual K5 angular cap, all-spin absolute tail and true reflected radial moments

A sharper whole-real-Lorentz angular-volume bound is available for the genuine K5 projected vertex graph. It replaces the old equal-five-star cap Holder exponent 2/5 by an exponent arbitrarily close to one, without restricting any active or inactive node radius. It yields a stronger unequal-spin maximum gain and a stronger actual min/slack K4 estimate. Combining these with the same real spin-layer rank argument, explicitly replayed on all 51,810,304 finite native patterns, improves the **entire** original refined nineteen-spin absolute tail to (K^{-1/2500}) uniformly up to a polynomial in the physical exterior labels. The same estimate strengthens real-Immirzi continuity and the positive reflected zero-cut radial moment bounds. This is an improvement of the actual unmarked amplitude estimates, not a dominance or renormalization claim.

## A true cap-leaf K5 tree decomposition that preserves noncompact integrability

Write (W(x)=prod_{0≤i<j≤4}phi(R_{ij})) on the actual five H³ nodes, one ordinary group gauge fixed. Consider a cap constraint on one actual variable endpoint b's direction around another center c, with cap center determined by any of the other fixed nodes. Relabel these two as b=0,c=2 and let a node other than b be the fixed group gauge (allowed by the actual common Lorentz covariance). Use the genuine five-vertex spanning path
 T1 = {02,23,34,14}
 (0 is truly a leaf adjacent to the cap center 2). The six complementary K5 edges split as a double cover by three other genuine spanning trees:
 T2={01,12,03,04},
 T3={01,13,24,04},
 T4={12,03,13,24}.
Every complement edge occurs exactly twice; no T1 edge is in those three. This exact finite decomposition is checked in Lean. Let alpha lie strictly in (1/4,1/2), set weights alpha on T1 and (1−alpha)/3 on each other tree. Put on T1 edges radial power 1/alpha and on each other tree edge power 3/[2(1−alpha)]. The geometric weighted product of these four tree weights is **exactly W**. Both edge powers are strictly greater than 2, so each true H³ tree integral is finite by leaf integrations and the actual phi exponential decay. Place the cap indicator in T1's Holder factor. At fixed all other nodes the cap variable is an actual leaf of T1, so its angular integration gives its spherical area O(theta²) regardless of where the cap center is determined (all other nodes remain fixed), and the ordinary radial integral is unchanged. Continue ordinary leaf integrations on that tree. Holder now gives
 integral W 1_(cap) ≤ C_alpha theta^(2alpha) .
This is uniform in all remaining geometric configurations on the uncut Lorentz domain in the sense of the full weighted integral (the cap may depend on all fixed other nodes), not a local compact angular estimate. Alpha→1/2 recovers an exponent arbitrarily close to one; we use alpha=49/100 for the explicit all-spin improvement. This does not require star-centered cap reference directions to be fixed external directions.

## Improved true unequal-spin max H gain

In the previously audited arbitrary-hierarchy vertex proof, select the largest leg at each of the four actual internal tetrahedral nodes for its weighted marginal; their singularity support is a pseudoforest, as before. The integrability exponent can be taken p_J=29/20, larger than the previous 4/3: a doubled reciprocal link has contracted distance power 2p_J=2.9<3, and a length-k cycle split into its k spanning paths has edge power p_J k/(k−1)≤2.175<3. All attached trees integrate by leaves on the ordinary product cells. Thus integral W J^p_J is uniformly finite. Combining by Holder with a bare W angular/small-relative-volume estimate retains 1−1/p_J=9/29 of its gain.

The real generic seven-band selection and actual top-leg closure proof are unchanged: the top gap is g=1/28 and its lower exponent a−g≥3/4, physical lower-spin labels and the normalized outer leg obey the already uniform polynomial-B threshold of exterior-uniform-pointwise. Choose the small Cartan top-link threshold H^(-eps) with eps=11/5000. If some top-link distance is below it, the bare relative Haar volume gains H^(-3 eps) and the above pseudoforest Holder retains 3 eps (9/29)>1/500. All genuine nested lower-link singularities remain under the actual selected pseudoforest, not assumed separated.

Otherwise every top link has radius≥H^(-eps). Their actual beta defect tail cutoff is O(H^(2eps) log H), and the top-closure spectral moment estimate still works since 1/2+eps<3/4. At a genuine top-active node the resulting directional top cap still has width O(H^-g). The stronger actual K5 leaf-cap bound gains 2 alpha g=0.98/28. Retaining 9/29 against the remaining pseudoforest and paying at most 4 eps for the four real top-active marginal factors leaves
 2 alpha g*(9/29)−4 eps >1/500 .
The previously justified arbitrary fixed moment orders handle the tails with polynomial costs since no local spin exceeds H. The small fixed numerical strict margins suffice (polylogs retained if needed). Consequently, for every true arbitrary hierarchy local vertex, the original bound improves to
  |A_v| ≤ C(1+B)^P (1+log H_v)^C prod_t H_t^(-1/2) H_v^(-1/500).
 Gamma-uniformity and exterior-polynomial threshold treatment are unchanged from exterior-uniform-pointwise. In particular this is still the actual contracted vertex, not a new spin weight.

## Sharper full unequal-spin K4 min/slack gain

Keep tau=1/1000 in the exact unequal-spin adaptive Gauss proof, with k=1/4−tau/4=.24975, but for the true closure-failure cap choose kappa=1/2000 instead of 1/100. All its moment arguments admit any fixed positive kappa by choosing sufficiently high fixed moment/tail orders and absorbing the fixed log M factor with a slightly smaller internal initial exponent. The polynomial threshold M≥C(1+B)^10000 still makes every outer-spin contribution uniformly small (B≤M^.0001, below the selected moment scales). The weighted Gauss slack factor with M^(tau/4) and exact largest-leg normalization is unchanged. We check the improved target (M^{-99/500}prod_t (D'_t)^{-1/4}) beyond the base product H_t^-1/2. As before it suffices to compare all a_t=1, since every used adaptive term minus its intended quarter is nonincreasing in a_t and omitted terms are no worse when a_t decreases.

* Deep Cartan scale b≥2/5: true tree minus marginal gain ≥3b≥1.2, more than 1.198. Infinite deeper relative distance shells are still genuine volume controlled.
* Bounded two short pairs: the true non-parent cap relative-ball gain is now max(0,1−2kappa−2(b+c−a)). When positive the tree-plus-cap baseline is .999+b+c+a. With s=b+c+a, sum of adaptive terms is at least max(0,1−tau−5s). Its minimum total is .999+(1−tau)/5=1.1988>1.198. If the cap term is zero, b+c−a≥.4995 and the tree alone gains at least 1.4985+2a.
* Bounded triple with closest pair: the same genuine leaf geometry gives .999−2b, and the previous convex minimum becomes .999+(6/7)k>1.198.
* Four separated singleton nodes: use the actual top-direction leaf cap of width O(M^(-1/2+kappa)); even paying the full four adaptive tau/4 losses, its true .98 cap exponent gives extra .98*(1/2−kappa)−tau>.198.
* Proper components one short pair and two singletons: the exact magnetic-orbit plus adaptive case, unchanged, has min 1+(4/5)k−tau/2=1.1993>1.198. This does not depend on improving the radius assumption for a possibly low short leg.
* Proper triple plus singleton: the true bounded triple cap baseline .999+b plus the singleton adaptive quarter suffices even discarding all three triple adaptive quarters.
* Two separate short pairs: unchanged exact joint L² physical magnetic orbit estimate has minimum above 1.398.

These comparisons include every true proper short component type and bounded relative hierarchy from unequal-k4-pointwise, with exactly its prior zero-extension of supposedly-long links when enlarging angular integrations. The new stricter target is thus valid for all genuinely unequal physical spins:
 |A_v| ≤ C(1+B)^P (1+log M_v)^C prod_t H_t^(-1/2)
             M_v^(-99/500) prod_t (D'_t)^(-1/4).
 All actual normalized intertwiner contractions, arbitrary nested Cartan collisions and full Lorentz integrations are preserved. At M or H below the indicated polynomial exterior scales the baseline absorbs the same new fixed exponent by a possibly larger fixed exterior polynomial.

## Exact improved radial bound for the entire original refined physical sum

Interpolate these two true vertex bounds with max-gain weight theta=1/50 (0.02) and min/slack weight 49/50. At each genuine good dyadic layer let p=E−F−b and r the exact paired/low-slack mod-two rank reward, k the number of full K4 vertices, v the full number of active vertices, and d_K the actual dirty K4 tetra occurrence count (shared repeated tetra occurrences each counted correctly). The actual net exponent is at least
 p+r+(49/50)[1.198 k−d_K/4]+(1/50)(1/500)v .
 This includes the max gain also on full K4 vertices, and exact slack-rank reward rather than the old slightly weakened coefficient. Multiply by 100000 to obtain the integer expression
 100000 p+100000 r+117404 k−24500 d_K+4 v .
Use the exact same native admissible support/paired-component/actual tetra row input from continuum-eprl-degenerate-uv-setup.py (all 162 old nonpositive supports). The updated finite C++ rank replay in continuum-eprl-strong-cap-layer.cpp checks all 51,810,304 choices; it accumulates the possible true ranks and dirty occurrence counts from independent-row recursion and checks the new coefficients. At theta=2/100 it gives minimum **48/100000**, on the actual support 524220, rank zero, dirty count zero. At theta=1/100 the minimum is 24/100000 on the same support; several larger trial interpolation weights fail due to the real all-high support, so we do not assume arbitrary interpolation is admissible. The checked theta=2/100 gives the stated strict layer margin. All old positive p supports are immediate, because d_K≤4k and all other genuine gains nonnegative.

Combine with the same greedy-width spin lattice count, actual face weights and bounded-by-B physical intertwiner multiplicities, and the exterior-uniform O(log B) exceptional layer budget. Summation over the 19+24 genuine width variables and fixed polylog factors absorbs less than the spare 0.00008 exponent between 48/100000 and 1/2500. Thus the whole original contracted bare refined coefficient obeys
 sum_{max inner h>K} (true inner face weights) sum_(normalized real inner intertwiners) prod_12 |A_v|
     ≤ C (1+B)^P (1+K)^(-1/2500) .
The entire bound and exponent hold uniformly in real gamma (compact intervals suffice), with fixed finite P. This improves the previous safe 1/1000000 radial tail by a factor of 400 in its exponent. All actual Gaussian-state and very-far UV conclusions persist with the stronger decay. In particular using the previously proved true finite-cutoff gamma derivative estimate C(1+B)^26 (1+K)^40 and optimizing K once more yields whole physical real-gamma Holder exponent
 (1/2500)/(40+1/2500)=1/100001 ,
 with a convenient strictly smaller safe exponent 1/125000. The external generating functions and all Gaussian-summable boundary tag derivatives inherit it (fixed packet parameters). This is still not a proof of infinite-label gamma differentiability or dominance of the full unmeasured amplitude by a selected stationary branch.

## The reflected positive radial channel has every moment below sixth order

The same actual path Holder cap also improves the recent positive-half moment estimate without needing the full unequal K4 argument. At a zero-cut true active triangle, if its short-distance graph is disconnected, every bivalent node can use a long incident leg for its weighted marginal and an isolated third node has both directions long. Its true closure cap width is O(d^(-1/2+kappa')), with any fixed positive kappa' and d=2j+1. Apply the new leaf-cap bound for any alpha in (1/4,1/2), giving strict angular gain 2 alpha (1/2−kappa'). Choosing alpha close enough to 1/2 and kappa' small gives any desired gain delta<1/2. The bounded connected triangle case already has the tree/leaf-cap gain at least 1−2kappa'+b for b≤.4 (or 3b≥1.2 deep), so remains stronger. The actual three normalized bivalent marginals supply the same base d^-3/2, and all positive-region conclusions use the previously proved exact positive triangle projection integral. Hence for any fixed delta<1/2, delta>0,
 0<A_j≤C_delta d^(-3/2-delta),   q_j=d^5 A_j^6≤C_delta d^(-4-6delta).
For any p<6, p≥0 choose delta=(p+6)/24, strictly below 1/2 and satisfying p−4−6delta<−1. Thus all radial spin and true area moments of degree p<6, including the fifth moment, are finite in the same genuine positive reflected zero-cut observable functional. Its tail is O(K^(-6+eta)) for every eta>0 (with eta-dependent constant), and its earlier true positive first/second moments and nonzero complete reflected-amplitude/refinement gap persist. Sixth or higher moment divergence is not proved.

Lean EPRLStrongCapRadial certifies the actual four-tree K5 decomposition (one genuine cap leaf and double cover of all complementary edges), physical radial exponent inequalities, improved max/K4 strict exponent margins and exact layer arithmetic, safe tail/Holder powers and p<6 moment threshold. The finite C++ replay is recorded separately; the full real Lorentz angular argument and all-spin summation are analytic proofs, not a new blanket convergence theorem for arbitrary EPRL complexes.
