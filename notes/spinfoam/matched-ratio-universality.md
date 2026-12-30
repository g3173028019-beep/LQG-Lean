[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Universal complete charged limit over exactly matched chambers, including actual non-reflection-symmetric affine EPRL bands

The previous whole pressure result mixed-side-full-pressure.md was stated on the specified curved reflected nominal h family. Its proof in fact gives a larger real-spin class and a shape-independent leading normalized operator. This is useful for comparing true native Freudenthal cells when reflection is not a genuine physical symmetry. We separate the pressure conclusion, which needs only the matching and comparability, from the exact finite-h completely positive half-map, which does require actual reflection of h.

## 1. Actual matched chamber and uniform complete finite-J tail

Use the unchanged 24-flag link graph and physical amplitude with fixed finite real gamma. Write M for the twelve genuine rank1--rank3 matching edges. Require exact h_t=h_t'=a_e(J) at each e=tt' in M and cJ<=d_(a_e)<=CJ. There is a fixed subset E of the actual 36 adjacency edges, containing M, whose only perfect matching is M. For every edge tt' outside E require |d_(h_t)-d_(h_t')|>=c_sep J. Other edges in E need not have exactly equal h. We work uniformly over this chamber with positive lower constants c,c_sep and finite upper C fixed. No reflection condition is imposed.

The local mixed-side norm gains, exact 18-variable branch certificates and true all-color frontier maps used to prove G-C>=2h+Q/96 do not use h_(gt)=h_t. At a fixed local flag there is only its own h carrier in the proof; the true interflag common color tags and radial labels are precisely the unchanged flag incidence graph. Every local dyadic slack constant and Green frame bound is independent of these macro ratios, except the harmless comparability constants on J. Thus that actual local estimate holds uniformly here with all input, output and radial labels retained.

The global anchor also applies unchanged. If each flag has second-largest side dimension below eta J, where eta is chosen from c,c_sep uniformly, the unique dominant sides form a physical perfect matching. The compact Gauss inequalities imply that an edge joining two such dominants has |d_(h_t)-d_(h_t')|<=4 eta J+O(1). Hence it lies in E, and the unique perfect matching of E forces every dominant side to be nominal. Otherwise at least one flag already has macroscopic second-largest label. Exactly the proof of (7)--(8) in mixed-side-full-pressure.md therefore controls the largest actual nonnominal ordinary exterior and radial dimensions by the full summed surplus. It does not require that every edge of E be truly equal at finite J, nor that the graph E be the previous 16-edge particular census. A useful special case is E=M, when every nonnominal adjacency is separated by a fixed fraction of J.

The actual normalized operator with

    Z_h=prod_(e in M) d_(a_e)^4

has the same whole arbitrary-input shell tail

    || Z_h(T_h-P_(J,K)T_h P_(J,K))||
         <= C_zeta J^zeta log^B(2+J+K) K^-c0              (1)

for every strictly positive small zeta and some c0>0 uniform in this chamber. For the omitted exterior shell take any contained radial and shape labels, all restored in the previously proved complete bounds; the additional cap side projections do not alter the physical amplitude. This reuses exactly the already audited 216 local branch identities, not a new assumption about preferred low input.

## 2. Actual local high kernel and area normalization do not depend on the high macro ratios

At flag t of nominal edge e the true three high wedges have spins a_e, a_e+sigma_e, a_e+tau_e; the other ordinary/radial spins and low rank tags are held fixed when taking their charged limit. ChargedHighPairCofinalPressure proved, for ANY a_e->infinity with fixed offsets and low labels, the actual local scaled limit after multiplying by d_(a_e)^(5/2). Its coefficient is the genuine geodesic integral with charged low-pair symbols, axial factors exp(-i gamma q t), and actual local constant 16 pi²/(1+gamma²)^2. The high scale enters nowhere in that limit: the two Fourier rescalings use n0/(2a_e)->1, the unequal-high pair attenuations b_s tend to one, and no high phase remains except the charge, which is a difference of the fixed offsets. This is precisely the charged derivation, not the equal-offset approximation. The standard dual phases may be chosen by the actual north-pole symbol convention on each shared tag; both ends of each true matched side have the same reference a_e and fixed charge and hence the same stable basis. Shared cap-spin reversal products on a nominal side are epsilon_(a_e+sigma)epsilon_(a_e+tau)=epsilon_(sigma+tau), independent of a_e; cap-only overall phase choices cancel by conjugation. All low orientations and the physical incidence graph stay fixed.

Across the two genuine flags incident on e there is d_(a_e)^(-5) from these local amplitudes. The original physical exterior half-face product on this edge is sqrt(d_(a_e+sigma_e) d_(a_e+tau_e)), whose ratio to d_(a_e) tends to one. Consequently exactly d_(a_e)^(-4) survives. The twelve factors are canceled by Z_h, leaving one and the same complete normalized coefficient matrix widehat T in the stable charged basis, independent of the macro area ratios and independent of reflection. In the ordinary unphased basis this is the same fixed unitary conjugate of the earlier reflected positive limiting map. For half-integer reference parities the seam phase differs from its offset form by only an overall constant sign, irrelevant for conjugation.

One can use either the uniform finite-power comparison or simply fixed-K approximation to identify the complete norm limit. For clarity, the positive-power error in power-window-finite-matching-comparison.md uses only the bound a_e comparable to J for each true local high spin, and a polynomial upper on fixed ordinary/radial labels and charges in its low window. More specifically the common overlap exponent n0~a_e is bounded below by c'J after taking L=J^lambda sufficiently small, the residual near-ray exponential is controlled by L and the radial budget against n0, the actual normalized high prefactor ratios differ from one by O((L+radial budget)/a_e), and the compact/noncompact omission bounds use exactly the same comparability. There is no denominator involving a difference of two DISTINCT matched references. Indeed distinct references never occur together in an extracted high triangle. All the comparison constants therefore may be chosen uniformly in the above fixed compact chamber; this proves the same strictly positive power-window error for the complete compressed original matrix. Alternatively comparison at each fixed K uses the finite fixed-list charged limit and its original uniform restored radial tail, whose constants also depend only on min/max a_e; with the bounded approximations from that proof it yields the same limit without quantifying the exponent.

Taking K=J^lambda and choosing zeta small in (1) now gives the entire actual norm comparison

    || Z_h T_h - T_infty,ordinary || <= C J^-eta           (2)

for some eta>0 (decreased to absorb logs) uniform over this chamber, with the usual full stable charge embedding. In particular it applies if the ratios vary with J while remaining in the same uniformly separated matching chamber. T_infty,ordinary is one fixed actual compact operator, with norm p_off, since it is unitarily conjugate to the previously established positive compact charged limit from the reflection-symmetric reference. It need not be redefined for each anisotropy or h ratio.

## 3. Whole spectral and geometric consequences of universality

The actual complete norm obeys uniformly

    rho(h)=||T_h|| = [p_off+O(J^-eta)] prod_(e in M) d_(a_e)^(-4).

Since p_off>0, this also yields

    log rho(h) = log p_off -4 sum_e log d_(a_e) + O(J^-eta).

For any two such actual h arrays at the same large J, each allowed its own ratios inside the chamber,

    rho(h')/rho(h)
         = prod_e [d_(a_e)/d_(a'_e)]^4 [1+O(J^-eta)].

If the two squared-area ratios stay fixed and d_(a_e)/(2J)->alpha_e>0, this ratio tends to prod_e(alpha_e/alpha'_e)^4. In particular at leading order the pressure after the physically required high-area product normalization has no additional dependence on the macro h ratios. Its limiting spectral shape, including all finite-depth stable charged readouts, is determined by the same fixed low kernel. This is a real leading-pressure universality in a specified exactly matched chamber, and not a derivative with respect to a discrete spin, an assertion about a generic mismatch, or a proof that a Regge action is absent at all subleading orders.

For reflection-symmetric h this is the exact finite positive spectral end and genuine full Perron/KMS stationary setup. For non-reflected h the original transfer is still self-adjoint in its true physical normalized cap basis, by ordinary input/output reflection of the band, but the **additional** pointwise half mirror identifying the two independent 12-cell halves is absent. No finite-J complete positivity or PSD eigenoperator is asserted there. Nevertheless the upper spectral end of Z_h T_h tends to p_off by (2), and its norm tends to the same value. Any unit eigenvector whose absolute eigenvalue is at least a fixed positive fraction of rho(h) is tight in ordinary labels by the complete uniform tail, with the same rank-one normalized flux Gram and vanishing macro volume in its physical cap norm probability. The proof is the elementary relation ||(1-P)X|| <= ||(1-P)T_h||/|lambda|, with the true complete operator tail and genuine finite-block flux estimates, not a Perron support assertion.

The uniform trace-ideal result in closed-depth-full-pressure.md also uses only the full operator norm tail and compact/self-adjoint structure for the even period. Its single-band normalized contraction may have a maximal negative end but the even trace still lies between 1 and the same type of universal finite constant. Thus the even-period joint free energy after Z_h is log p_off uniformly on the enlarged chamber. The adjacent trace probability and true finite-J PSD normalization from that companion are used as stated only in the reflected CP subfamily; an arbitrary non-reflected finite-J positive end need not itself equal the norm. This distinction is not removed by norm convergence.

## 4. A real native non-reflected affine Freudenthal family is in this chamber

Take the actual unrefined 24-simplex primitive 4-cube from the original band. Its reference Lorentzian metric g0=I-(101/4200) nn^T, n=(2,-2,5,3), has nonzero determinant and all true tetrahedra spacelike as in pointwise-mirror-full-transfer.md. Perturb it by

    g_delta = g0 + delta diag(2,3,5,7).

For all sufficiently small real delta it remains Lorentzian and all actual tetrahedral Gram matrices remain positive definite, by openness of the already strict finite list of determinants/minors. For a flag with its two consecutive equatorial coordinate increments i,j, the actual squared doubled-area is

    A_ij²(doubled) = (g0_ii + delta p_i)(g0_jj+delta p_j)-g0_ij²,

where p=(2,3,5,7). This is a quadratic polynomial in delta whose quadratic coefficient p_i p_j takes the six different values 6,10,14,15,21,35. Thus the six different unordered pairs have distinct polynomials, and excluding finitely many roots we may choose arbitrarily small positive rational delta giving all six different areas. Every area stays positive by the original spacelike assumption. Swapping the two middle coordinate directions of a true flag across its genuine rank1--rank3 side preserves that unordered pair exactly. Swapping the neighboring first/middle or last/middle coordinates across either other side changes the unordered pair. Therefore the true nominal matched edges have exactly equal area, and every nonnominal adjacent area is strictly separated; E=M is precisely the unique perfect matching, with a positive uniform gap for any fixed such delta. Assign integer h nearest J times the exact corresponding doubled-area or area using the same convention on all flags, so equal pairs remain equal and distinct areas have order-J spin gaps at large J. Since all six areas differ, the earlier coordinate reflection exchanging 0 and 1 does not preserve the h array. This is a genuinely native exact non-reflected matched affine Lorentzian triangulation, not a substitution of an unrelated graph or a fictitious independent matching. It lies in the new universal pressure chamber.

This particular affine example is flat. Equation (2) also applies to exactly matched curved h arrays satisfying the same separation if supplied by an actual geometric construction, including the old genuine curved reflected family. We have not claimed an arbitrary curved smooth mesh has exact nominal equator equality; physical changes on nominal matched pairs require the separate mismatch analysis of the native layer work. Nor does pressure universality for independently fixed h operators allow multiplication across a moving geometric slice without verifying their actual physical gluing and dimensions.

## Verification

MatchedRatioUniversality.lean contains the cleared high exponent, actual compact dominant-edge inequality, and exact finite distinct affine area coefficients. The analytical uniform full comparison uses the already checked genuine local maps and strict power certificates, fixed-label charged symbol/phase limit, original finite-power window and full actual omitted-shell bound, and the stable operator embeddings. No new conjectural dynamical normalization is imposed.