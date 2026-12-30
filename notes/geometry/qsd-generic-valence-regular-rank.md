[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Structural regular-volume rank and near-singularity of joint QSD/Master responses at arbitrary generic valence

This supplies actual operator rank control, not only the ray-incidence parity theorem. At any fixed generic valence and admissible high-spin family with genuinely nonzero old radial colors, both separate Euclidean forward responses are uniformly injective on an entire regular signed-cubic spectral band, even when their orientation incidence has an exact defect. In the natural density scaling the two responses become approximately dependent to order 1/k on that band. It explains why a finite full joint rank (as on the five-ray example) does not imply a uniformly stable inverse for the common-packet construction. The setup is the actual [QSD I (3.10)](https://arxiv.org/html/gr-qc/9606089) and exterior-volume replacement of [QSD VIII (2.6)](https://arxiv.org/html/gr-qc/0510011).

## Exact gradient of the full magnetic volume cubic

Fix any d≥3 with every triple of old rays noncoplanar and labeled chirotope ε_ijk as in qsd-generic-valence-orientation-rank.md. Along an admissible spin family j_i(k) assume c₀ k≤j_i≤C₀ k and Gauss singlets exist, with no old radial color erasure in the finite history used. Let h=1/k, X_i=hJ_i. These actual normalized magnetic operators are bounded uniformly, commute across distinct legs and have [X_i^a,X_i^b]=i h ε^abc X_i^c. Use the full signed AL cubic W on ALL old magnetic components before Gauss restriction, up to a fixed common nonzero convention:
     W=Σ_(i<j<k) ε_ijk X_i·(X_j×X_k).
Define Γ_(k,c)=∂_(X_k^c)W, replacing the one indicated factor; this is an exact magnetic polynomial since EACH term uses distinct legs. In alternating notation Γ_k is a sum over unordered i<j of ε_ijk(X_i×X_j), with fixed sign convention. Two identities are therefore EXACT even at finite k, before any semiclassical limit:
     Σ_(k,a) X_k^a Γ_(k,a)=3W,
     Σ_k κ_k Γ_k=0 for every κ∈ker A, A_((i,j),k)=ε_ijk.
The second identity holds because the coefficient of each actual distinct-leg cross product is precisely Σ_k ε_ijk κ_k=0. No simultaneous eigenvalue assumption about magnetic components at one germ is used. The first holds because the chosen derivative leaves products on OTHER legs, which commute exactly with the restored factor. Both underlying finite coefficient/linearity identities are independently checked in QSDGenericValenceGradient.lean.

Consequently for every old magnetic ξ the vector stack Γξ lies in the orthogonal complement of ker A in its germ-label slot. Thus
     ||(A⊗I) Γξ|| ≥ σ_+(A) ||Γξ|| ,
where σ_+ is the least positive singular value of the actual finite orientation matrix. This is positive for the fixed nonzero incidence. At any valence, orientation defects cannot annihilate a regular volume gradient: the gradient already belongs to the visible orientation subspace. By Euler and the boundedness of X, also
     ||Γ ξ|| ≥ c_d ||W ξ||
uniformly in large k. This gives the nonzero principal response using the full AL cubic itself, not an estimate on independent individual spin directions. It also covers the genuine moment-curve even-valence defect, rather than requiring odd valence.

## A uniform regular-band fractional-volume derivative, not just one eigenvector

Let P_reg be the spectral projection of the old W onto |W|≥δ>0, restricted to the true old Gauss singlets. W is uniformly bounded, so this is a compact regular-volume band. In the actual temporary fundamental chart the shifted normalized volume argument for germ k is
     W'_k = W+h Δ_k+O_poly(h²),   Δ_k=Σ_a Γ_(k,a) S_a ,
where S is the actual auxiliary fundamental generator, after the independent arc Haar/scalar insertion. All these polynomials have uniformly bounded coefficients and degrees at fixed valence, and [W,Δ_k]=O(h) in operator norm by the exact distinct-leg magnetic algebra; W acts trivially on this temporary angular factor. The previous centered Taylor proof applied to single old eigenvectors. For the whole P_reg we need a uniform statement (summing separate eigenvector errors over growing dimension would not be valid).

For either f(w)=|w|^(1/2) or g(w)=|w|^(1/4) choose a smooth compactly supported extension F on the uniformly bounded spectral interval, equal to the true function for |w|≥δ/2. We claim
     [f(W'_k)−f(W)]P_reg = h Δ_k f′(W) P_reg + O(h²)
(and likewise for g), with error uniform in the dimension of the actual old magnetic space. The following explicit spectral separation controls the nonsmooth volume at zero, even though the shifted operator may have zero eigenvalues.

Put Q=1_(|W'_k|<δ/2), P_+=1_(|W|≥3δ/4). The standard elementary separated-band Sylvester estimate gives ||Q P_+||=O(h): on its positive high-band piece the equation
     (Q W') QP_+ − QP_+ (W P_+) = Q(W'−W)P_+
has spectra separated by δ/4, and its inverse bounded by 4/δ using the exponential integral of the two separated self-adjoint generators; the negative piece is treated by reversing signs. Likewise [W,Δ_k]=O(h) and the separation between P_reg and 1−P_+ give ||(1−P_+)Δ_k P_reg||=O(h). Therefore
     ||Q Δ_k P_reg|| ≤ ||Q P_+|| ||Δ_k|| + ||(1−P_+)Δ_k P_reg||=O(h).
In the first Sylvester identity with P_reg now the right-hand side Q(W'−W)P_reg is O(h²), including the bounded polynomial O(h²) term. Thus ||Q P_reg||=O(h²). The error of replacing the original f(W') by F(W') on P_reg is O(h²); f(W) agrees with F(W) there exactly.

For smooth F, use its Fourier representation and the exact Duhamel difference of exponentials. Since Δ_k is bounded and [W,Δ_k]=O(h), replace the shifted exponential by the old one at first order and move Δ_k through the old exponential with error bounded by a constant times h|t|. Integrating the Schwartz Fourier kernel with its second moment gives
     (F(W')−F(W)) = h Δ_k F′(W)+O(h²)
in uniform operator norm on the whole finite chart. The O(h²) polynomial term in W' is absorbed by the same Duhamel bound. This proves the displayed regular-band identity for the actual fractional functions, with no uniform full-space derivative claim at zero. It handles arbitrary regular-band superpositions and unequal high spins, not just the special top-volume vector.

## Separate maps are quantitatively injective on the old regular band

In the genuine one-arc QSD forward map the above germ differences enter the vector-quaternion Haar channel with actual orientation incidence A. The scalar component of the exterior term cancels in the loop antisymmetry. Because W and f′(W) preserve old Gauss, the derivative vector from Γ acting on them lives in the true old total-spin-one channel; no component is lost by that vector/angular projection. A fixed nonzero norm factor comes from the independent fundamental Haar arc, the oriented tetrahedra and the nonzero full-support p_Δ/E(v) constants. All relevant temporary old spins are large and the one-arc parents are distinguishable as established in qsd-arc-parent-peeling.md. The dimensionally normalized actual forward maps therefore have regular-band principal forms
     E_norm=h^(1/2) E:      c_E (A⊗I) Γ f′(W) + O(h),
     D_norm=h^(−1/4) D:     c_E (A⊗I) Γ [2g′(W)] + O(h)
on P_reg, with the common physical factor accounted for in the same volume convention. The original V has scale h^(−3/2), the exterior 2 sqrt(V) has scale h^(−3/4), each shift contributes h. These are direct Euclidean one-arc maps, not the full two-arc Lorentzian term.

For regular-band ξ apply the exact Euler and radical bounds to ζ=f′(W)ξ (or 2g′(W)ξ). Since |w|≥δ, both |w f′(w)| and |w g′(w)| are uniformly bounded below on the selected range. Thus for all sufficiently large k
     ||E_norm ξ||≥c_δ ||ξ||,   ||D_norm ξ||≥c'_δ ||ξ||
with actual physical Hilbert norms in the corresponding finite old/derived orbit chart. This is an arbitrary generic-valence, arbitrary admissible unequal high-spin, **operator-level separate injectivity on the whole regular-volume band**. It does not claim full injectivity on the old small-volume/signed-zero modes. It also does not require a lower bound on the positive AL volume gap on arbitrary valence. The constants can depend on the fixed orientation and ratios of spins, not on magnetic dimension or k.

## Joint rank conditioning: genuine near-collinearity across density orderings

In the same conventions,
     2g′(w) = f′(w) |w|^(−1/4)  (w≠0).
Let L=|W|^(−1/4) on P_reg. Combining the uniform regular-band estimates yields
     D_norm P_reg = E_norm L P_reg + O(h).
Equivalently, restoring dimensions and common constants, the actual Master one-arc map agrees with E multiplied on the right by the inverse square-root of the true old AL volume on the regular band, up to O(h^(5/4)) in the unnormalized output. This is not the operator identity defining D: the published ordering remains the shifted fourth-root volume; the relation is an actual quantified approximation on the stated regular band. It strengthens the earlier density tangent comparison on a selected eigenstate without relying on dimension-dependent summation. The comparison concerns these Euclidean source maps; the full Lorentzian comparison requires the earlier additional K-word jet cancellations.

Consider the combined normalized map [E_norm D_norm] on the full two old source copies. On the subspace {(-L ξ,ξ): ξ∈ran P_reg} its operator norm relative to the domain norm is O(h). Hence by finite-dimensional singular-value min-max it has at least dim(P_reg) bottom singular directions with bound O(1/k) (including actual zeros if there are any). If the actual finite joint rank is full for a family, the inverse used to solve its normalized adjoint common-lift equations must consequently have norm at least order k. Even though the separate normalized maps are uniformly injective there, the combined map is necessarily poorly conditioned on regular high-spin data, because the two genuinely different physical density prescriptions agree to leading order after the old inverse-volume calibration. A finite nonzero joint minor is therefore not a certificate of uniform high-spin attainability of every independently prescribed pair of residual amplitudes. Conversely this near dependence does NOT establish an exact joint rank loss at any particular finite k, nor by itself failure of the actual Lorentzian T/T′ compatibility (those columns may satisfy the corresponding density relation). It is a precise structural reason to distinguish algebraic point-solvability from its numerical and semiclassical stability.

The finite kernel leaf verifies the universal radical contraction as an arbitrary finite-sum identity and the exact cubic Euler coefficient identity. Orientation rank and even defect are independently kernel/arithmetic audited in QSDGenericValenceParity.lean. The true magnetic tensor interpretation, spectral-separation/Fourier bounds, injectivity and joint min-max are analytic proofs on the stated safe generic-valence graph/regular band. We deliberately do not extrapolate to degenerate ray triples, arbitrary erased-radial parents or claims about the full true Master zero spectrum beyond the earlier audited packets.
