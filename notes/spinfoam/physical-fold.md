[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The physical discriminant fold is not automatically divergent
Continuation of regular-physical-melon.md. This is a *localized two-vertex* result, not a proof that the global graph is finite.

**Oriented resolution.** Write A,B,C for the actual three root-normalized transport matrices and v,w,z for their traceless Pauli columns. Assume P=v·v≠0 and Δ=P(w·w)−(v·w)²≠0 (permutations allowed). Choose s²=P, x=(v·w)/s, t²=(w·w)−x² and set e=v/s, f=(w−xe)/t, k=e×f. These form an oriented complex orthonormal frame regardless of the third pivot. In this frame
`v=(s,0,0), w=(x,t,0), z=(y,b,u)`
with u=k·z and det G=Δ u². In contrast to dividing by det[v w z], this coordinate frame extends smoothly through u=0. The independent variables can be taken as (s,x,t,y,b,u) and the three SO(3,C) spectators if the single traces are nonzero (otherwise use nonsingular residue charts). Locally the physical Bruhat Haar density in these signed variables, ignoring orientation signs and with D=1+α_cay²+β_cay²+δ_cay², is
`|512 s²t/(abc D²)|²`.
Thus u=0, an entirely regular submanifold of the original group product, does NOT cause a Haar-measure singularity. For example if ∂_c det G≠0, change to five traces (a,b,p,q,r) and u: from det G=Δu² the density is
`4|Δ|/(|∂_c det G|² |D|⁴)`
and this formula is continuous across u=0. The integrable 1/|det G| in the quotient arises from the two sheets of a complex fold.

**What happens to the SIX real physical phases?** At u=0 write z=αv+βw and C=αA+βB+hI, h=(c−αa−βb)/2. For the edge traces ordered (a,b,c;p,q,r), direct differentiation gives
```
 (det G)' = Δ [ h(dc−α da−β db) − αβ dp + α dq + β dr ].
```
This is the only complex constraint on the trace tangent, not just a necessary equation. Indeed at u=0 variations of s,x,t,y,b freely determine the first five Gram entries g11,g12,g22,g13,g23. The sixth is forced by differentiating coplanarity. The trace-to-Gram map is itself invertible to first order for abc≠0. Varying the third signed coordinate u does not change the six traces at first order.

For each physical closed eigenvalue r_e, let τ_e=r_e+r_e⁻¹, select one smooth branch (r_e²≠1), and use a logarithmic velocity w_e. Then dτ_e=(r_e−r_e⁻¹)w_e. Set
`C_e = (−αh,−βh,h,−αβ,α,β)_e·(r_e−r_e⁻¹)`.
The true allowed trace tangent is Σ C_e w_e=0. At aligned projective rays the physical boost/twist response has angular velocity η_e=Im w_e+γRe w_e, not merely Im w_e. For any prescribed η write w_e=iη_e+(1−iγ)x_e, x_e real. If there are two coefficients C_j,C_k which are not collinear over the reals, the two free real x_j,x_k already solve the single complex equation for EVERY η. The real determinant is (1+γ²)Im(conj C_j C_k)≠0. Therefore *six real phase coordinates survive the complex-rank-five fold*, and the preceding smooth-cut, rapid six-spin decay result extends across such folds. One uses the oriented smooth physical coordinates, fixes u,v of the two rays on each face, and chooses six complementing phase directions by the ordinary real inverse function theorem. No singular marginal estimate is needed.

**Actual nonunitary example.**
```
 A = diag(2,1/2),   B = (3 4; −4 3)/5,   C = (35 9; −9 5)/16.
```
All have determinant one and C=(5/4)A+(45/64)B−(47/64)I. The six exact traces are (5/2,6/5,5/2;3/2,55/32,12/5); first Gram pivot 9/16, Δ=−9/25 and det G=0. The last two squared normal coefficients are −26775/16384 and +891/1024. Thus one is purely imaginary nonzero, the other real nonzero, for either eigenline choice. This is a genuine point of the EPRL domain: take one set of four group variables identity and the other the conjugate-transposes of the three matrices plus root identity; choose the two eigenmatched rays independently for each internal face. All six angular directions are available for any real γ and the localized boost/projective integral is rapidly decreasing in all physical labels in a neighborhood. Nothing about global asymptotics follows from this one example alone; noncollinearity is open.

**Aligned normals.** If all the C_e lie on one nonzero real line C_e=c k_e, allowable phase data instead satisfy Σ k_e η_e=0, and this single condition suffices (choose w_e=iη_e). For any PROPER subset of resonant faces for which an omitted C_j is nonzero, the phase directions on that subset are still unrestricted: vary w_j complex to solve the normal equation. At q↑1 all nonresonant pointwise quartic resolvents and their derivatives are uniformly bounded on a sufficiently small patch; keep them unexpanded and apply the regular-patch argument to the remaining independent labels. This proves a finite localized Abel limit (not necessarily Schwartz decay in the six original coefficients). In particular when hαβ≠0 all six returns would have to resonate simultaneously for a generic collinear-normal fold to give an Abel divergence. Even then, if k has both strict signs, choose a tangent η with every η_e>0 and k·η=0; such a positive vector exists by reweighting the positive and negative terms. The same smooth direction has uniformly positive phase slopes on a small patch. Integration by parts in it (nonlinear total phase, derivatives of its reciprocal controlled by C/M, M=max n) gives rapid decay for positive-label sequences. A one-sign normal with all six returns resonant and label direction parallel to k is NOT resolved by this argument. Higher-rank failure (Δ=0), repeated eigenvalues, and noncompact escape remain independent issues. No claim that any one such remaining configuration actually diverges.

**Proof status.** Lean 4.37.1 stock checked: signed physical frame reconstruction without the third pivot (`MelonPlaneFrameResolution`); adjugate/det differential and surjective five-coordinate Gram lift (`MelonFoldTraceDifferential`); boost/twist phase rank and its one-real-condition converse (`MelonFoldRealPhaseRank`); exact original rational SL₂ matrices and both normal discriminants (`MelonPhysicalFoldWitness`). Integration on the original group/ray domains and the finite-Abel conclusion are analytic as in the preceding note, not presented as completed Mathlib verification.
