[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Maximal local direction equivalence compatible with every true four-half-spin unsigned AL volume

The preceding enlarged non-C¹ spatial graph homeomorphism gave a concrete volume descent failure. One can go substantially further: for any local homeomorphism of the sphere of outgoing directions, preserving the **usual unsigned four-valent AL volume in the fixed half-spin sector for every four-ray configuration** already forces the map to be projectively linear. Thus even unsigned volume detects enough orientation information to recover projective tangent structure; one need not separately postulate preservation of every triple determinant sign. This is a local geometric characterization, not a statement about all global spatial diffeomorphism groups or modified volume operators.

## What a four-half-spin volume actually tests

At a Gauss-invariant four-leg vertex with fixed four spins 1/2, the signed AL cubic equals the common nonzero triple grasp times the geometric coefficient
       G(a,b,c,d)=σ_abc−σ_abd+σ_acd−σ_bcd,
       σ_abc=sign det(a,b,c).
The Gauss closure identities reduce the four terms to this coefficient. The actual two-dimensional invariant grasping matrix has square proportional to identity and nonzero (previous exact magnetic calculation). Therefore the usual unsigned volume on this sector is a fixed positive constant times sqrt(|G|). In particular preserving its operator spectrum for all four-ray choices is equivalent to preserving |G|, regardless of how the equal spin intertwiner basis is relabelled. This uses actual AL orientation factors rather than an externally imposed projective incidence relation.

The maximum |G|=4 is attainable exactly when all four alternating cofactor signs agree. When all triples are nondegenerate, the four-vector relation is
 det(a,b,c)d−det(a,b,d)c+det(a,c,d)b−det(b,c,d)a=0 .
Lean verifies all three actual integer coordinate identities as polynomial identities (the same expansion valid over ℝ). Thus |G|=4 iff the four noncoplanar rays admit a strictly positive linear relation, i.e. their cone surrounds the origin in the usual tetrahedral sense. The only property needed below is the availability of this maximum for every suitable pair.

## Unsigned volume forces antipodal pairing

Take any two distinct unit directions a,b. If b=−a, at least the two triple signs containing both vanish, so no choice of two other distinct rays can give |G|=4. Conversely if b≠−a, then a,b are linearly independent (distinct unit directions). Let s=a+b≠0 and choose any nonzero n perpendicular to their span. Define two additional unit rays
      c=(−s+n)/sqrt(|s|²+|n|²),
      d=(−s−n)/sqrt(|s|²+|n|²).
They are genuinely distinct and distinct from a,b. Their sum is a negative multiple of a+b, so a+b+λ(c+d)=0 with λ>0. Every triple is independent: a,b,c and a,b,d have a nonzero n component, and c,d span s and n while neither a nor b lies in that plane. Thus the alternating cofactor signs are all identical and |G|=4. This construction is an actual realizable four-ray embedded star. It proves a purely volume-spectral characterization of antipodes:
 b=−a iff no extension to four distinct rays has maximal half-spin AL volume.
Any bijection f of the direction sphere preserving |G| on every four-ray configuration must therefore preserve antipodality in both directions.

## Recovering projective lines from the same unsigned volume data

Now use the quadruple (a,b,c,−a) for arbitrary three distinct non-antipodally coinciding rays; its orientation coefficient obeys
       G(a,b,c,−a)=2 σ_abc .
The exact determinant equalities (the two repeated-ray determinants zero, det(b,c,−a)=−det(a,b,c)) and resulting sign identity are in Lean. Since f already preserves antipodal pairs, preservation of |G| on these quadruples now preserves exactly the vanishing of det(a,b,c). Degenerate triples with repeated/antipodal directions are automatic. Thus the induced bijection on RP² maps every projective line onto a projective line: it preserves the complete collinearity relation in both directions, not merely convexity or some tetrahedral volumes.

By the fundamental theorem of projective geometry on RP², such an incidence-preserving bijection is induced by a semilinear invertible real map. Continuity (or the order property of any real field automorphism) makes the field automorphism the identity, so the map is ordinary linear projective. Lifting back to the connected unit sphere gives
        f(n)=A n/||A n||
for one invertible A∈GL(3,R): the possible sign of the lift is constant by continuity and absorbed into A. If the original sphere map preserves orientation, choose A with positive determinant (the sphere degree of this radial linear map is sign det A). Conversely any such GL⁺ ray map preserves every oriented triple sign and hence every usual four-valent AL volume coefficient. This is exactly the ray action of the derivative of an orientation-preserving C¹ germ.

Therefore even using **only unsigned half-spin four-leg volume data across all local direction quadruples**, a larger sphere-homeomorphism germ action is compatible with ordinary AL volume only if it acts projectively like a genuine linear derivative. It may remain non-C¹ in radial or higher-order behavior, but it cannot carry the arbitrary nonlinear direction permutations used in the previous extended-dipole example. This provides a sharp local compatibility condition for enlarged graph equivalence groups that intend to keep the usual AL volume. It is not necessary to presume orientation sign invariance from the outset.

The result is about maps inducing a single homeomorphism on the outgoing-ray sphere, as the explicit suspension maps do. More general non-C¹ graph identifications that do not induce a ray map at all lie outside this characterization. Other volume prescriptions or additional data may give different compatibility criteria. It does not assert that every projective ray map extends to an admissible global holonomy–flux automorphism, nor that standard smooth LQG is inconsistent.

**Grade:** exact antipodal orientation identity and full three-coordinate cofactor relation checked in Lean, with actual four-half-spin spectrum inherited from earlier graph certificates. The geometric witness construction, projective-incidence recovery and projective theorem are analytical.
