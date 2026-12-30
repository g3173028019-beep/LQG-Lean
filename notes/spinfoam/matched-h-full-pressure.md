[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Whole original pressure improvement at the true matched mirror h, including ALL arbitrary spin and shape scales

The actual nominal reflected h of causal-mirror-full-asymptotic.md, used for the curved macro transfer and quantum codes, has 12 matched bivalent triangle pairs and also actual adjacent DIFFERENCES away from some of those pairs. The prior separated-equator complete norm bound cannot be used there directly because not all adjacent h differ. We now use the exact actual mixed equality/difference graph and the established all-scale physical flag certificate with its true radial/slice tail to give the full ordinary uncut norm bound

    rho_h=||T_h|| <= C_(epsilon,gamma) J^(13/6+epsilon) (1+log J)^B

for every fixed epsilon>0, together with the existing lower rho_h>=c_gamma J^-48. This improves the generic J^5 polylog upper on the ENTIRE unbounded physical Hilbert space at this specific h. No geometric input restriction or radial cutoff is retained. The estimate is still very far from a sharp pressure/J^-48 comparison or a principal geometry occupation theorem.

## 1. Actual mixed adjacent equator colours and their graph

Take the original 12 R flags, the actual flat-reference R link in g=I-101/(4200) n n^T and its pointwise reflection completion. Compute all twelve actual triangle area squares by the two-vector induced Gram, and copy them to the actual reflected partner triangles. Genuine neighboring triangles are the pairs across each actual link edge. The exact independent Fraction replay certifies all 36 edges have two incident triangles, with 16 equal-adjacent h area pairs and 20 STRICTLY different-adjacent pairs. The equal ones are all twelve rank-(1,3) matched edges and four other nonmatched (two rank(1,2), two rank(2,3)). Exact equalities are preserved by the physical common nominal integer rounding; the strictly differing areas retain a positive scale separation c_sep J at large J. Every equator color remains comparable to J. Counting BOTH actual input/output cap colors for each edge gives 40 necessarily mismatching edge+color pairs, not the 72 of a generic separated h.

Consider the graph with the 24 genuine link triangles as vertices and ONLY the 20 edges with actually different adjacent equator areas. It consists of four isolated two-vertex edges (components with degree lists 1,1) and four four-vertex cycles (degree lists 2,2,2,2); the exact incidence census is in the replay. This is determined by the true physical h, not a new triangulation. The graph uses only rank-one/rank-three side indices of the triangle (unmatched edges), because every rank-two omitted link edge is a matched equal pair.

## 2. True full all-scale mismatch flag bound

Use exactly the local full all-tag root/side/weight constraints, including all true noncompact integrations, of full-separated-equator-spectral-pressure.md. For each genuine edge+cap-color incidence set flag one if the actual corresponding slice dimension differs from its own physical equator dimension by at least eta J, with eta fixed sufficiently smaller than the minimum adjacent difference coefficient and minimum area coefficient. This is the actual spin-dependent flag, not a chosen favorable abstract flag. At a true separated edge+color pair at least one of its endpoints must be flagged. At a true equal pair both flags are identical, since h is the same at both endpoints. Let D be the number of actual edge+color pairs (among all72) with both flags one, and K the total number of incidences flagged over the 24 cells. Then

    K >= 40 + D.

If an incidence flag is zero the actual slice dimension is comparable to J, with an O(1) dyadic log error. If a cell has no incident doubly-flagged pair, every actual one of its six slice colors must be macro: either its own flag is zero, or its neighboring endpoint flag for the SAME physical label is zero. This observation holds also on equal edges, so it does not assume all labels macro outside these cells.

Write H=log2 J, with genuine local negative integrated operator exponent G and actual symmetric physical weights/counts C as in the preceding exact certificate. Its full all-scale estimate is

    G-C >= -5H/24 + 5 k_t H/72 - 1_(k_t=6) H/48 .

When all six physical slice colors at a cell are macro, the genuine macro local certificate gives the same basic gain WITHOUT the final all-six loss. Thus only cells incident to at least one doubly-flagged pair can require the loss. Their number is at most 2D, because a true edge+color pair has two incident triangles. Summing just these valid complete inequalities gives base

    global G-C >= -5H + 5 K H/72 - 2D H/48
                >= -20 H/9 + D H/36.                         (1)

All arbitrary radial hierarchies, microscopic or very large slice labels and every actual tag are still allowed in this comparison. We now exploit the actual mixed-h mismatch graph to gain a further strict margin without introducing any such restrictions globally.

## 3. Additional exact margin from unaffected true mismatch components

At most 2D of the eight actual mismatch graph components contain a triangle incident to a doubly flagged physical edge+color pair. This statement counts the full original adjacency, including possibility that the double lies on a matching equal edge and thus touches two different mismatch components. Consider any component that is NOT touched by such a pair. Every cell there is macro in its six external colors by section 2; all its touching equal h flag pairs are exactly zero (both flags identical and not both one); its actually separated edge+color flags are exact complements. In particular the two cap directions' flags at the rank-two omitted edge are zero. Thus the ONLY critical flag patterns of the actual macro residual certificate available there are 000000 and 101101. All noncritical patterns give additional residual >=H/144. Define residual above the basic local -5H/24+5k_t H/72 in these actual fully macro cells.

For an isolated two-triangle mismatch component, the single actual separated adjacency forces at least one of its cells to carry some flag (indeed two total across the two independent cap colors), while neither cell can have the four-flag 101101 pattern (the other unmatched edge equals h). Thus some actual noncritical pattern is present and the component contributes residual >=H/144.

For a four-cycle mismatch component, if any actual cell is noncritical this same residual holds. Otherwise its cells necessarily alternate 101101 and 000000, because along each genuine separated edge flags in EACH cap direction are complementary. Choose one adjacent pair of such actual cells. The exact macro critical-pattern certificate supplies residual >=|3s2-H|/144 at the 101101 cell, and the independent zero-pattern actual radial coercivity gives residual >=|s2|/6 at its zero neighbor, where s2 is the logarithmic deviation of their SAME physical rank-two radial vertex (the true unmatched edge contains it). Thus the pair's residual sum is >=H/144 by the triangle inequality, precisely as in the earlier separated-macro closure argument. This does not allow independent radial hierarchies at the two occurrences of a genuine shared vertex. Distinct mismatch components do not share cells, so their contributions are not double-counted.

We can therefore add at least max(0,8-2D) times H/144 to (1), yielding in integer units H/144

    -720 +400 +4D + max(0,8-2D) >= -312 .

For D<=4 the left side equals -312+2D; for D>=4 it is even larger. Thus the unblended genuine full all-scale global bound is

    global G-C >= -13 H/6 .                                   (2)

No need to assume a relation between any of the other actual arbitrary radial, slice spin or intertwiner labels. This small strict gain comes from the same physical graph as the true h, including its equal-adjacency edges, and uses the earlier exact certificates only on their valid full/macro domains.

## 4. Restore the full arbitrary-scale physical spin summation

To sum the whole operator norm rather than a finite macro rectangle, combine (2) with the same exact unflagged full coercivity certificate (B),(C) from the prior complete all-scale proof, which gives

    global G-C >= -5H + (1/216) sum_t sum_i |x_(t,i)-H| ,

over all actual slice and radial log incidences of the band (nine per triangle). Take any sufficiently small epsilon>0 and mix a fixed weight theta=min(1/2,6 epsilon/17) of that independent bound with (2). Since 5-13/6=17/6, this yields

    global G-C >= -(13/6+epsilon)H
                     + (theta/216) sum_t sum_i |x_(t,i)-H| .

This is a coercive true all-spin estimate: the coefficient theta is fixed positive for fixed epsilon, so the entire unbounded dyadic slice-color and longitudinal radial sums are geometric even if spins are much smaller/larger than J. All shape spaces are included in the existing local all-tag operator bound; no extra tag rank factor is inserted. The exact ordinary shared side Gauss count and weighted Schur argument of the full-scale previous proof converts symmetric label counts to the actual row and column sums, with the same true half-face normalization. Fixed log factors of the complete noncompact group estimates are absorbed into the polynomial in 1+log J. Hence the whole actual source-free self-adjoint operator's radius satisfies the stated upper C J^(13/6+epsilon) polylog.

The actual bivalent positive full diagonal still proves rho_h>=c J^-48; it is not equated to this upper. For the previous sharply evaluated complete macro geometric transitions Theta(J^-141), or the actual conditioned geometric code's success trace of that order, the TRUE whole norm-calibrated relative lower can now use

    J^-141/rho_h >= c_epsilon J^(-859/6-epsilon) /polylog,

in place of the older J^-146/polylog. The corresponding upper J^-93 is unchanged. Likewise the guaranteed absolute full eigenvalue mode count at physical scale J^-141 from the geometric logical compression now applies above this improved explicit relative threshold. This remains much smaller than near-peripheral eigenvalue scales. The whole pressure still has a huge gap between the upper and genuine positive lower; nothing here claims to have settled the global Perron block occupation, principal state entropy or the actual continuum scale.

Verification: matched-h-full-pressure-replay.py independently computes the actual mirror h equal/different adjacency census, rank types and eight physical mismatch components, and checks the simple exact global flag arithmetic. MatchedHFullPressure.lean verifies the integer all-flag margin. The local full/macro exact Farkas coefficients themselves are the prior true verified certificates; the same full arbitrary-scale coercive weighted Schur physical summation remains the analytical ingredient. No repeated local optimization, finite spin-sampling experiment, new boundary regulator or truncated transfer is used.
