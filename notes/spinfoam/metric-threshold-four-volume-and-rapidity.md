[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Nonvanishing four-volume at the metric threshold forces genuine logarithmic boosts

The shape-aware lower cost J d(b) from spacelike-metric-cost-and-twisted-shape-gap.md has a physical rigidity consequence invisible to a face-spin count. For actual compatible spacelike-tetrahedral Lorentzian length fillings of the same k bands, the metric excess controls **the total three-volume** transmitted by the selected side tetra, with constants independent of k. At the flat Dirichlet reference a separate exact oriented calibration keeps a positive weighted four-volume for ANY common-Minkowski placement of all internal vertices. Consequently finitely bounded boosts cannot realize the limiting geometric cost in that flat sector. This is a theorem about real metric configurations; it is NOT a lower bound of any kind on the signed quantum amplitude for a curved boundary.

## The strict part of the triangle diagram estimate

For one side tetra T=(u,v,x,y) denote its three-volume by V, the length |xy| by L, the two radial triangle areas by r_x,r_y and its two slice diagrams by T_u,T_v. Use physical transverse heights h,k and unit transverse directions with dot t as in the earlier actual side-tetra projection. Let I=area(T_u∩T_v) and δ=area(T_u△T_v). Then, for nonzero r_x,r_y,

  r_x+r_y−δ ≥ (1−t) I + (9V²/(2L²)) (1/r_x+1/r_y).

At a given endpoint let r₊,r₋ be its two flattened swept areas (t=+1 and −1) and let p=(1+t)/2. The exact three-dimensional squared-area identity gives 4r²=4p r₊²+4(1−p)r₋²+h²k²(1−t²). Since p r₊+(1−p)r₋≤r, subtract the square of this weighted mean and divide by r plus the mean; obtain r≥p r₊+(1−p)r₋+h²k²(1−t²)/(8r). In the + unfolding the sum of the two endpoints is ≥δ. In the − unfolding it is ≥m_u+m_v=δ+2I. Finally 6V=L h k √(1−t²). This proves the strengthened bound, including the sign-sensitive angular term. When a radial face vanishes the side volume is zero and one can retain the continuous cleared inequality instead of dividing by zero.

Average the optimal seven-edge matching with its cap-reversed matching, giving μ_e equal to 0, 1/2 or 1, vertex load one and Σ μδ=end-to-end Jd(b) by the source inversion symmetry. Let C be total actual radial area, E=C−Jd(b). For all chosen side tetra, across all layers, telescoping the δ and applying Cauchy–Schwarz gives

   Σ μ V ≤ (L_max/√18) √(E C).

Indeed Σ μ V² (1/r_x+1/r_y)/L²≤2E/9 and r_x r_y/(r_x+r_y)≤(r_x+r_y)/4. Genuine spacelike tets can be approximated by nondegenerate ones whenever a cleared zero-face limit is used. In particular near the metric cost E=o(J) with C=O(J), the TOTAL of these three-volumes is o(J^(3/2)), not merely the volume in a single tetra at every fixed depth. The excess also pays for every wrong-sided unfolding where I remains macroscopically large. This threshold concerns the specific positional triangle distances, not the distinct lower SU(2) threshold where ten physically saturated spin intertwiners have V=0.

## Which four-volumes can escape, and at what boost cost?

A tested four-simplex S over e=xy also contains a third link vertex z. Its side tetra and adjacent incoming slice tetra uxyz meet on uxy of area A. Let θ be the physical relative rapidity of their unit future normals. Lorentzian four-volume and two spacelike three-volumes obey |V₄(S)|=(3/4)(V₃(T)V₃(uxyz)/A)|sinh θ|. Proof: project the two remaining vertices orthogonally to the normal 1+1 plane of that triangle; the triangle parallelogram area is 2A and the two positive transverse lengths are 3V₃/A and 3V₃′/A. Their oriented determinant has magnitude equal to their product times |sinh θ| regardless of which spacelike branch is chosen. In the Euclidean slice tetra uxyz the altitude from z to uxy is at most the fixed measured link length xz. Thus |V₄(S)|≤(L_max/4)V₃(T)|sinh θ| even for a very small A.

Put w_t=Σ_(e⊂t)μ_e for the 24 link flags, let R be the largest of these selected wedge rapidities over all slabs, and sum over both link flags incident to each e. Then

  Σ_(s,t) w_t |V₄(S_(s,t))| ≤ [L_max²/(2√18)] sinh(R) √(E C).

The reference L_max²/J=2297/1300; the scale-one maximum varies continuously at the fixed small curved source. Therefore on a metric family carrying a nonzero limiting weighted four-volume fraction, bounded cost ratio C/J and vanishing relative excess, sinh R must grow at least as √(J/E). In particular an order-one excess at macroscopic J requires R≥½ log J−O(1). Conversely if R stays bounded all of that weighted metric four-volume collapses as E/J→0. No lower four-volume premise for every curved filling is assumed. These are the actual wedge-pair rapidities; a cell's root-relative maximum may be only half its diameter.

## At the flat reference the lower four-volume premise follows independently

Scope: the original measured link points x_S (proper nonempty subsets of the four cube axes), P=0 and Q=(1,1,1,1) in the single specified flat Lorentz space. Place arbitrary intermediate vertices u_s in this common Minkowski space, without requiring affine subdivision of P Q. For the geometric cost/boost claim their cells must have genuine spacelike side/slice tetrahedra; the following oriented determinant identity itself needs no such restriction. This common-development argument is NOT transferred to a curved piecewise-flat metric with nontrivial holonomy.

For a sorted flag t=(x,y,z), let H_t=(y−x)∧(z−x) and choose σ_t so the original ordered determinant with P−x,Q−x is +1. The relative sign equals that of the raw determinant itself (always ±1). Since √|det g|=1/10, the orientation-calibrated volume contributed by one path segment u→v is (σ_t/240) times the determinant of y−x,z−x,u−x,v−x. Relative to the direct P→Q segment, the summed last bivector changes by the SAME path-area bivector D=Σ_s u_s∧u_(s+1)−P∧Q for every x: all changes of origin telescope to end terms. The complementary flag t* reverses order under central inversion. It has H_(t*)=−H_t and σ_(t*)=σ_t. By construction w_(t*)=w_t. Therefore the ENTIRE D contribution cancels in the weighted sum for arbitrary depth and arbitrary interior bends. The remaining normalized signed volume is exactly (Σ_t w_t)/240=14/240=7/120; the absolute weighted total is at least this. The replay script also verifies cancellation on every one of the six independent bivector components, not just on a sample path.

Writing c=C/J, e=E/J, the concrete flat common-development result is consequently

    e c sinh² R ≥ 414050/5276209 = 0.07847490499… .

This quantifies the three-way competition between radial area cost, real four-volume and noncompact boost. It does not assert that flat bent configurations saturate the bound, that every possible flat holonomy embedding has these globally fixed link coordinates, or that the general curved quantum amplitude has an asymptotically nonzero Regge component. The earlier exponentially small absolute high-rapidity tail for fixed exterior labels remains a different statement; its polynomial dependence on growing exterior labels cannot turn this logarithmic requirement by itself into quantum suppression.

MetricCostRapidity.lean checks the exact path-origin telescope, cleared hinge identity and arithmetic. The small standard-library script checks the actual 24 flags, six path-area coefficients, metric scale and rational constant. All integration or probability interpretations are excluded; the geometric inequalities are the accompanying analytic proof.
