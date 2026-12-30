[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A full 36-colour, 24-tetrahedron intrinsic metric cap on the genuine matched h, with its true radial cost

**Result.** The obstruction of metric-one-ring-hinge-exclusion.md was an obstruction to the *specific shapes*, not to the previous spin labels. Keeping every previously nonzero 32/36 cap spin in a mirrored completion and every prescribed equator spin h, we can change the shapes at leading order, activate precisely the last four seam faces, and build a nondegenerate globally length-matched intrinsic metric on **all 24 cap tetrahedra**. The construction works for entire growing integer colour families and also directly in the exact sqrt(j(j+1)) area convention. We further give the exact minimum total shared radial spin for a single original band from the bivalent comparator to these sectors, and an all-depth lower. Neither nonempty gauge support nor a complete intrinsic Regge *boundary* is claimed to prove nonvanishing of the 36/36 integrated EPRL coefficient, a 4D stationary solution, or principal spectral overlap.

## 1. Real indices and which area data survive

The cone apex is P. The six rank-two vertices i have four neighbors each among the eight rank-one or rank-three vertices v. Each complete chain x<i<z gives one of the 24 real tetrahedra (P,x,i,z). There are 36 triangles containing P: 12 matched (P,x,z), and 24 nonmatched (P,i,v). Each matched edge e=(x,z) is incident on exactly two chains, with common prescribed equator spin h_(x,i,z)=a_e. Keep ALL those original integer a_e on the two equator faces and their common matched cap triangle. Write F_v for one integer colour per peripheral v; assign the same F_v to its three real nonmatched faces (P,v,i). On the R disk, choose

    F₁=B, F₁₃=C, F₇=X₅, F₁₁=X₉, F₄=Y₅, F₈=Y₉.

On S a mirror completion has F₂=B,F₁₄=C; the other four endpoints already lie on the actual shared seam, so their assignments agree on both sides. This leaves all the previous nonzero area labels untouched and activates exactly the last four faces: (3,7) and (3,11) receive F₇,F₁₁; (4,12) and (8,12) receive F₄,F₈. We use a true g-mirrored geometry, not an incompatible independent relabeling of shared faces on a k-exchanged disk. For any previously constructed small-height quantized choices all F_v lie in [J/130,J/40] and a_e in [J/5,J/2], for sufficiently large J. The construction below works on that entire broader box. The old common edge and surrounding *old shapes* are not assumed fixed; only the input spin data are. We require no increasing precision of the macroscopic area fractions.

## 2. One genuine peripheral chord per matched edge, shared exactly

In this section a,F denote the chosen physical areas: either j or sqrt(j(j+1)) consistently; all broad bounds above hold for large J in both conventions. Set the length P−i equal to the same positive L=√J/100 for all six middle vertices. Put each endpoint v in the perpendicular bisector plane of the local axis P−i, at radius r_v=2F_v/L from its midpoint. Its prescribed distances to P and i are both H_v=√(r_v²+L²/4); the area of (P,i,v) is exactly F_v. This assigns exactly ONE distance P−v for each v and exactly ONE distance i−v at every incident edge. Different axes need not have an isometric global embedding into flat three-space.

For matched edge (x,z), set r=r_x,s=r_z. Let c be the cosine of the angle between the two radius vectors in this tetrahedron. Its peripheral squared chord is D=r²+s²−2rsc; four times the squared common area of (P,x,z) and (i,x,z) is

    G(c)=(rs)²(1−c²)+(L²/4)(r²+s²−2rsc).

The equality is exact because reflection in the bisector interchanges P and i and fixes x,z. At c=1, G=(F_x−F_z)²<4a_e². At c=0, G≥(rs)²>4a_e² since rs=4 F_x F_z/L²≥(40000/16900)J and a_e≤J/2. G is strictly decreasing on [0,1], so there is a unique c_e∈(0,1) attaining 4a_e². Choose it **once per actual edge**, not once per tetrahedron. Equivalently D_e is the root within ((r−s)²,r²+s²) of the exact algebraic quadratic

    D²−[2(r²+s²)+L²]D +(r²−s²)²+16a_e²=0.

In either incident chain using P,i at axial offsets −L/2,+L/2, and the two transverse radii at angle arccos c_e, explicitly realizes the tetrahedron. Its determinant satisfies

    (6V/L)²=(rs)²(1−c_e²)≥4a_e²−(F_x+F_z)²≥(63/400)J².

Hence V≥√63 J^(3/2)/12000 on every flag. All six edges of every tetrahedron lie in a fixed positive cone times √J: differentiating nothing, H_v≤C√J and √D_e≥2a_e/H_v by the elementary area bound. No face is a trivalent or flattening surrogate. For *all* 36 physical shared triangles both adjacent flags have exactly the same three side lengths: (P,i,v) has L,H_v,H_v; (P,x,z) has H_x,H_z,√D_e where the matched root was chosen once. The boundary equatorial triangles likewise inherit one value per edge. Gluing the tetrahedra by these face isometries gives a genuine piecewise-Euclidean cone metric, potentially with intrinsic deficit angles. This does not require all axes to fit into one flat R³, or assume a vanishing deficit at their edges.

The two central tetrahedra (P,1,5,13) and (P,1,9,13) are congruent as labeled tetrahedra; their opposite orientations may be chosen as a coherent ray and its compact dual. Thus the OLD sound 24/36 bivalent-to-double-extreme result (the actual half Gram floor on any regular paired ray and its mirrored positive completion) can use center shapes geometrically extendible to this new full cap. It is the *changed external 36/36 sector* whose complete transmission remains open. In the sqrt(j(j+1)) construction we claim exact classical assigned area eigenvalues; exact coherent j-closure uses the j construction, with relative O(1/J) differences, not simultaneous sharpness of noncommuting quantum length observables.

Important boundary condition: actual h labels specify triangle **areas**. The new global length assignments reproduce every such fixed area exactly but are not generally the old tilted Regge reference's equatorial *edge lengths*. If a later physical question also prescribes those lengths, it imposes more equations not solved here. This is neither a classical 4D extension of this cap nor a solution of Lorentzian bulk Regge equations.

## 3. Original bivalent-to-complete-cap shared radial cost

Return now to physical **spin** units with original m=0 on all 24 nonmatched incoming faces. Every side at (i,v) imposes the genuine triple (r_i,r_v,F_v), while on each matched (x,z) a real four-spin singlet is required for (a_e,a_e,r_x,r_z). The six shared radial spins belong to vertices 3,7,4,12,8,11. Suppose as in the geometric separated boxes F₇,F₁₁≤F₄,F₈. The sharp minimum of their SUM over all admissible compact side labels is

    R₁,min = F₄+F₈+|F₇−F₁₁|.                              (1)

Indeed the actual seam face demands include F₇≤r₃+r₇, F₁₁≤r₃+r₁₁, F₄≤r₁₂+r₄, F₈≤r₁₂+r₈. The true adjacent triangles through i=5 imply F₄−F₇≤r₄+r₇; those through i=9 give F₈−F₁₁≤r₈+r₁₁. Summing the two alternating, disjoint edge sets gives the two possible signs in (1). Attain both globally at the required sign by taking EVERY rank-two r_i=t=min(F₇,F₁₁), and every peripheral r_v=|F_v−t|. All 24 triples really are extremal admissible triples, including their parity. On each matched edge the radial difference is at most |F_x−F_z|≤2a_e, so a common root |r_x−r_z| provides a genuine four-spin invariant. All colours here are integer. The full six-cut data may be chosen matching on both disks. This witness makes no assertion that a fixed integrated vertex on these cuts is nonzero.

At ANY number of original unmeasured bands let U_v be the total shared radial spin spent at the vertex v across those bands. The physical shared cut triangular couplings give |s_new−s_old|≤r_v+r_w per band, so telescoping gives final F_v≤U_v+U_i on each of the four actual formerly zero shared faces. They are not coherent *interior* colour indices: the cap's shared seam colours are actual block indices in the full mirrored CP map. Choosing the larger edge in each disjoint seam pair gives the strict all-depth necessary total

    ∑_(v on seam) U_v ≥ max(F₇,F₁₁)+max(F₄,F₈).

Therefore NO sequence whose aggregate shared radial budget is o(J) can connect the two external colour sectors at any depth; in particular every entirely zero-cut product is zero whatever is allowed on unmeasured interior slices. This is stronger than for the previous 32/36 repair, where the nonlinear mismatch could be carried by a physical intervening cap with zero shared cuts kinematically. We do not assert sharpness of this last multi-depth bound or observe a radial history as an ordinary measurement by default.

Reproducibility: CompleteStarCapMetric.lean proves the exact area endpoints, inverse chord quadratic, strict monotonicity and volume margin; real existence follows above by the stated IVT. CompleteStarCapRadialBudget.lean proves both alternating support inequalities, full matched witness condition, attained minimum and telescoping all-depth cut law. Independent exact replay checks all actual 24 flags, 36 adjacent face metrics and 12 unique algebraic root brackets against the fixed tilted integer h in both area conventions, plus the full one-band compact witness. No whole build, continuous-integral approximation or sampled amplitude was used.
