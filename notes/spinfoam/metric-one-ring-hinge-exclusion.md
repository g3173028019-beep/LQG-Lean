[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Two genuinely four-valent cap cells cannot close the small-height metric one-ring, even if all remaining shared faces are repaired

**Result.** The six genuine tetrahedra per half in one-ring-macro-metric.md *are* individually nondegenerate and match one another, but on the explicit CP13 symmetric central tetrahedron and its small fixed positive-height neighbors they cannot be completed through either adjacent bridge cell (4,5,7) or (8,9,11). The problem is not a zero area: the bridge has FOUR macroscopic face labels. No dihedral angle at its known edge makes the two remaining triangle areas equal. Their discrepancy is at least cJ, not an integer rounding discrepancy. Changing the other four residual zero seams, reversing either allowed local signed projection, or varying the dihedral freely does not help. This rules out a particular route to an ordinary global intrinsic Regge cap, not nonmetric EPRL transmission, arbitrary one-ring shapes, or LQG.

## 1. Actual physical cells and fixed distances

For i=5 use (p,q)=(7,4); for i=9 use (p,q)=(11,8). The two existing ring neighbors are precisely (P,1,i,p) and (P,q,i,13). They already prescribe the entire intrinsic triangles (P,i,p) and (P,q,i). The seventh/eighth real bridge tetrahedron (P,q,i,p) joins those triangles on their genuine common edge P-i. Its other faces are (P,q,p) and (q,i,p). Since (q,p) is the rank-one to rank-three matching edge of that flag, the actual prescribed colours of BOTH remaining faces are the same a_(q,p): the fixed equatorial h_(q,i,p) and the matching cap face over (q,p). The obstruction below rules out even equality at any freely varying common value. Neither of the two bridge cells contains one of the four zero seam faces.

Let L=|P-i|. In the centered tetra of matched-theta-local-metric.md the two faces opposite P and i have vectors (±x,0,C/2), while the other two face normals have zero first coordinate. The reflection interchanging just the first two face normals induces an isometry of the labeled tetrahedron which exchanges P with i while keeping 1 and 13 fixed. One may instead see this without a tetrahedral uniqueness theorem: in the formula |e_jk|²=2|F_j×F_k|²/|det(F1,F2,F3)| the cross product norm with F3 or F4 is unchanged when F1 and F2 are exchanged. Hence both fixed base opposite vertices V=1,13 lie on the perpendicular bisector plane of the axis P-i. The same formula gives

    L²=2yC/x,  x=√(a²−C²/4), y=√(B²−B⁴/(4C²)),

where a is the central matched label. Thus L is uniformly of order √J; no limiting zero axis is introduced. Choosing center of P-i as height zero along the axis, the base vertex V for its fixed triangle of area b=B or C has transverse radius r₀=2b/L and axial offset zero; its distance to either axis endpoint is l_b=√(r₀²+L²/4).

The prior ring extension takes W=p on the B side or W=q on the C side, at true height h above the fixed triangle P-i-V. On the opposite-sign branch it uses, the two signed-distance numerators now have exactly the same magnitude s=√(a_v²−l_b²h²/4): the two base edge lengths l_b are equal. The barycentric weights of i,P are ±s/b,∓s/b; that of V is 1. Consequently its projection onto that base plane is exactly V±(s/b)(i−P), for either possible sign. Its height vector is perpendicular to the plane containing the axis. The new vertex's real transverse radius r and signed axial offset d therefore satisfy exactly

    r²=4b²/L²+h²,     d²=(L²/b²)[a_v²−l_b²h²/4].             (1)

An independent rotation about P-i for each triangle, changing the relative dihedral or gluings elsewhere, cannot alter these two measured intrinsic quantities. On the first fixed side (b,a_v)=(B,a_X) with a_X=a_(1,p); on the second (C,a_Y) with a_Y=a_(q,13).

## 2. Hinge discriminant for two prescribed triangles and an equal-area completion

Write r,d for the radius and axial offset of p on the X side, and s,e for those of q on the Y side. Let c∈[−1,1] be the arbitrary cosine between their transverse radius vectors; a 3D Euclidean tetrahedron has no other adjustable length once its two common triangles are prescribed. This argument in fact also bounds gluings with extra ambient Euclidean directions, since the Gram cosine remains in the same interval. For an axis vertex t, four times its face area squared is the exact two-vector Gram determinant

    G(t)=[(d−t)²+r²][(e−t)²+s²]−[(d−t)(e−t)+r s c]².

Set D=d s²+e r² and W=(d+e)r s. Direct expansion gives

    G(−L/2)−G(L/2)=2 L(D−Wc),
    D²−W²=(s²−r²)(d²s²−e²r²).                              (2)

These identities are sign-independent and remain valid when W=0. In particular simultaneous s²>r² and d²s²>e²r² force |D|>|W|, so no real dihedral, including either collinear endpoint, can give equal areas. This is a shape-matching obstruction on two actual prescribed shared triangles. Four separate positive areas obeying a tetrahedral polygon inequality do not detect it.

## 3. Uniform strict gap for the physical h, not a toy arbitrary area ledger

At the reference equator g=I−(101/4200)(2,−2,5,3)(2,−2,5,3)^T, the actual squared shape areas a_X²/J²,a_Y²/J² tend to 1271/16800 and 2887/16800 for i=5, and in the opposite order for i=9. In either case the exact numerator inequalities 25·1271>9·2887 and 25·2887>9·1271 give a_X/a_Y>3/5 with a strict margin through rounding. Since C/B≥3/2, at h_X=h_Y=0 the two ratios in (2) obey

    s₀²/r₀²=(C/B)²≥9/4,
    d₀²s₀²/(e₀²r₀²)=(a_X/a_Y)²(C/B)⁴ ≥(27/20)².

No signs of d,e occur. This proves strict failure for the whole compact cone by uniform continuity at sufficiently small nonzero fixed scaled heights, not just for a degenerate tetrahedron. Explicitly, for closure spins choose any 0<η≤1/1000 and h_X,h_Y independently in [η√J,2η√J]. In units J=1 the true central 1/5≤a≤1/4, x≥a/2, y≥B/2 give 1/2500<L²<1/200, 1/25<r₀²,s₀²<5, and both l_b²<6. With a_X,a_Y≥1/5, (1) then changes either squared radius by relative factor at most 1.001 upwards and either squared offset by at most .001 downwards. Hence uniformly

    s²/r²>2,     d²s²/(e²r²)>9/5.

The actual squared-spin-eigenvalue area convention is equally excluded for large J by the uniform strict gaps and O(1/J) relative changes in the spin area ratios; here too the two required bridge face areas remain exactly equal to one another. Each of the four existing neighbor heights ranges over a genuine width-c_eta J interval of quantized repaired areas. The exclusion thus applies to macroscopic families of the **already constructed** regular one-ring metrics; it does not depend on selecting a single special odd spin or exact boundary height.

Furthermore (2) yields a stability estimate at all angles. The two positive factors in D²−W² are respectively at least cJ, cJ²; |D|+|W|≤CJ^(3/2). Therefore |D−cW|≥||D|−|W||≥c'J^(3/2), and the two actual face areas differ in square by ≥c''J². All vertex distances are ≤C√J, so the sum of those areas is ≤C'J. Thus **the discrepancy in the face areas themselves is ≥c'''J in each bridge cell**, uniformly. It cannot be closed by o(J) perturbative corrections in those two target areas. Signs of W's normal height, its affine projection branch, and a weak convergence to a collinear dihedral were all allowed.

The physical consequence is specific: even a future positive **complete unmeasured** 32/36 transition onto these six matched tetrahedral shapes could not be identified with an everywhere intrinsic metric cap by simply filling the four remaining seam colours. At least one ingredient of the six-tetra patch or the fixed equator matching between the other two bridge areas must be changed at leading scale. The previous unconditional propagation into the two central tetrahedra in the 24/36 sector and exact six-tetra local construction are unaffected. We do not assume arbitrary Regge caps have our special reflection or low-height branch, or infer any vanishing of the full spin-foam amplitude from failure of this geometric interpretation.

Verification: MetricOneRingHingeExclusion.lean proves the exact squared-area/discriminant identities, no real twist and box margin over a general ordered field, including the true integer face ratio comparison. The independent standard-library replay reconstructs both real flag incidences and exact Heron values from g, checks all uniform numerical constants rationally, and does not sample a noncompact vertex or run a full build.
