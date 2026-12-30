[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Quantitative obstruction to extending the actual local paired metric to its neighboring true cap tetrahedra

The preceding matched-theta-local-metric.md gives a prescribed positive complete original EPRL transfer coefficient into the two adjacent regular outgoing tetrahedra (1,5,13),(1,9,13), with their common triangle exactly matched vertexwise. We now test the immediate remaining shared triangles of this SAME actual cap, not a substitute model. Although the two tetrahedra patch together locally, the precise real outgoing color family cannot extend to its neighboring single-extreme tetrahedra as an ordinary intrinsic finite Euclidean tetrahedral metric. The obstruction remains quantitative even if the nominally zero face is allowed a small positive area and the next vertex is permitted to travel arbitrarily far. It concerns this particular guaranteed contribution to the unmeasured transfer, not every full T history, the whole Regge problem or the viability of LQG.

## 1. Actual four physical boundary transitions beyond the double-cell patch

The exact original R disk flags and nonmatched star colors are those in double-extreme-star-coherence.md. Each outgoing cap tetra has vertices P plus its flag. The four non-common side triangles of the double-cell patch lead to the following true immediate neighboring single-extreme cells:

| Double cell | Shared triangle | Adjacent cell | Its zero face | Shared spin |
| --- | --- | --- | --- | --- |
| (1,5,13) | (P,1,5) | (1,5,7) | (P,5,7) | B |
| (1,5,13) | (P,5,13) | (4,5,13) | (P,4,5) | C |
| (1,9,13) | (P,1,9) | (1,9,11) | (P,9,11) | B |
| (1,9,13) | (P,9,13) | (8,9,13) | (P,8,9) | C |

The other two face spins on each neighboring cell are a_f,a_f: the actual matched edge and fixed h face of its flag. Its four areas, up to the common physical area scale, are therefore exactly (a_f,a_f,b,0) in the closure-spin convention, where b=B or C. In the area-eigenvalue convention replace a_f and b by sqrt(a_f(a_f+1)) and sqrt(b(b+1)); the two equal areas remain equal, all strict inequalities survive and the zero remains zero. Since a_f >= J/5, while J/128 <= B <= J/96 and J/64 <= C <= J/48, one has b<a_f and a positive triangle-inequality margin b comparable to J. Each zero face shares a whole EDGE with the physical shared triangle to the prescribed regular double-cell tetra. This is verified directly from the actual 12 flags in the independent replay. The k- and g-transported opposite cap has the same four configurations with swapped physical B,C roles, so all statements apply there too.

Every other single-extreme cap tetra in the original double-extreme family also has three strictly triangular positive face areas and one identically zero face. Thus even without the regular double cells its entire literal color support cannot be assigned a finite genuine piecewise-Euclidean metric respecting those exact areas. Below we use the fixed geometry already supplied by the positive double-cell route to establish a much stronger stability result on its four neighbors, not merely note that a zero-volume label exists.

## 2. General finite tetrahedral obstruction at zero face area

Let the four points be O,U,V,W in Euclidean R^3, where O,U,V form the nondegenerate shared triangle with area b>0, and the face O,U,W has area epsilon=0. The zero face contains the nonzero shared edge O,U, so W lies on its full affine line: W=O+t(U-O), with any real t, including t<0 or t>1. The two remaining triangle areas are

    X = |t| b, Y = |t-1| b.

This follows from the bilinearity of the usual triangle cross product with base edge O,U and fixed opposite vertex V; no assumption about where W lies on the line is needed. By considering the three possible intervals for t, one of b=X+Y, X=b+Y, Y=b+X must hold. Thus the three positive areas of a finite tetra with one zero area MUST saturate a triangle inequality. Independent trivalent SU(2) Gauss admissibility only requires the weak three triangle inequalities and permits strict ones; it does not establish this stronger degeneracy geometry condition.

Here X=Y=a_f and 0<b<a_f, so none of these equalities holds. The exact neighboring proposed tetra cannot realize the assigned areas even as a degenerate finite Euclidean point-simplex with vertices allowed to coincide. Thus at every one of the eight actual intercell triangles (four per physical half), a genuine full intrinsic point-simplex metric is impossible for the original two-extreme output family. This is an actual local geometric obstruction to extending the strictly positive paired-channel metric, stronger than failure to prove positive volume elsewhere.

## 3. Robust obstruction with arbitrarily distant new vertex

Keep O,U,V fixed from the actual regular double-cell geometric ray, and permit W to be an arbitrary point, not assumed bounded by sqrt(J) or any other cutoff. Let epsilon=area(O,U,W)>=0 and let W0 be its orthogonal projection onto the affine line OU. Write

    l=|U-O|>0, l0=|V-O|, l1=|V-U|.
    |W-W0| = 2 epsilon/l.

Write X0=area(O,V,W0), Y0=area(U,V,W0). They satisfy the same exact saturated relation as above with b. The other two actual area values X,Y obey the reverse triangle norm bound on their area cross products,

    |X-X0| <= (|V-O|/2)|W-W0| = epsilon l0/l,
    |Y-Y0| <= (|V-U|/2)|W-W0| = epsilon l1/l.

Critically these bounds involve only the THREE ALREADY FIXED triangle edge lengths, and not the potentially arbitrarily large length to W or W0. They hold even if t diverges. Let m be the strict margin of the actual three nonzero areas, namely the minimum of X+Y-b, b+X-Y, b+Y-X. Whichever of the three saturated equalities holds for b,X0,Y0, the corresponding actual triangle defect is bounded above by the sum of these two errors. Therefore

    m <= epsilon (l0+l1)/l,
    epsilon >= m l/(l0+l1).                            (1)

No assumption on the diameter of the neighboring tetra, no small perturbation expansion and no nondegeneracy condition on the new tetra were used. For the actual other face areas X=Y=a_f>b, m=b. The preceding real regular metric reconstruction has all shared triangle side lengths bounded uniformly between c sqrt(J) and C sqrt(J) independent of B,C in the genuine macro boxes, so l/(l0+l1)>=c/(2C)>0. Consequently the necessary area of the previously zero face is at least c' J. This holds on each of the four physical adjoining cells individually, on both halves, and even if one tries to rescue the local metric by divergent neighboring lengths. A soft deformation of the three strict positive areas by o(J), or of the prescribed regular triangle shape in its compact nondegenerate scaled neighborhood, preserves the same bound with a smaller constant: m remains >=c J and the three fixed edge length ratios remain uniformly regular.

Thus the zero face cannot be repaired by fixed spin, o(J) spins, or vanishing relative area perturbations at those locations. The **actual missing adjacent faces must become macroscopically excited** if the genuine local matched tetrahedron pair is to survive in a globally metric cap. This is a physically meaningful obstruction beyond a statement that the existing proof does not extend. It is consistent with the nonzero genuine gauge-invariant trivalent intertwiners; their closure data describe a different degenerate polygonal flux geometry and are not the face data of a finite tetrahedron. The exact area-eigenvalue convention gives the same margin and shape ratio; any common area units cancel in (1).

## 4. Scope for complete EPRL transfer and further target

The preceding full unmeasured positive transfer into this physical color family remains mathematically unchanged; indeed the new certificate characterizes why even its directly matched regular two-cell patch cannot predict a smooth global cap. The four neighboring formerly zero triangles per half are genuine physical face locations, not an arbitrary new set of labels. Activating them changes the star construction and its forced common-radial proof; one must separately control the resulting real integrated amplitudes and their shape transport. We have NOT shown that such genuinely new macro colors cannot be transmitted by the true full T, nor proved a limit of their full spectral weight, nor an obstruction to other full boundary metrics or to the model itself. The correct next objective is genuine complete transfer of the extra macro color degrees with matched shape, not refinements of the two-extreme J-exponent alone.

The native stock Lean module NeighborMetricObstruction.lean checks saturation for arbitrary signed projection coordinate, strict area no-zero-face result, exact stability of triangle margin under both face errors, the fixed-triangle epsilon lower, and its macro consequence. It passed directly against the existing MatchedThetaLocalMetric in stock Lean 4.37.1; only standard three axioms. The geometric orthogonal projection and reverse triangle estimates are analytical elementary Euclidean identities, and the replay audits the exact actual shared triangle/zero-face route and label roles. The full unmeasured transfer lower is the previously proved separate result, not assumed in the local purely metric certificate.
