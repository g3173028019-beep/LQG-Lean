[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A sharp two-flag physical area obstruction if the actual tilted equator's edge metric, not only its h labels, is to survive

Complete-star-cap-metric.md constructs a full nondegenerate cap preserving all h **areas** and all 32 old nonzero spin labels while activating the last four. It deliberately does NOT preserve the old fixed equator's entire length metric. Here is a shape-independent reason why **no change of cap shapes or arbitrary filling of the four missing triangles could satisfy the stronger requirement in the original B range**. Two of the old small faces already obstruct it at leading order. The calculation uses two true nonprojected intrinsic metric tetrahedra; it does not imply a vanishing Lorentzian EPRL coefficient for nonmetric labels or other edge data.

## 1. An exact sharp necessary inequality independent of the four added colours

The two actual flags are (1,3,7) and (1,5,7). Their base triangles meet on matched edge xz=(1,7), and the two actual cap tetrahedra are joined on the entire triangle (P,1,7). Both equator faces AND this shared cap face have the same prescribed area A=a_(1,7), while the other two already prescribed cap faces (P,1,3),(P,1,5) both have area B. Do not specify the remaining faces (P,3,7),(P,5,7) or the common shape. Put x=1 at zero along the matched edge, z=7 at coordinate D>0. Let U=|1−3|=|5−7| and V=|1−5|=|3−7|; these are fixed real reference edge lengths. The axial coordinates of two geometric apexes are s₃=(D²+U²−V²)/(2D), s₅=(D²+V²−U²)/(2D); both are positive in the actual fixed link. They satisfy s₃−s₅=(U²−V²)/D. Their transverse radii are both R=2A/D. In either tetra the *same physical common face* also gives P one axial coordinate t (possibly negative), and this same transverse radius R. The allowed relative azimuths between P and 3 or 5 are otherwise independent, with cosines c₃,c₅∈[−1,1]. No embedding of the two tetrahedra in any particular extrinsic orientation is assumed.

Four times the squared area of (x,P,i) in its own tetra, for i=3 or 5, is exactly

    R⁴(1−c_i²)+R²(t²+s_i²−2t s_i c_i) ≥ R²(|t|−s_i)².

Thus each 2 B_i≥R·||t|−s_i|. The shared number |t| cannot be closer than half their separation to both real s_i. Adding the two inequalities and using equality of the original B colours gives

    B ≥ R(s₃−s₅)/4 = A (U²−V²)/(2D²).                 (1)

For unequal B_i the left hand side may be replaced by (B₃+B₅)/2. This is sharp when the two unspecified other faces may vary: place t=(s₃+s₅)/2=D/2 and choose both azimuth cosines equal to one. Both areas equal the right hand side, but both tetrahedra are planar. In any nondegenerate tetrahedron its first positive R⁴(1−c²) term makes its individual inequality strict. Moreover the planar lower is approachable with two genuine nondegenerate tetrahedra and equal B_i: at t=D/2>0 the squared area in each cell increases continuously and strictly as c decreases from 1 in a sufficiently small interval, so each nearby common target just above (1) can be realized with separate small dihedrals. No claim of global sufficiency is made for satisfying this local lower.

For the actual mirror tilt, normalized by J, the exact squares of D,U,V are 7491/4200,3796/4200,1675/4200 respectively, and A²=1271/16800. Both s_i>0. Accordingly (1) is

    B ≥ (707/4994) A ≈ 0.0389 J > (3/80) J.

The original B≤J/96 is not even close. Since this is a strictly positive ratio gap, subleading length or area rounding cannot remove it. Formally for |one edge length−its scaled reference|=o(√J) on every indicated base edge, area rounding o(J), and the matched base and cap areas equal to leading order, normalized triangles tend back to the same two cylinders and the above bound holds with an o(J) error. The axial coordinate t is uniformly O(√J) when B=O(J) by the displayed cylinder inequality. One may alternatively retain separate cap and base transverse radii R_P,R_i in the Gram formula; the lower becomes 2B_i≥|R_i|t|−R_P s_i|, giving the same limit. Thus the obstruction concerns the leading physical shape, not the tautology that an irrational classical area and an exactly rounded spin can differ at order one. It applies separately if the spin-area eigenvalues sqrt(j(j+1)) rather than j are used.

## 2. A weaker, but partially independent inequality not requiring the matched cap area at all

If the common face area is not fixed, there remains an obstruction on the other four faces. For any local geometric tetra let u=x−i, v=z−i, w=P−i. The elementary inequality |w| |u×v|≤|v| |w×u|+|u| |w×v| follows for w≠0 by decomposing v into components along and perpendicular to w and taking norms in u×v; for w=0 it is immediate. With base area A and side areas F_x,F_z this gives A |P−i|≤F_x |i−z|+F_z |i−x|. The same length |P−1| belongs to both neighboring tetra; its reverse triangle inequalities give U−V≤|P−3|+|P−5|. Write the two old faces on the x side as B and the two remote faces (P,3,7),(P,5,7) as Z,X respectively. Then necessarily

    A(U−V) ≤ B(U+V)+ZU+XV.

In particular the periphery-star choice Z=X requires B+X≥A(U−V)/(U+V)>837J/16000 for the actual scaled link, already greater than the broader box ceiling J/20. With B≤J/96, X≤J/80 and free Z, even this weaker comparison forces Z>3J/50. This does NOT say installing a face that large cures the original problem: once the actual matching face area is retained, (1) makes any such single-face fix impossible. These two constraints distinguish which physical observable would actually need to change.

Verification: FixedLinkCapFaceFloor.lean verifies the ordered-field cylinder-squared-area lower, common-axis sharp floor, planar saturation at both flags, and the four-area inequality from the genuine two local distance bounds. Its independent exact rational replay reconstructs the physical edge lengths using the actual four components of the Lorentzian reference, both true base Heron areas and the strict normalized gap. No global build or spin integral was run.
