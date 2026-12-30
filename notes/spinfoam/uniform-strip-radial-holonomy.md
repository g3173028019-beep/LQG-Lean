[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True radial boost holonomy of the complete original 24-cell Lorentzian length support

The immediately prior construction uniform-star-lorentzian-strip.md produces an actual length-matched 24-cell Lorentzian strip, all five tetrahedra of every simplex spacelike, both exterior metric caps regular, and precisely integral physical radial areas. We now compute the real normal-plane transport at every one of its fourteen genuine internal radial hinges. In this particular equal-cap length geometry all fourteen have strictly nonidentity proper boost holonomy, with absolute rapidity an exact sum of four or six positive geometric contributions. Its causal cone arrangement has four or six distinct timelike sectors per normal disk, rather than the two of a causally regular Lorentzian conical hinge. This gives a true four-dimensional curvature/causal characterization of the positive length support, not merely its boundary curvature labels, and does not purport to classify arbitrary other bulk geometries or the full EPRL amplitude.

## 1. Normal Gram and one positive local boost

At any actual flag, denote its equator triangle vertices by v,w,y. All three P,Q apex spoke squared lengths, common P-Q squared length 4S, equator triangle, and time parameter T=T_e>0 are exactly as in the preceding Lorentzian construction. Put v at the planar origin, q=p_e-v, t=|q|², and alpha=t-T²=|P-v|²-S>0. The physical spacelike radial hinge H=(P,Q,v) spans the orthogonal normal spatial coordinate z and the vector U=(T,q) in the (time,plane) coordinates, of squared norm alpha. For an equatorial vector k=(0,k_plane) from v, its projection to the actual Lorentzian normal plane N=H^perp is

    k_N=(0,k_plane)-((k_plane·q)/alpha) U.

The normal-plane inner product on the two rays of the sides (P,Q,v,w),(P,Q,v,y) is therefore

    g_N(k_N,l_N)=k_plane·l_plane -
                    (k_plane·q)(l_plane·q)/alpha.

Each of these two rays is nonzero spacelike by the positive definite tetrahedral metric already proved. Write W=w-v, Y=y-v, and let M be their planar 2x2 Gram, det M=(2a_e)². Their normal 2x2 Gram is M minus the rank-one outer product of (W·q,Y·q) over alpha. Since W,Y are a planar basis, determinant update gives

    det G_N = det M * (1-t/alpha)
            = -(2a_e)² T²/alpha < 0.

This is also obtained by direct expansion using the inverse planar Gram identity, recorded in the Lean leaf. It independently establishes the two projected rays are a true Lorentzian basis.

The foot projection of the actual cap P is in the STRICT interior of this triangle: the positive barycentric weights were verified in the preceding note. Therefore q is a strictly positive linear combination of W and Y. Its projection q_N is the same positive linear combination of W_N,Y_N, and its exact squared norm is t-t²/alpha=-t*T²/alpha<0. Its time component in the actual local coordinates is -t*T/alpha<0. Thus this positive ray span contains a strictly past-pointing timelike vector in the local t convention. In a two-dimensional Lorentzian plane two spacelike vectors in the SAME spacelike cone (same sign of spatial component) have all positive linear combinations spacelike: |space|>|time| is a convex cone there. Since this positive combination is timelike, the two spacelike rays must instead lie in OPPOSITE spacelike components. Their convex sector crosses the entire past timelike cone, with two null rays in its interior and no future timelike direction. This establishes the actual wedge type from geometry, not from an arbitrary choice of area phase.

Let e_W,e_Y be the unit vectors along these actual rays. Define chi>0 by

    cosh chi = -g_N(e_W,e_Y)>1,
    sinh chi = 2a_e*T / sqrt(alpha*g_N(W_N,W_N)*g_N(Y_N,Y_N)).

The second formula follows directly from the negative Gram determinant; the strict opposite-cone orientation gives the sign in the first. An alternative length-only formula uses the exact previously defined squared cap altitudes h_{P,vw}² to the lines of the equator edges, since

    g_N(W_N,W_N)=|W|² (h_{P,vw}²-S)/alpha.

Indeed the planar distance squared from q's foot to that line is h_{P,vw}²-h_e²; subtracting T²=S-h_e² gives the displayed expression by resolving the projection parallel/perpendicular to W. Hence

    sinh chi =
      2a_e*T*sqrt(alpha) /
      (|W|*|Y|*sqrt((h_{P,vw}²-S)*(h_{P,vy}²-S))).

All ingredients are the actual metric data assigned to the original cell, not a separate approximate tetrahedral normal. For the interior normalized compact length boxes and the exact integer-spin perturbations of the last construction, each positive dimensionless sinh chi stays bounded above and below by finite strictly positive constants. The boost contributions do not vanish with J. At a middle v=i the two edge heights are both H²; at a peripheral vertex one is H² and one is x_e+u/4, which gives directly computable forms even though they need not be equal.

## 2. Genuine face transport and alternating rapidity signs

The preceding strip geometry supplied a consistent time orientation in the open cells and through their common spacelike facets: reverse the local future direction when passing between odd and even flag permutations. For a particular traversal of one cell's radial sector, let e=e_W be the first actual unit spacelike ray and f its unit future timelike orthogonal vector in N according to this global cell future convention. There is a unique signed rapidity theta with

    e_Y = -cosh(theta) e + sinh(theta) f.

Its sign is exactly the future/past sign of the timelike cone between these positive rays, as a positive linear combination has f component with the sign of sinh(theta). Its absolute value is chi>0 computed above. Reversing which of the two side rays is listed first does not change this sign: the positive cone they span is the same. For the local coordinate future direction the cone is past and theta<0, by the strict positive-combination calculation. Thus with the consistent alternating global future convention, the signed thetas of consecutive cells alternate in sign.

The unique unit future timelike vector orthogonal to e_Y in this cell is

    f_Y = -sinh(theta)e + cosh(theta)f.

Accordingly the actual change between real normal bases of the two incident side tetrahedra is the 2x2 matrix

    B(theta) = [[-cosh theta, -sinh theta],
                [ sinh theta,  cosh theta]]
             = Lambda(-theta) diag(-1,1),

where Lambda is the ordinary proper, time-oriented boost. Crossing a common spacelike side tetrahedron identifies its two actual H tangent directions (P-Q,v), its unit normal WITHIN the tetrahedron pointing into that side facet from H (the shared equator ray), and the unique future timelike normal in N to that ray. The latter identification is the time-orientation-preserving side isometry. Thus the normal bases from adjacent cells are genuinely identified at the common side; there is no missing undetermined sign or projection there. Around the actual hinge, parallel transport in the piecewise-flat metric is the product of these changes (or its inverse, according to transport convention). Each matrix reverses the spacelike axis orientation because the physical rays are opposite; every two multiply to the proper boost

    B(theta_1) B(theta_2)=Lambda(-theta_1+theta_2).

For an even sector cycle with alternating theta signs it follows that the absolute proper-holonomy rapidity is EXACTLY SUM(chi_j), not the alternating sum of unsigned magnitudes. This is positive regardless of cancellation possibilities in unrelated spin-foam dynamical amplitudes. A change of starting side or inverse traversal only conjugates/inverts the holonomy, leaving its absolute boost and trace invariant.

## 3. The actual hinge valences, curvature and causal cone counts

The original flags are all 24 permutations of the four-element set. A fixed rank-r equator vertex v occurs in exactly r!*(4-r)! flags. Around the common radial hinge P-Q-v these flags are joined by the two adjacent-swap generators not changing this rank-r element of the chain. For r=2 the two generators commute (adjacent position exchanges s_1,s_3), so its connected four flags form a true four-cycle. For r=1 or 3 the two relevant adjacent transpositions generate the ordinary S3, with the Cayley graph a six-cycle. Each side is the true common tetrahedron with its genuine vertexwise identification. Thus the same alternating parity used in the full cell/facet domain indeed alternates along each physically relevant hinge cycle.

There are six middle radial hinges and eight peripheral radial hinges. For each H, its genuine real proper normal holonomy has absolute rapidity

    Xi_H = sum_(actual 4 or 6 incident cells) chi_cell > 0.

In particular the proper normal-plane Lorentz trace is 2 cosh(Xi_H)>2. This differs strictly from flat transport; the hinge is not merely a nonzero boundary dihedral angle or a classically flat link-spin graph. Extending by identity on H itself gives spacetime tangent holonomy trace 2+2cosh(Xi_H)>4. Uniform interior estimates give a strictly positive lower for Xi_H, independent of J in the chosen compact family, so this is not a small curvature deficit that automatically disappears under the uniform spin scaling.

There is a distinct causal limitation specific to THIS constructive equal-cap filling. Each actual cell wedge at a radial hinge is a convex sector with exactly two null rays and one complete timelike cone because the equator foot lies inside its triangle. Across facet boundaries the identified rays are spacelike. Consequently the normal disk of the glued four- or six-sector hinge contains respectively eight or twelve distinct null directions, with four or six separate timelike sectors (alternating future and past), rather than the four null rays and two sectors of a causally regular isolated Lorentzian conical hinge. This is a direct count of actual geometric sectors. It does not assert closed timelike curves elsewhere, failure of the time orientation on the regular part, or a no-go for causally regular Lorentzian geometry in the original strip with different boundary data. It does warn against interpreting this particular complete positive-area length construction as a smooth causal Einstein evolution, or treating positive ordinary spin-domain support as proof of a causally regular classical saddle.

The original model has independently summed radial spins and other nonmetric shape sectors, and its existing exact unmeasured even-depth positivity is not reduced to this one length configuration. No assertion of vacuum Regge edge equations follows just from nonzero individual hinge boosts, and no assumption about stationary-phase selection/cancellation of the full original amplitude is made. This new result gives the actual curvature and causal type of the concrete Lorentzian filling that was established positively, preserving exactly the original model and labels.

Verification: UniformStripRadialHolonomy.lean contains the cleared-denominator actual normal Gram determinant, strict timelike projection algebra, two-side normal frame composition and four/six-sector rapidity addition. The explicit piecewise Lorentzian geometry, normal orientation and physical adjacency arguments are above. Stock Lean receipt pending in this read-only lane; no full build, noncompact cutoff, or external paper-correction.
