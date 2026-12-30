[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The rotating slice: independently measured signed Wilson curvature and intrinsic Ricci generation

Use the actual inhomogeneous positive-frequency family and the orientations of `ks-qsd-inhomogeneous-rotating-shear-and-magnetic-weyl.md`. Previously the magnetic Weyl tensor B was inferred from differences of the signed extrinsic K. There is a genuinely different route: collect the actual older, shared holonomies around a mesoscopic loop, then subtract a local cofactor measured from independent open-link readings. This also predicts a spatially varying intrinsic Ricci tensor *rate*, independently recovered from proper-time inner metric currents.

## A mesoscopic Wilson loop built only of original links

Fix one of the periodic BCC tetrahedron types and material axes i,j. On the universal cover, choose finite paths in the connected original dual graph from its representative to each of its three unit-cube translates. Use translated copies concatenated along each side and precisely reversed paths on opposite oriented sides of a square of material side s=M times the coordinate cube spacing. For spatially varying W the old dual centres are not exact cubic translates in Cartesian space, but the vertices of each translated path stay O(ell) from their designated material copy; each template contains O(1) links of length O(ell). Fix base at the actual starting tetrahedron. The path uses O(s/ell) true older shared links. Their product is the gauge-covariant based loop; record its adjoint rotation in the genuine polar frame of that tetrahedron, or trace with each of its three intrinsically referred oriented area axes. The skew vector ax(M)=(M32−M23,M13−M31,M21−M12)/2 keeps the sign of a small rotation, unlike trace alone.

Each prepared shared old link approximates smooth continuum A transport along its actual segment to O(ell²) in norm. Products of orthogonal matrices telescope isometrically, accumulating O(s ell). A template transport can be replaced by the smooth transport along its chord with O(ell²) error: after subtracting the constant coefficient A at one endpoint, each smooth line integral remainder on the bounded zigzag is O(ell²); ordering terms are also O(ell²). To compare a line of these chords with the desired straight material side, insert short connectors to its nominal lattice sites and telescope them, using loops of O(ell) diameter and O(ell²) holonomy. The connectors at the four corners cancel except one near-identity change of base frame. This yields the same O(s ell) error, not an uncontrolled O(s). Continuum small-square expansion therefore gives, with a fixed common orientation,
 
    ax(M_ij)/s² = F_ij(A;x) + O(s+ell/s).

This does NOT divide an uncontrolled elementary O(ell²) error by ell²; take ell/s→0 first. The loop and the separate signed K/triad readings are bounded finite graph observables at each fixed mesh. All their initial preparation errors can be made smaller than any chosen power of s at that mesh by the true regular-spin/depth transfer. No uniform finite-spin cutoff across growing meshes is assumed.

## A Wilson-only magnetic term after subtracting the signed K cofactor

At this initially flat slice Gamma=0. For cyclic pairs (i,j) normal to l, with the stated orientation and the spatially symmetric K,
 
    (*F)_la=gamma B_la+gamma² cof(K)_la .
    
The quadratic term is the Lie bracket of two connection rows, not part of the magnetic Weyl derivative. The earlier intrinsically referred open-link normal twists, divided by their actual displacements, independently give signed K to O(ell). Thus measured (*F−gamma² cof K)/gamma tends to B as extracted from actual closed Wilson circulations. Reversing k at x=0 keeps K and both cofactor and Hamiltonian density identical but reverses B: the measured difference between the two Wilson densities is 2 gamma B. For the stated frame B_yy=−u H_* k and B_zz=u H_* k at that point. This distinguishes the helicities without using differenced reconstructed K as the definition of the first reading.

## Independent curvature production from the actual inner metric velocity

On an exactly flat Cartesian initial metric the linearization of three-dimensional Ricci in the direction dot q=2K is

    dot Ric_ij=partial_i partial^p K_pj+partial_j partial^p K_pi
               −Delta K_ij−partial_i partial_j theta .

Here div K=0 and theta is constant, so dot Ric=−partial_x² K. The input on this route is the true proper-time six-component inner Gram velocity from the selected QSD/clock state, converted to dot q in the independent coframe; it is NOT the prepared older Wilson product. In the same signed conventions curl B=−partial_x² K. Thus the curl of the older Wilson-minus-cofactor readings coincides with the Ricci rate reconstructed from the intrinsic metric response. At x=0, dot Ric_yy=−dot Ric_zz=u H_* k², and everywhere |dot Ric|²=2(u H_* k²)² while its trace is zero. A scalar-curvature meter alone misses this effect.

One compatible hierarchy is old ell~n^-25, current box side b~n^-1, Wilson side s~n^-1/2 and independent spatial difference r~n^-1/4 (round lattice lengths to nearby integers). The curl of the Wilson magnetic estimator has error O(r+(s+ell/s)/r), and the second stencil in the box-averaged dot q has O(r+b/r²) systematic error and O(n^-11/r²) rms contribution from each current. Finite stencils and the previously proved joint box control suffice. Thus both comparisons survive their finite differences while the elementary plaquette ambiguity is harmless. This is a prepared initial-jet and spatial curvature identity on a real selected homogeneous-matter clock sector. It is not finite-time wave evolution or a separately sharp microscopic Regge deficit.

`KSQSDRotatingWilsonRicci` checks the small algebraic identities and consistency of scale exponents. The accompanying symbolic check verifies the entire component matrices, the cofactor bracket, curl, and norms. The mesh transport estimate and true graph state/measurement transfer are analytic.
