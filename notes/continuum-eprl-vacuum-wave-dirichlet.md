[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Feeding the actual EPRL amplitude geodesic boundary measurements of smooth vacuum gravitational waves

We can now supply the weak-curvature boundary data from an exact, nonflat **four-dimensional vacuum Einstein solution**, rather than prescribe a dimensionless central hinge boost by hand. The result is a local shrinking-cell large-spin probe of the Weyl polarizations, not a claim that a spin-foam network propagates a continuum wave or solves the continuum Einstein equations.

Work in Brinkmann coordinates (u,v,X,Y), u=t−z, v=(t+z)/2, with
    g=−2du dv+dX²+dY²+(a(X²−Y²)+2bXY)du² .
The only independent curvature block is R_uIuJ=−A_IJ with A=[[a,b],[b,−a]]. Its trace vanishes, so Ric=0 exactly. These are real smooth nontrivial locally symmetric vacuum plane waves for any real (a,b)≠(0,0). See A. Harte, [Strong lensing, plane gravitational waves and transient flashes](https://arxiv.org/abs/1210.1449) for the standard Brinkmann-matrix geodesic setup; the particular spin-foam response and all coefficients below are derived here.

## Actual geodesic edges, in two independent spacetime preparations

Take the seven genuine regular boundary reference points P_i of packet 231, place them at hP_i in the indicated coordinates and use their signed squared geodesic intervals from the exact metric. All nineteen boundary edges remain spacelike and in a convex normal neighborhood for h sufficiently small. Form a discrete Dirichlet state using the piecewise-flat boundary tetrahedra with these measured lengths; this prescription does not equate every curved triangle area with its chordal triangle area.

With x_i=(X_i,Y_i), u_i=t_i−z_i, division of each squared interval by h² gives s^0_ij+h² w_ij+O(h⁴), where
    w_ij=(u_i−u_j)²[ x_i^T A x_i+x_i^T A x_j+x_j^T A x_j ]/3.
Indeed u is affine along the true geodesic, the scaled transverse equation is x''=h²(Δu)² A x, and with its two specified endpoints the solution is the affine segment plus O(h²). The first correction to the stationary geodesic action is the integral of the perturbing potential along that segment; no missing kinetic endpoint term arises. The remainder is analytic in h² near zero by the explicit invertible Dirichlet problem or the fundamental-matrix solution. This also applies when Δu=0.

As a physically distinct normal-coordinate preparation, launch each vertex on the geodesic with initial vector hP_i at one orthonormal-frame origin. The squared interval in these coordinates has coefficient −R(P_i,P_j,P_i,P_j)/3, here (u_i x_j−u_j x_i)^T A (u_i x_j−u_j x_i)/3. This follows by integrating the quadratic normal-metric correction −R_acbd x^c x^d/3 on the affine segment, using the antisymmetries of R. The two collections of raw edge coefficients need not coincide; the difference is an infinitesimal shift of the seven boundary sites in the background flat development. Independently contracting both sets of all nineteen edge coefficients with the *actual* EPRL-calibrated stress gives exactly the same value
    U(a,b)=alpha a+beta b,     alpha=5541394529/1219276800, beta=24797/127008 .
This calculation uses neither a nonzero scalar curvature (it vanishes identically) nor a fictional interior source.

## Real shrinking-geometry weak-curvature limit

Let the physical linear cell size h tend to zero while the common spin parameter λ→∞ with λh⁴→L in (0,∞). For instance in area units j~h²/ell_P², this is a simultaneous classical/refinement limit ell_P~h³/sqrt(L); it is not refinement at fixed Planck area. The correction of the full *dimensionless* metric is h²w+O(h⁴), so sqrt(λ) times the boundary curvature coordinate tends to sqrt(L)U. The result of the uncut, unconditioned coarse EPRL amplitude, and separately the two uncut, geometry-conditioned refined outcomes of packets 230/233, is therefore
    |Z_wave/Z_flat| → exp[−(D L/2)(alpha a+beta b)²].
Here D is the previously validated *genuine* response of the chosen observable: coarse D_4∈[.001143492,.001143493], refined centroid D_a∈[.002586088,.002586089], refined second position D_b∈[.002312255,.002312256]. No additional cutoffs are put into the Lorentz group or the physical spin sums. All regularity and parity gaps persist as h→0 in the normalized geometry, and the wave data perturb the squeezed exterior tags by O(h²). At L=16 a pure unit plus wave gives limiting coarse contrast about .82782, versus .99965 for a pure unit cross wave; the nontrivial dependence is on orientation, not on a change of the vacuum Ricci scalar.

One rotated copy of the boundary by π/4 about z has the conjugated polarization pair (b,−a), hence U_rot=alpha b−beta a. The two signed responses have determinant alpha²+beta²≈20.69, so both physical polarizations can be distinguished. The raw modulus from one orientation supplies only U². There is a fully vacuum reference protocol when a sign is wanted for these exact waves: repeat with the same wave profile plus and minus a known tracefree matrix A_ref of the same propagation direction. Both metrics are still exact vacuum Einstein solutions. The logarithm of the ratio of their normalized EPRL moduli tends to −2D L U(A)U(A_ref). Taking U(A_ref)≠0 for each of the two orientations determines the signed polarizations. This compares controlled boundary preparations, not a claim of one-shot observational reconstruction.

The same true curvature K satisfies K/h²→2d U for these sampled metrics. This is a direct bridge between a local continuum vacuum Weyl signal, Regge boundary data and ordinary EPRL transition amplitudes. It says nothing by itself about bulk-to-bulk propagation, the measure on a growing mesh, or the unmeasured twelve-cell sum.

The Lean leaf computes both geodesic-coordinate stress contractions on all nineteen actual edges, the two-probe determinant and the signed-reference identity. The Python replay is independent exact arithmetic. The wave, geodesic boundary construction and large-spin theorem are analytic.
