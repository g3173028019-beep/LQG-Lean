[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A physical-time Regge stability transition that is not any spatial Delaunay flip

The previous three-tetrahedron edge had omega² equal to 2 divided by a single signed circumsphere power. That equivalence fails for an ordinary four-tetrahedron spatial edge. A flat, convex six-vertex cavity has a stable oscillation, an exactly missing time-evolution row, or an exponentially growing linear solution, all **in the same strict spatial in-sphere sign chamber**. No five of the six vertices are co-spherical at the transition. This is about a timelike-boundary, fixed-spatial-mesh Regge regulator, not a vacuum instability of Einstein GR.

## A clock and a proper distance on original edges

The caps A,B lie at spatial coordinates (-a,0,0),(a,0,0). The four ring vertices are (0,±R,0),(0,0,±S), with a,R,S>0, R≠S. Triangulate the convex hull by the four tetrahedra about AB. Staircase each tetrahedral prism into four Lorentzian 4-simplices with A,B first; use a physical interval with step d, and take d local to the non-null chamber about 0. Wall rods, original temporal verticals and slants are specified exactly as in the previous real-time cavity. Both apex clock lapses are one. The two x-ring lamps have lapse 1-px, the two y-ring lamps 1-py. At each step only the lower/upper AB squares and its temporal slant b are free. Time gluing varies every free interior square; there is no lapse or shift equation discarded. The readout AB is the marked intrinsic shortest distance on the cap for small symmetric perturbations: the piecewise affine axial height is compatible, has norm one on each cell and attains its bound on AB. The sources are specified wall metric variations, not matter.

Put D=R²+S²-2a², L=(S²-a²)px+(R²-a²)py. In squared length variables the exact flat step Hessian with rows and columns (s0,s1,b), multiplied by 8RSad, is

    [[D-d²,     0,   -D],
     [   0, D-d²,   -D],
     [  -D,   -D,   2D]] .

The first-order drive adds 2d² L to both normalized endpoint rows and zero to the diagonal row. This includes the actual variation +2d²p at a driven vertical and +d² times the sum of endpoint drives at a slant. There are sixteen original 4-simplices/time step. The companion computes the full symbolic 3-by-5 signed Schlaefli derivatives in a true wedge, not an oscillator fit. The result is invariant on exchanging which ring radius comes first if the two clock columns are exchanged. All four wedges therefore add. In particular the lower-dimensional groups of hinges with spatial projections ABC_x and ABC_y contribute (R²-a²)/(16RSad) and (S²-a²)/(16RSad) to the raw diagonal self-row per wedge. Both are nonzero at the transition; their cancellation, not a single locally degenerate tetrahedron, kills the evolution.

For D≠0 the physical diagonal equation sets b=(s0+s1)/2 in perturbations. Write x=delta(l)=delta(s)/(4a). The force is F_l=-4a/(RS), the (proper-length) kinetic weight K=aD/(RS), the external force 2L/(RS). The exact physical discrete field equation uses the centered second difference and the average of L over the adjacent two slabs:

    aD * (x[n+1]-2x[n]+x[n-1])/d² = -4a*x[n] + 2*avg(L).

Thus omega²=4/D in the physical-time limit. D>0 gives an oscillator for sufficiently fine time steps; D<0 gives a real growing/decaying pair, with the finite d multiplier tending to exp(±2d/sqrt(-D)) at leading order. At D=0 the exact original diagonal row is identically zero but the horizontal row is nonzero. The proper length is pinned to avg(L)/(2a). A common wall drive vanishes there, but an antisymmetric drive remains. In particular R=1,S=7,a=5 gives x=(12/5)avg(px-py), at every admissible step. No gauge interpretation of the free first-order slant, or finite-amplitude nonlinear instability, is claimed.

## Why no Delaunay test detects this transition

A circumsphere through A,B and one ring vertex of each type has axial center zero. The powers of the two corresponding opposite missing vertices are 2(R²-a²) and 2(S²-a²). For 1=R<S=7 and a=4,5,6 these remain strictly negative and strictly positive, respectively. Yet D is +18, 0, -22. Any putative sphere through A,B and three ring points contains an opposite ring pair, forcing a²=R² or S². Any sphere through four ring points cuts the equatorial plane in a circle, which would force R=S. These exhaust choices of five, so none crosses co-sphericity. The positive/negative sign assignment is identical for every five-point in-sphere circuit throughout 1<a<7; the fixed coplanarity of the four equatorial points is harmless. The strictly Delaunay diameters a<min(R,S) stay on the stable side; it is the converse and the identification of the switch that fail. Actual pulse readout detects this in one and the same coarse spatial triangulation.

## General convex planar equator

For any strictly convex projected n-gon y_i around the origin at a common axial coordinate z0 measured from A=0 to B=l, set d_ij=|det(y_i,y_j)|, c_ij=y_i·y_j, r_i²=|y_i|² and
 W_i=sum_{j=i±1} (1-c_ij/r_i²)/d_ij.
It equals det(y_i-y_prev,y_next-y_i)/(d_prev,i d_i,next)>0 in positive orientation. Summing the generic raw staircase identities in continuum-regge-realtime-delaunay-circuit.md sector by sector gives leading slant self weight sum_i W_i(r_i²-z0(l-z0))/(8l), with the two endpoint mixed weights in proportions (l-z0)/l and z0/l. Independently the static force derivative is -z0(l-z0)sum_i W_i/l. Consequently, wherever that kinetic weight is nonzero,

    omega² = 2 / (sum_i W_i r_i² / sum_i W_i - z0(l-z0)).

This is a weighted mean of the entire original link, not local empty-sphere powers separately. The exact finite-step singular assertion above was derived only for the explicit orthogonal four-ring star. Lean checks cleared elimination, sign/wall/sphere certificates; exact SymPy checks signed simplex Gram contractions for arbitrary symbolic R,S,a,d; the interpretation and general polygon limit are analytical. This neither assumes a spin-foam amplitude nor supplies stability for an arbitrary evolving triangulation.
