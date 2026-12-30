[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact flip independence of the gravitational rod Hessian on curved homogeneous rectangular backgrounds

The numerically tiny cross-diagonal coefficient B in the orientation
projector is *not* an accidental small-curvature cancellation in one
example. A geometric Schlaefli argument proves B=0 identically in this
sector, independent of the original equations of motion. Curved
deficits, changing clock, unequal lower and upper widths, and distinct
time derivatives and amplitudes of both fibre rods are allowed. At a
spatially homogeneous state the entire transverse rod Hessian of the
original four-dimensional length action is unchanged if **any subset**
of base rectangles flips its spacetime diagonal. This concerns the rod
Hessian, not all metric Hessian components, a general four-dimensional
Pachner invariance, or a finite-amplitude triangulation-independence
theorem.

## 1. Geometry before differentiating

Fix a flat Lorentzian base isosceles trapezoid with horizontal bottom
and top of lengths L,U and central proper height C. Both choices of
base diagonal are the true developed squares of their corner separation.
On each base vertex i prescribe two positive fibre widths Y_i,Z_i.
Use the 12-corner flat product cells over the two base triangles, their
four-simplex subdivision, translated copies around both periodic fibres,
and the genuine boundary angles on the four outer base edges. Write
I_+ and I_- for the two local length-Regge actions with these same
exterior data. They can also be computed by summing the two previously
archived true triangular corner actions: the base rotations, mixed
wall angles, and fixed-intrinsic boundary term split additively by
base triangle. Gluing neighbouring rectangles adds the same exterior
angle conventions on the common base sides; no exterior face there
depends on which of a rectangle's two base diagonals was used.

In particular, allow the widths to have an arbitrary common affine
profile on each original base polygon, one affine function for Y and
another for Z. This is *not* the requirement of spatial homogeneity.
Two linear compatibility conditions characterize it:
  r_Y=(Y_TR-Y_TL)/U-(Y_BR-Y_BL)/L=0, and r_Z=0 likewise.
All four corners then lie on a single affine wall in each fibre sign
sector. Each original 4-cell, before introducing its base diagonal,
is just the single Minkowski polytope over that trapezoid with planar
boundary 3-facets and planar 2-hinges. The two choices partition the
same polytope in its fixed Lorentz space. Internal inserted hinges
have zero deficit; true polygonal 2-hinges have the same signed deficit
on each of their subtriangles. Opposite copies on the periodic fibres
do not spoil this statement: the outward normals of each affine wall
are constant on its facet.

Thus not only I_+=I_- on this affine compatibility sheet, but their
entire **first differential in all independent nodal rod amplitudes**
is the same there, including variations which leave the sheet.
Indeed the summed Lorentz Schlaefli identity expresses each first
variation as its common proper-area variation times the proper bulk
deficit (or boundary exterior angle). For a planar convex quadrilateral
the *sum* of first triangle-area variations is independent of its
diagonal, even when an infinitesimal corner displacement moves the
four points out of their old common plane. Normal displacements do
not affect an induced nondegenerate area to first order; tangential
ones differentiate the ordinary signed polygon area, independent of
partition. A spacelike or timelike induced plane both have this
property. The ordinary convexity and strict causal Gram margins are
those of the original cell sector. All internal supplemental flat
hinges have zero weight and all unchanged primitive exterior faces
agree. This is a statement about the original edge/work variation,
not about assuming the polygons stay coplanar under the perturbation.

## 2. Exact two-jet cancellation

Let H=d²(I_+-I_-) at a spatially homogeneous baseline on that sheet.
The first differential above vanishes along the entire affine sheet;
hence H annihilates every tangent to the sheet even when its other
argument is a completely arbitrary (nonaffine) rod variation. By
symmetry the only possible remaining quadratic is a form in the two
linear normal variables (r_Y,r_Z). Now apply physical x-reflection
through the trapezoid midline. It fixes the baseline and interchanges
the two triangulations while sending (r_Y,r_Z) to (-r_Y,-r_Z).
I_+-I_- changes sign; every quadratic form in those two normals
keeps its sign. Its Hessian must therefore vanish. The argument
applies independently to each original base trapezoid. Perturbing
any two nonadjacent nodes which sit on the *unused* base diagonal
has no mixed derivative: each actual triangle includes at most one
of them. Equality of the two Hessians shows that the *used* oblique
cross derivative must vanish as well. This holds separately for all
four combinations of lower and upper fibre rods Y,Z.

For the transverse-isotropic pure vacuum backgrounds this is stronger
than the previously sufficient O(n^-2) off-diagonal bound: the entire
odd time-cross coupling is real and goes only from site i to the same
site i on the next layer, for every Fourier momentum. There is no
linear drift of a standing wave's spatial phase from the choice of
diagonal. In the measured parity-paired response metric derivative
B_y is instead generally **nonzero**: the deformation takes the
independent oblique square away from its rectangular value and the
flip proof no longer applies. After the reference fundamental
calibration the full-lattice measured momentum weights are exactly
  omega_n(m)=2 pi sin(2 pi m/n)/sin(2 pi/n)
on this curved regular branch, rather than merely approaching this
law as n grows. The raw physical factor before calibration still
depends on the curvature, clock and genuine mixed rod couplings.
The physical-projector strong limit previously proven is unchanged;
the opposite m=n/8 and m=3n/8 high-band weights are now *exactly*
equal (for n divisible by 8) even with curvature. This is an equality
for a genuine response channel, not an assumption of a centered
finite derivative at the start.

## 3. Check the distinction with higher order

The raw Schlaefli derivative test in continuum-regge-gowdy-flip.py
perturbs just one lower-left fibre rod and reads the independent
upper-right conjugate rod momentum from both incident 4D cells.
It includes two unequal fibre scales, unequal slopes of opposite
sign and independently chosen longitudinal expansion, with no imposition
of the LRS or vacuum strut equations. All four cross-rod derivatives
on each of two unrelated fixtures vanish to <1e-49. A further distinct
derivative in a spatial Z tilt of the same actual action is nonzero:
about -0.00047908371382 and +0.00023295454806 in those fixtures.
These are high-precision controls, not directed numerical enclosures
or a claim on the sign for all data. They illustrate why exact
Hessian flip invariance must not be asserted for the cubic interactions;
the analytic proof, not numerical near-zeros, gives the quadratic
identity. Stock Lean ReggeGowdyFlip, compiled source
ae282904b93cd8c580c0944d75e0eb0b261becdfcaa85a076e797202926cd016,
checks the two-normal reflection argument. Real polytope Schlaefli
calculus and boundary-variation attachment are analytic.
