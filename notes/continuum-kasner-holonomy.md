[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Curvature of actual Regge solutions: six hinge holonomies → Kasner Riemann

This extends the exact solutions (not samples) of
continuum-kasner-discrete.md for the classical 4D Lorentzian prism
model of [Gentle 1208.1502](https://arxiv.org/abs/1208.1502).
Convergence in positions and first derivatives is NOT enough by
itself to conclude that directly measured curvature converges.
The measurements below use the circular or boost part of the true
holonomy around a single hinge, divided by the area of the projected
vertex-barycenter dual. At a common proper-time node all six resulting
diagonal sectional curvatures converge to the physical Kasner values,
with error O(n⁻²+h₀²) on compact regular intervals, without requiring
h₀ comparable to 1/n. This is a dual-cell curvature density;
the literal pointwise curvature inside each flat prism is zero.

**The dual.** In each adjacent 4-prism use the arithmetic mean of
its vertices (not a volume centroid). Split the dual sector into
two triangles joining hinge barycenter, incident 3-face barycenter
and prism barycenter. Orthogonally project each triangle to the
normal plane of the hinge; this is preserved by the isometric
gluing along common boundary faces fixing the hinge. Sum the
projected spacelike areas or timelike proper areas. These explicit
convex prism subdivisions link the physical hinge once. No special
circumcenter or acute/Delaunay assumption.

### The three circular readouts (spatial Riemann sections)

In a slab write v_i=(q'_i−q_i)/h, b_i=v_i/(2n),
a_i=qbar_i/(2n) for the two axes j,k normal to the timelike hinge,
and r²=1−b_j²−b_k². The two normal vectors, relative to locally
outward spatial axes, are (b_j,e_j),(b_k,e_k). Their Gram matrix is
G=[[1−b_j²,−b_j b_k], [−b_j b_k,1−b_k²]], det G=r².
A same-midtime transverse displacement (0,x,y) projects to normal
coordinates G⁻¹(x,y), since its pair of scalar products with the
two normals is (x,y). The projected area factor is therefore
sqrt(det G) det G⁻¹=1/r. The two barycenter triangles in a prism
make a coordinate rectangle of area a_j a_k; there are four such
sectors with identical geometric area. Dividing the actual circular
deficit by the resulting area gives exactly

 A*_{jk}=qbar_j qbar_k/(n² r),       δ_{jk}=4 atan(z),
 z=b_j b_k/r,
 k_{jk}=δ_{jk}/A*_{jk}
       =[v_j v_k/(qbar_j qbar_k)] [atan(z)/z].

At z=0 the last bracket is 1 by continuity. Thus the kinematic
error *at a given finite-prism state* is O(n⁻⁴), not O(n⁻²);
using an unprojected coordinate area would miss this boost/area
cancellation. Indeed |1−atan(z)/z|≤z²/3 for real z, and z=O(n⁻²)
on our regular phase tube. At the slab midpoint the midpoint
Hamiltonian equations give the GR q and v up to O(n⁻²+h₀²),
so the complete dynamical spatial readout converges with that
latter order to (qdot_j/q_j)(qdot_k/q_k).

### The three boost readouts (tidal Riemann sections)

At a joining spacelike hinge normal to the axis i let q=q_i(t_k),
a=q/(2n), u_±=h_±/2, b_±=v_{i,±}/(2n). Its exact boost is
δ_{0i}=2[atanh(b_+)−atanh(b_−)]. The normal plane is just
Minkowski (time,x_i), since the hinge is spanned by the OTHER two
spatial axes. In the future half-slab the two barycenter triangles
per sector have vertices tip=(0,0), lower face=(0,−a),
prism=(u,−a), wall=(u,bu). The future two neighboring prisms thus
contribute 2au+b u². For the preceding half-slab use outward time
and replace b by −b_−. Each triangle has positive absolute proper
area since a>0 and a+b u>0 (the halfwidth at midpoint), even at
arbitrarily small h relative to the mesh. The full result is

 A*_{0i}=2a(u_++u_−)+b_+u_+²−b_−u_−²
        =[q(u_++u_−)/n] [1+O(h₀²)].

The latter estimate uses b_+−b_−=O((u_++u_−)/n) and
h_+−h_−=O(h_−²) for the actual adaptive strut solution. This
also shows that simply assuming cancellation between independently
bounded neighboring errors would not suffice. At the SAME spatial
endpoint phase (q,p), previous and next slab velocities are exactly
V(q,p,−h_−) and V(q,p,h_+) for the smooth common discrete endpoint
Legendre map. Its derivative at h=0 is half the true acceleration:
differentiate the fixed-endpoint momentum p=L_v(q+hv/2,v)−h L_q/2
to get 2 L_vv V_h=L_q−L_vq v. Taylor-expanding the two evaluations
about zero gives, for ℓ=u_++u_−,

   v_{i,+}−v_{i,−}=ℓ qddot_{i,s}(q,p)+O(h₀² ℓ).

The quadratic term factors (h_+−h_−)(h_++h_−); cubic errors are
O(h₀² ℓ) even for nonconstant clocks. The difference of atanh
picks up 1+O(n⁻²) by its derivative, uniformly including zero tidal
acceleration. Hence the **observed** δ_{0i}/A*_{0i} tends to
qddot_i/q_i with simultaneous error O(n⁻²+h₀²). This is the
timelike sectional curvature; the lowered orthonormal electric
component R_{0i0i} has the opposite sign in signature (−+++).

### Invariant at a common node, not six staggered samples

The three rotations live at the adjoining slab midpoints, the three
boosts at the joining node. For each spatial pair interpolate its
two circular readouts there with weights u_+/(u_++u_−) on the past
and u_−/(u_++u_−) on the future one. This cancels the linear time
shift without changing the error bound. Bianchi I has no magnetic
components in its homogeneous orthonormal frame. The reconstructed
4 Σ_{six sections} k² converges at order O(n⁻²+h₀²) to

 R_abcd R^abcd = (4/t⁴)[Σ_i p_i²(p_i−1)²+Σ_{i<j}p_i²p_j²]
                = −16 p₁p₂p₃/t⁴.

In particular p=(−1/3,2/3,2/3) gives 64/(27 t⁴), positive; getting
a zero Ricci scalar alone would not distinguish it from flat space.
This is a discrete measurement of NONZERO vacuum curvature from the
true Lorentz holonomies, not insertion of a known Kasner invariant
in place of them. The definition extracts diagonal reconstructions
with the cell symmetries, not a claim that there is a smooth pointwise
Riemann tensor in a flat cell or control at the singularity.

Fresh stock Lean ReggeKasnerHolonomyCurvature 3ed58525: real
normal-plane projector and Gram area, exact deficit/area cancellation,
two-sided timelike barycentric area, adjacent lapse/Taylor cancellation,
staggered readout, determinant/invariant identities including the
nonflat coefficient. The geometric and uniform analytic convergence
argument above relies on the previously solved constrained trajectory
and is not completely kernel-checked.
