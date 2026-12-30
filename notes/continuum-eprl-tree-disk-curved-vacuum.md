[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A true curved Lorentzian three-branch Regge/EPRL vacuum with coupled independent physical lengths

CP16 continuum #339. This is the actual geometric and dynamical counterpart of #338's original complete bare tree-disk amplitude theorem. On its true degree-three D*C6 example, construct an admissible embedded flat Lorentzian reference with all tetrahedra spacelike; prove the exact 3-by-3 Hessian invertible; give a single true exterior edge source that drives all three actual free interior lengths and every one of 22 interior curvatures; use the real analytic IFT for the genuinely nonlinear vacuum. The same original complex spin-foam reconstruction from earlier work now gives a full independent-variable complex stationary point inside the complete unmeasured amplitude already proved on exactly this native complex. This is not the result of three independent copies of a single-boundary saddle, nor a replacement EPRL dynamics.

## The admissible flat reference is a true embedded four-ball

Let g=diag(-1,1,1,1), and epsilon=1/1024. Choose a two-plane P of points (epsilon x,x,0,z) and Q of points (0,u,v,0). Each plane is strictly spacelike: induced first plane metric is diag(1-epsilon²,1), and the second has Euclidean metric. They are complementary as real linear subspaces of Minkowski four-space; indeed a point in both has epsilon x=0, z=0, hence all coordinates vanish. Their sum has Lorentzian signature, not an orthogonal sum of Riemannian planes.

Choose the six base polygon coordinates (x,z), in cyclic order,
\[
 (2,1/7),(1,2),(-1,3/2),(-2,-1/5),(-1,-2),(1,-3/2).
\]
The true base triangles are T0=(0,2,4), T1=(0,1,2), T2=(2,3,4), T3=(0,4,5). For the rim polygon coordinates (u,v), cyclic and tagged 6..11, choose
\[
 (2,1/3),(3/4,13/7),(-13/11,8/5),
 (-17/9,-1/4),(-7/6,-12/7),(11/8,-10/7).
\]
Both polygons are strictly convex and contain the origin strictly, verified by exact oriented rational half-plane tests. Each true four-simplex is one of the four base triangles joined to one of the six rim edges. This is a genuine embedded triangulation of the convex free sum of the two polygons in their complementary planes. To see it, decompose any vector uniquely as p+q with p in P and q in Q. Let f_P and f_Q be the nonnegative polygon gauges (the positive radial scale with the polygon as unit ball). The convex free sum is f_P(p)+f_Q(q)<=1. For q≠0, its radial direction picks a unique rim edge except on a common face; writing q=t q_boundary with t=f_Q(q), the remaining p/(1-t) lies in the base polygon, hence one of the actual base triangles. The usual shared-edge ambiguities are exactly common simplex faces. This gives the claimed simplex tiling, without a self-overlap or folded global reference. It is a genuine four-dimensional Lorentzian metric domain in the ambient Minkowski space.

The four-simplices are nondegenerate because their true 4D edge matrices have nonzero determinants. More importantly, the saved exact rational computation checks strict positive Sylvester minors for **every actual tetrahedron** of every simplex. The two complementary spacelike planes do not by themselves guarantee those tetrahedral properties; the explicit check establishes them for this regular finite geometry. All these strict inequalities stay open under sufficiently small length changes. There are 24 true four-cells, 36 exterior tetrahedra, 42 true internal tetrahedra, 22 inner triangular hinges. Three real interior metric edges d1=(0,2), d2=(0,4), d3=(2,4). Every vertex is on the actual exterior boundary, so no internal vertex-placement gauge direction has been frozen. Six center cells have all five of their tetrahedron nodes internal.

## Genuine coupled nonlinear metric equations

Use the actual fixed-boundary signed Lorentzian Regge action and its exterior boundary term. Denote the three inner squared lengths by x=(x1,x2,x3). The true exterior source is the squared length of edge (0,1), increased by s; every other outer length remains fixed. Native incidence has the source in the first leaf only, adjacent to d1, and no source occurrence at the two other interior edge stars. No inner triangle area or inner tetrahedron shape is fixed.

At the flat reference x=x0, s=0 the true signed deficits vanish because of the genuine flat tiling. In a sufficiently small neighborhood all geometric functions on the real oriented branch are analytic, and their actual scalar equations are
\[
 E_a(x,s)=\sum_{t\supset d_a}\partial_{x_a} A_t(x,s)\epsilon_t(x,s)=0,
 \quad a=1,2,3 .
\]
The exact calculation uses the same physical signed normal-plane derivative and Heron factor as #336. For cell row-edge matrix T define G=TgTᵗ, N=[-1,-1,-1,-1;I4], nu=NG^-1 and M=nu Nᵗ. For the native squared-length derivative dG=(du_(0i)+du_(0j)-du_(ij))/2 and D=nu dG nuᵗ, the weighted signed deficit derivative from one simplex at a hinge opposite a,b is
\[
 2|\det T|\left[D_{ab}-\frac{M_{ab}}2
 (D_{aa}/M_{aa}+D_{bb}/M_{bb})\right]
\]
in the sqrt(Heron) weighted convention. At flatness the actual Hessian contribution for an inner edge u on a hinge t with squared side lengths u,v,w is
\[
 \frac{|\det T|}{4}
 \frac{2(u+v+w)-4u}{(u+v+w)^2-2(u^2+v^2+w^2)}
 \left[D_{ab}-\frac{M_{ab}}2
 (D_{aa}/M_{aa}+D_{bb}/M_{bb})\right].
\]
This follows from the same signed boost differentiation and Schläfli identity; every physical normal is timelike by the checked tetrahedra, and the calculation includes all actual cells incident on each true hinge, with the coherent common global sign. No independent-area derivative is substituted for the three length equations.

The exact rational replay constructs the full three-row Hessian against every actual edge squared length, verifies symmetry of the inner three-by-three block K and nonvanishing of its true determinant. Reduction modulo 1000003 gives
\[
 K\equiv
 \begin{pmatrix}
 545539&744184&534406\\
 744184&746125&953962\\
 534406&953962&955055
 \end{pmatrix},\quad
 {\det K}\equiv152200,\qquad
 E_s\equiv(114485,0,0)^t .
\]
All modular reductions are of exact rational values with explicitly invertible denominators. The direct source terms in rows 2 and 3 are zero exactly, by native incidence. Ordinary analytic implicit function theorem therefore provides a locally unique exact real solution x(s) of all three original metric equations, with x'(0)=-K^-1E_s. Its three exact response residues are (587586,1086,611654), all nonzero. For orientation the real numerical values from these exact rationals are approximately (0.812296431593,0.000876609175,0.049536450533). Hence the same single genuine outer source propagates through both other interior length equations; these are bona fide independent coupled metric variations, not independent one-seam copies or fixed lengths.

Evaluating the actual interior signed deficit derivatives along this exact tangent gives nonzero rational values in **all 22 interior triangles**. Their sqrt(Heron) weighted residues (sorted native triangle order, reproduced in Lean) are
\[
 (769239,479737,96618,372789,968174,673797,49824,153374,
  790681,423040,559633,83035,568930,558048,840676,997363,
  909893,852100,914276,540824,895060,338047).
\]
In particular three distinct hinges d1*V6, d2*V6, d3*V6 have residues 96618,423040,909893; their approximate physical weighted tangents are -13.2828261644, -12.8152119820, -500.711025217, respectively. The d2 and d3 hinge derivatives have exactly zero direct exterior-source term, and their nonzero response comes exclusively from the true coupled interior length equations. The strict nonzero derivatives imply that on a common sufficiently small real nonzero s interval, all 22 true physical deficits are nonzero, while all three nonlinear metric-vacuum equations are solved exactly. The Hessian remains invertible and all tetrahedra strictly spacelike there. This is a true native Lorentzian vacuum at nonflat finite geometry; no linearized-flat assumption is imposed at nonzero s.

## Full original independent-variable complex EPRL lift on this same curved complex

The preceding tree-disk amplitude theorem exactly covers this genuine branching D*C6, including the six true all-interior K5 vertex graphs. All inner spin and actual normalized tensor sums exist absolutely with tail K^-6 and exterior-polynomial control; the normalizing physical Gaussian over all actual boundary labels converges with its phase tags. At the chosen small nonzero real s, use actual geometric area centers, actual normalized orientation-compatible unit normals on outer tetrahedra, positive width-sqrt(lambda) Gaussian and actual signed exterior phase tag. No boundary state is placed on any internal tetrahedron or any of the three interior metric edges. Every one of the true internal spins and shared coherent shape coordinates is independent in the original phase.

Apply the previously derived full local original EPRL chart as in #335 and #337. The regular geometric frame/ray equations for all 24 original simplex types solve by the actual analytic implicit inverses. At zero Immirzi the real-Schur loss on matched area/shape coordinates controls distance to the common genuine metric length tangent. The tetrahedral area plus shape data match their actual six edge lengths across the interior tetrahedra; each edge star is finite and connected, and every exterior edge occurs in an actual exterior tetra. The exterior Gaussian and genuine unit normal loss fix only exterior lengths. Thus after the actual full reconstruction the loss kernel is precisely the three physical length tangents. The absence of an exterior tetra at a central K5 vertex is no obstruction to this local geometric reconstruction: its five true shared internal tetra shape data enter its local ten-edge metric chart, all constrained by the same actual neighboring tensors, not fixed externally. The global loss complement is strictly coercive for this fixed regular complex.

Use the resulting invertible transverse complex Hessian Q, and the actual real metric equation E(x,s)=0 with invertible three-by-three K. The transverse complex implicit equations yield the true analytic stationary shift y_gamma(x)=O(gamma). The divided effective metric gradient is E(x,s)+O(gamma); its derivative converges to K at the chosen real root. A second analytic implicit theorem gives x_gamma=x(s)+O(gamma), for sufficiently small fixed positive gamma at this fixed nonzero curvature source. The restored frame/ray variables follow their original equations. Every independent spin, ordinary shared coherent tetrahedral shape, original frame/ray and all three coupled actual metric stationary equations hold together. In particular the complete local original saddle has genuinely nonzero curved components, not a rigid externally input inner geometry. No claim of a real independent-spin stationary point, or of continuation at every Immirzi value, is made.

The actual independent area force q at the real metric root has nonzero components on all 22 interior deficits, and its tangent contraction vanishes by all three native metric equations. Hence its nonzero transverse projection, the Q inverse and the earlier real-Schur coercivity give strictly negative leading critical-value loss (gamma²/2)Re(qᵗ Q^-1 q)<0; the true metric shift contributes O(gamma³). This is the original complex stationary curvature sector on a genuinely coupled multiple-length geometry with full unmeasured pointwise amplitude existence, not a claim of global saddle dominance. The proof establishes finite regular physical geometry and true intra-complex curvature response, not a proper-time propagator, fixed-Planck-scale noncollapsed continuum, or metric limit of every possible branching disk. The remaining scale/coarse-graining problem is substantive and separate.

Lean verifies actual exterior source incidence, complete physical variable counts, the modular determinant and three simultaneous metric tangent equations, separate nonzero transmitted curvature residues and all 22 native nonzero-curvature entries. Exact rational geometry and derivatives are replayed in the saved SymPy script. The analytic nonlinear IFT and original EPRL complex stationary-lift proof are explicitly distinguished from the finite kernel certificate.
