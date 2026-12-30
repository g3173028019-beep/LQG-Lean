[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Why the good Schwarzschild 4D Euler result does not directly extend to charged RN

Use the comparably refined static Lorentzian 4-simplex geometry, the
genuine 4D Hodge norm of its fixed dual flux D_h (action −∫|D_h|²),
and the standard increasing-axis chain order of the spatial
Freudenthal tetrahedra. This gives exactly the 24 chain orders of the
four-dimensional hypercell, with the time step inserted in any one
of the four slots. Despite correct full Einstein–Maxwell tensor and
tidal convergence, all seven independent slant equations need not
vanish on charged data. In particular the 4D **hyperbody** diagonal
has a generic finite normalized Maxwell shear source which cannot be
removed by *any* o(h) uniform relative perturbation of the nearby
edge shapes with the same field interpolation. This obstruction is
to a strong individual-edge discretization statement, not to GR,
RN, or the existence of other convergent solutions or meshes.

## Compute every slant of the genuine four-dimensional Maxwell action

Measure time in the temporary chart t/λ, λ=τ/h fixed, so all four
coordinate increments equal h; the frozen background Gram is diagonal,
(e^(2f),e^(2f),e^(2f),−λ²N²). Every independent squared-edge probe is
δs_r=h² δq_r, normalized Euler coefficient 2∂_(q_r)S/(τh³).
For a unit q_r with r a time slant, consecutive primitive intervals
in each 4-chain have unchanged squares. Its Gram variation P thus
has all four diagonal components zero in the unit step chart.
For a pair of coordinate axes at positions 0≤i<j≤3 in that chain,
 2P_ab=d[i,j+1)−d[i+1,j+1)−d[i,j)+d[i+1,j),
where d[I] is one if the axis subset in that actual chain interval
is exactly r and zero otherwise. This is an identity from the
four squared distances, not a fitted stress assignment. A single
edge on the lattice receives its translated incident simplices;
the translation-invariant frozen coefficient equals the average
over these same 24 permutations (a chain not containing r contributes
zero). All four-simplices have the same frozen four-volume. At a
static electric field the true Maxwell stress has no time–space
cross term; only P_xy,P_xz,P_yz enter the slant contraction. Stock
462e854d checks the 24-chain enumeration for every slant and all
three shear entries.

Let e=(E_x E_y,E_x E_z,E_y E_z) in physical covariant spatial chart
components. Each 4D gravitational slant row is exactly zero by the
trapezoid result. The full normalized matter-plus-gravity slant force
therefore has limit −N exp(−f) M_r·e /3, where the rows M_r are
12 times the average P_xy,P_xz,P_yz:
    xt, yzt       (−1,−1,+1)
    yt, xzt       (−1,+1,−1)
    zt, xyt       (+1,−1,−1)
    xyzt          (+1,+1,+1).
Indeed 2 times the derivative of the fixed-dual-flux action is
−4N exp(−f)Σ_(a<b)P_ab E_a E_b when the diagonals are zero.
The actual tetrahedral flux and 4-simplex metric converge uniformly
to their frozen values at O(h) on compacta and the neighboring star
shifts cost O(h), so the limiting stress count is realized by the
original charged data with that error. Equivalently this is the
leading local response to a single interior edge, not simply an
unconstrained continuum Poynting measurement. At x=y=z>0 for a
charged spherical RN field, E_x=E_y=E_z≠0: all six nonfull slants
have +N exp(−f)E_x²/3, the full diagonal −N exp(−f)E_x². The sign
and nonzero size persist on a small exterior neighborhood. Alignment
along a coordinate axis makes these shear sources vanish; the claim
is explicitly mesh-oriented.

## A genuine obstruction to an o(h) relative geometric correction

Every triangle containing the full hyperbody edge projects, in its
actual 4-chain, to A→k→D with the two legs supported on disjoint
coordinate subsets. At any constant diagonal Lorentz Gram these
legs are orthogonal, even when one is timelike. Its signed area
squared under a hyperbody-square displacement z is proportional to
4uv−z² for the two signed leg squares u,v. Thus the derivative of
*every such triangle's absolute area* w.r.t. that edge at the frozen
metric is zero. This is stronger than cancellation after adding
angles: the whole gravitational Regge Hessian row about the
orthogonal flat lattice is zero, for arbitrary local variations.
The hyperbody null mode in the flat weak-field lattice is familiar,
not a newly claimed discovery; compare the original
[Roček–Williams weak-field analysis](https://doi.org/10.1016/0370-2693(81)90848-0).
Here the Maxwell forcing and the rate obstruction are measured on
the *curved Lorentzian RN/MP construction*.

On this actual starting mesh each normalized shape is uniformly
O(h) from one of those diagonal frozen charts. All hinge types are
uniformly separated from null at fixed sufficiently small λ. Hence
∂_(s_D)A_F=O(h) for all triangles containing D, by scale-independent
shape smoothness. Their actual (signed rotation or boost) deficits
are O(h²) in local cell L² from the preceding estimates; vanishing
types are included. The unperturbed pure-gravity slant Euler row
is exactly zero, not just O(h). Perturb **any** neighboring lengths
with sup |δs|/h²=η≤η₀, preserving nondegeneracy. Actual angle changes
are O(η) uniformly, area derivative changes O(η), and the normalized
gravitational row changes in local L² by at most
         C[η/h + (η/h)² + η].
This follows directly from Schläfli: sum the three products
δ(deficit)(old area derivative), (old deficit)δ(area derivative),
and their product before dividing by hτ~h². The local stars have
fixed valence. No smoothness of the perturbations is assumed. The
metric-derivative Maxwell coefficient varies by O(η) for the fixed
bounded closed flux (also o(1) for an independently o(1)-close
uniform dual 2-form). Consequently η=o(h) cannot remove the
nonzero hyperbody source. On a fixed ball where |M_D·e| is bounded
below this even yields a lower bound c h on the sup relative shape
change needed to make those equations vanish, for some c>0 depending
on the ball and λ. It does not prove an order-h correction exists
or is unique, and does not rule out weaker variational convergence.
In particular the successful O(h²) relative *spatial* body adjustment
works for the earlier 3D system, not for this different 4D hyperbody
row of the genuine Hodge matter action.

## Stronger obstruction: actual unrestricted solutions cannot retain locally bounded curvature variation

There is also a consequence independent of **how fast** a candidate
approaches the old prism lengths. Consider ANY nondegenerate
Lorentzian Regge geometry on this same four-dimensional chain
triangulation whose squared edge shapes divided by h² converge
uniformly, in the fixed chart on a compact RN exterior ball, to the
target's local *diagonal* static Gram. The electromagnetic dual
2-form on each simplex is the fixed RT flux above, or uniformly
converges to the same field. Let α_h be the largest star-wise error
of its normalized edge squares from that common frozen diagonal Gram
on the ball; include the O(h) target variation across a star, so
α_h→0. No derivative estimates and no rate for α_h are assumed.
Choose a smaller ball near x=y=z>0 with charge nonzero. Its normalized
4D Hodge matter force on each hyperbody has absolute value ≥c>0
for all small h: its finite 24-simplex coefficient just computed is
nonzero there, and the local Gram/flux map is continuous uniformly
on this common nonnull set.

If the actual independent hyperbody equations vanished (even merely
had uniformly o(1) normalized residual on this patch), then Schläfli
and the right-triangle property would force on **each** such hypercell
    Σ_(F contains D_C) |deficit_F| / h² ≥ c'/α_h .
Indeed every one of its absolute Lorentz hinge area derivatives with
respect to s_D is O(α_h) by its zero at the frozen Gram, while the
normalization of its Euler row is a fixed factor times h⁻². This
argument uses no small-deficit expansion whatsoever. The same bound
after summation holds from o(1) cell L¹ residual, even without
pointwise residual control. All 4D hyperbody-containing triangles
are internal to their own hypercell, apart from boundary edges of
zero face area. Each true absolute hinge area is comparable to h²
on the nonnull geometry. Summing over ≍h⁻⁴ hypercells in a smaller
fixed four-volume thus proves
    Σ_F area_F |deficit_F| ≥ c''/α_h  → ∞.
A geometry could no longer have *locally bounded total variation*
of the raw four-dimensional Regge curvature. In this chart the
different hinge interiors carry mutually singular tensor measures,
and their correctly normalized sectional projectors have uniformly
nonzero norms at the separated nonnull shapes. Accordingly there
can be no weak-* Radon-measure convergence of the full native
Riemann tensor to smooth charged RN on that patch while satisfying
all these individual rows. Distributional convergence on smooth
tests through arbitrarily large sign cancellations is NOT ruled out.
Our constructed static mesh has bounded curvature variation and
therefore must, and does, leave the displayed independent force.

The conclusion even survives a locally chosen compatible coordinate
reflection of the Freudenthal order. On a cell whose directed axes
are σ_i e_i, the four-body matter coefficient changes the spatial sum
to Σ_(i<j) σ_i σ_j E_i E_j. At equal three components this has
magnitude either 3E_x² or E_x², never zero. Shrinking the fixed ball
keeps that lower bound for all eight sign choices at once. This is
still an obstruction for this orthogonal limiting shape and the
genuine simplex Hodge matter action, not for generic skew meshes,
alternative discretizations, or Einstein–Maxwell theory as such.
