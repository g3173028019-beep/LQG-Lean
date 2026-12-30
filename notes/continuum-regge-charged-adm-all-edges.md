[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Same charged 4D Regge geometry, different Maxwell action: all fifteen independent ADM-coupled metric rows pass

The obstruction in continuum-regge-charged-four-slant-obstruction.md
belongs to the simplex-wise four-dimensional Hodge norm of the
fixed dual flux. It is **not** unavoidable for every legitimate
Maxwell discretization on that mesh. Keep exactly the same curved
real Lorentzian 4-simplex lengths, genuine rotation/boost deficits,
and divergence-free RT face data. A spatially canonical Maxwell
Hamiltonian, with clock and shift extracted from the genuine varied
lengths, gives an alternative finite action. Evaluated on the same
static RN/MP exterior, its total Regge–Maxwell metric derivatives
on all seven slants are exactly zero, and on seven space edges and
the time edge are O(h) in cell L² after four-volume normalization.
Thus the same correctly converging tidal geometry can pass or fail a
strong individual-edge test according to the electromagnetic Hodge
choice. These are two distinct actions even at nearby finite off-shell
metrics; this is not a redefinition of the earlier failing one.

## Clock and shift from actual independent Lorentz lengths

In each time slab let v_i be the squared time edge, with v_i<0,
n_i=sqrt(−v_i)/τ. On each spatial tetra let g^−,g^+ be the two
actual edge Grams of its bounding slices. For the directed staircase
slant i(lower)→j(upper) compute
 b_ij = [s_slant−(s_ij^−+s_ij^+)/2 + sqrt((−v_i)(−v_j))]/(2τ).
Fit a spatial covector β to its six measured projections
β(x_j−x_i)=b_ij by least squares with fixed positive reference weights
on this shape-regular simplex. The virtual squared-edge data may be
completely independent; this definition then still makes sense,
is smooth, and is exact on every compatible linear form. It does not
presuppose a static zero shift. For an arbitrary *constant* metric
with timelike coordinate clocks and spacelike slices, the slant length
has square s_ij+2τG_(0a)(x_j−x_i)^a+τ²G_00. Hence β is exactly
the covariant ADM shift and
 α^±=sqrt(nbar_t²+|β|²_(g^±)^(-1)),  nbar_t=(n_0+n_1+n_2+n_3)/4,
is its exact ADM lapse. On the actual curved static prism the *product*
of the two endpoint clock readings cancels the slant term τ²N_iN_j
exactly, so β=0 and α^±=Nbar_t. Choosing the average of their squared
readings instead would produce a spurious shift at varying lapse.

For a purely electric dual flux, the Maxwell Hamiltonian contains
α times its spatial RT energy. The momentum term is the shift times
electric×magnetic field, hence zero in this fixed magnetic-free
sector. Use the symmetric two-slice discretization
 S_m,ADM=−(τ/2) Σ_(slabs,t) [α^− J_t(g^−;L_t^−)
                                    + α^+ J_t(g^+;L_t^+)] ,
 J_t(g;L)=|t|₀ Lᵀ g L/sqrt(det g).
This is the usual fixed-electric-displacement energy with a real
foliation and an explicit assignment to arbitrary nearby independent
metric edges. In a nonzero static electric field the first lapse
derivative in an arbitrary β direction is exactly zero at β=0.
For a truly affine metric, including nonzero shift, the normalization
agrees with the canonical Maxwell action on this magnetic-free
sector. No claim of exact four-dimensional simplicial covariance or
a discretization of the entire propagating Maxwell phase space is
made. Physical flux, spatial Gram, time and label order are all fixed
explicitly, not inferred from the desired on-shell equations.

## Independent four-dimensional metric variations, not only smooth probes

Every slant variation at the base affects this alternative matter
action only through β, and thus gives zero exactly, matching the
seven independently zero gravitational slant rows of the actual
Regge geometry. The single vertical edge enters to first order only
through n_i. With the normalization of the vertical equation in the
vacuum note its matter contribution is exactly
         −2τ n_i ∂_(v_i) S_m,ADM = −(1/4)Σ_(t∋i) J_t .
For horizontal spatial edges, even though a virtual variation can
alter β, its first-order contribution again vanishes. The two
adjoining slabs contribute together
         (1/τ)∂_(s_e horizontal) S_m,ADM = −∂_(s_e) J_N(g),
 J_N=Σ Nbar_t J_t,
evaluated on the original *body-corrected* spatial metric. Combined
with the already established true four-dimensional gravitational
horizontal rows this gives the same normalized force as
E_N−J_N up to O(h). The latter and the solved spatial Hamiltonian
E_N+D_NJ have normalized independent derivatives differing by O(h)
as proved locally in the independent-edges note. All seven limits
therefore vanish on the charged static solution, rather than leaving
a hidden uncanceled body row.

For the vertical equation it remains important not to identify two
different finite matter densities. The exactly solved conformal
constraint at the interior i reads
   K_i+(y_i/2)∂_(y_i)J=0
for fixed dimensionless body coordinates. Independently the ADM
vertical matter density is −(1/4)Σ_(t∋i)J_t. In a frozen constant
metric and constant field the star sums are exactly equal:
at each marked vertex the ordinary Gram formula for the RT derivative
is Lᵀδg L−tr(δg)|L|²/2 in conformal unit scale. The four marked
angle-metric directions sum to 2I, so their energy derivatives sum
to −|L|² (stock 5f892a77 verifies the real Gram entries on all nine
polarized basis pairs). Translating the complete chain star of an
interior vertex sums all marks and all six orders; it yields precisely
minus the per-site uniform energy, also the sum of the 24 incident
one-quarter tetra energies. On the actual data each normalized
positive Gram differs by O(h) from the common local frozen scale, the
solved dimensionless body changes are O(h²), and each flux density
differs O(h) from that common smooth L_i. The true scale derivatives
are smooth functions of those finite data. Therefore
    (y_i/2)∂_(y_i)J+(1/4)Σ_(t∋i)J_t=O(h⁴)
uniformly per four-dimensional internal site before division by h³.
The gravitational time row is K_i+O_(cell L²)(h⁴) exactly as in the
vacuum note. Thus the charged total independent time residual divided
by h³ tends to zero O(h). The exact closed face flux and the earlier
geometric reconstruction still give source-free limiting Maxwell
fields; no exact finite independent variation in every possible
electromagnetic field DOF is claimed.

This comparison supplies a positive charged all-row consistency
example alongside the negative genuine 4D-simplex-Hodge example.
It is not a statement that Hodge choices are physically distinguishable
in their smooth on-shell tensor limits, or that the fourteenth or
fifteenth Regge equation can be silently omitted. The geometric
Riemann curvature remains uniformly bounded as a measure on the
same meshes used for both finite actions.
