[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The actual finite boundary boost k=1/512 has a curved seven-edge vacuum filling

The small-k existence theorem did not tell whether the specified endpoint mark fell inside its theorem's interval. This is an INDEPENDENT existence certificate directly at k=1/512, using the exact rim source and all 72 nonlinear signed boost wedges. For every sufficiently small positive mesh scale d the actual fixed external metric has a real Lorentzian Regge filling on the 12-cell star solving ALL SEVEN stationary internal edge equations. In the d→0 scaled limit its position and three radial corrections are
  (64 tau,X,b,c)=(0.0772419847874349, -0.00126547272038821, 0.639084263658019, 0.153591246419990),
  (x_A,x_B,x_C)/k=(0.0418016518337475,-0.0146211014480138,0.0123423802579275).
The flat position rods to the four V's are evaluated at this O; the three further squared-length corrections are d² x_i. No interior edge was fixed to its inherited value. This is a nonsingular local saddle solution, not an equality of the metric EPRL and the independent-spin stationary equations. The weak mark and this finite endpoint both have genuine solutions; a rigorous continuation between EVERY intermediate k is not required or asserted here.

For all 19 real interior hinges the limiting absolute deficit divided by its own actual area lies strictly between 0.00147 and 0.03157; the limits include the smooth nonzero quotient for a face whose projected area tends to zero. The previous finite-mark certificate for the barycentric rod values found NO solution in that neighborhood. These results are consistent: the location and the rods here are different, while the external boundary is exactly unchanged.

## Nonsingular equations through the near-null scale

Write D=d², x for the independent radial corrections in squared-length units D and beta for the scaled rim correction. At D=0 the true finite mark gives beta=-4k(1/32+k)=-17/65536; no k-Taylor series is made. In a simplex based at O form the actual Gram P+D B, where P is the planar XY Gram and
  B_ij=-time_i time_j+Z_i Z_j+(xi_Oi+xi_Oj-xi_ij)/2 .
Here xi contains the three x_i and the exact beta only. If u(D) is a tetrahedral determinant divided by D and z(D) is the negative four-simplex determinant divided by D², all are true polynomials in D: obtain their constant and first terms by the multilinearity of the respective determinants, not by sampling d. Denote adjacent tetrahedral values by u,v. The signed wedge angle per triangle area is
  W(D)=sigma asinh(T A)/A, T=2 sqrt(z/(uv)),
with its even extension at A=0. Each sigma is fixed on the same connected real causal chart as a flat development. The area is the actual Gram two-area (A²=det G_f/4). The derivative at D=0 treats beta temporarily as independent: with g=sqrt(1+T²A²),
  W_D=sigma [ T_D/g + (T/g-asinh(TA)/A) (A²)_D/(2A²) ],
  T_D=(T/2)(z_D/z-u_D/u-v_D/v).
For the triangle (O,A,C), A and C have the same XY projection; the exact limiting equation is W_D=sigma[T_D-T³(A²)_D/6]. This is essential; dividing by a small surrogate area gives an unreliable positional force.

For each interior edge (O,j) let F_j(D) be its honest unscaled derivative of real Regge action. Summing W(D) times [s_other1+s_other2-s_j]/16 gives F_j(0) and F'_j(0), with the derivative of the true squared-side weight included. All 72 signed wedges are kept. Three equations are F_A,B,C(0)=0. The time and height position equations use the true flat-rod multipliers:
  G_time=sum_j 2(time_j-tau)F_j(0)/64, G_height=sum_j 2(c-Z_j)F_j(0).
They are the reduced action/D derivatives in w_time=64 tau and c, respectively.

For X or b, simply summing leading edge gradients would GIVE AN IDENTITY even off shell and lose two equations. In fact sum_j 2(X-X_j)F_j(0)=0 identically, likewise for b. To see it, at fixed O join the independent squared-length sources (x,beta) to zero on the straight segment. The difference between the full action and the flat action divided by D is exactly the integral of (x·F_rad+beta F_rim) along the segment. The flat action is independent of O, while these four derivatives and their O derivatives are smooth in D down to zero on the certified causal chart. The rim triangles all have nonzero projected areas here. It follows that the O-gradient of unscaled action is O(D), proving the two leading identities. The genuine limiting planar forces are therefore
  G_X=sum_j 2(X-X_j)F'_j(0), G_b=sum_j 2(b-y_j)F'_j(0).
If beta(D) is the exact marked exterior family rather than its frozen limit, the omitted beta' term in these expressions vanishes by differentiating the same planar identities in beta. The other five leading equations need only beta(0). These seven smooth equations are equivalent for D>0 to all seven physical edge derivatives by the nonsingular four-rod determinant. The two time/height entries and the two corrected planar entries are not redundant.

## Fixed-k validated enclosure and causal chart

The seven unknowns are (64tau,X,b,c,x_A/k,x_B/k,x_C/k). Take the three radial forces divided by k and four position forces divided by k²; k here is a fixed nonzero number. The given script constructs a shared arithmetic graph directly from the edge/cell incidences and differentiates it exactly to obtain their seven-by-seven Jacobian. All final arithmetic is outward dyadic with 352 bits; the only transcendental, asinh, is enclosed monotonically via an integer square root and a range-reduced logarithm with a rigorously bounded atanh-series remainder. The rounded inverse and center need not be trusted. On the complete rational box of radius 1e-32 they satisfy
  ||M G(center)||_infty <1e-55 (actual upper bound 4.4e-65),
  sup_box ||I-M J||_infty <1e-6 (upper bound 4.05e-14).
Thus contraction mapping gives existence and uniqueness on this box and the true Jacobian is nonsingular at its zero. Separate determinant bounds keep all normalized four- and three-Grams positive on the whole straight source segment: the tetrahedral D3's are affine, and three positive Bernstein coefficients suffice for each quadratic four-Gram. The flat mixed Gram signs are certified for every wedge; both outgoing projected spacelike vectors stay on the same respective branches. The four-rod determinant is about -0.00158678. The artifact also sums the true finite, not linearized, signed deficits around all 19 interior triangles. No experimental floating-point values are acceptance criteria.

All wedge expressions and the removable smooth quotients extend near this root in D; the planar division by D was justified before inserting any numerical solution. The usual finite-dimensional implicit function theorem now gives a real nonlinear stationary metric for all sufficiently small positive d at this fixed k, not just a solution of formal equations on a null mesh at d=0. All original tetrahedra are genuinely spacelike and all cells Lorentzian for these d. The Lean leaf checks the actual full-star wedge incidences, boundary value and finite polynomial/interval arithmetic; the real implicit theorem and the nonlinear seven-dimensional interval replay are analytically/algorithmically certified separately.
