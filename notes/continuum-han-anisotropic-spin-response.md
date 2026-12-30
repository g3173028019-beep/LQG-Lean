[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Complementary and adjacent plaquette planes respond differently in the original signed physical vacuum

Separate the six measured quadratic spin-loss sources, not a tunable
six-copy scalar model. Let D_ij=(m/2)Σ_x[1−τ_(x,ij)^2] on the
original physical even tori, and a_ij=1+u_ij, fixed u_ij≥0. Then the
intensive, genuinely SIGNED response is

 lim (1/V)log[∫W exp(−Σ_ij u_ij D_ij) / Z]
 =−(3/2) log[Θ(a)/Θ(1)]
  −(3/2) integral_(T4) log det_E(k)[P_E A|E] dk/(2π)^4.

A=diag(a_ij) on six oriented plaquettes; E(k)=im d₁(k) is the
rank-three subspace of two-forms in the Fourier cube at k≠0.
Θ(a) is the tree determinant of the actual weighted eight-slot boost
star. There are three colors in both determinants. The center activity
stays exactly q in the finite limiting pressure. Results below
separate the GRAM-probed physical spin channels, not merely the
rank of a surrogate covariance. No finite cutoff connected covariance
is obtained by differentiating an uncontrolled limit.

Each source has the actual positive Gram-polynomial approximants from
continuum-han-signed-spin-sources.md, constant along the lattice and
unchanged by reflection in any coordinate, even with six distinct
weights. Axis transport rotates the list of six weights covariantly;
the same signed two-clock lower and true absolute physical upper apply.
On a good open cell the compact curl covariance and the 24 physical
boost corner contrasts carry those VERY SAME weights a_ij. Only O(L³)
boost stars are on the boundary of a side-L cell; each changed
interior star gives the explicit determinant below. To see that the
anisotropic angular determinant has its stated periodic symbol even
with the tree/relative boxes in the proof, use the unweighted curl
image metric. On any gauge complement the ratio of the weighted to
unweighted Gram determinant is det of the compression of A on the
unweighted curl image, *not* det A on all six faces. Extend forms
relative to the shell by zero to periodic wrap faces. The relative
curl image sits both in the periodic image and in the zero-extended
free open image; both codimensions are O(L³), by the number of shell
links, wrap links and incident boundary faces. For a nested inclusion
and 1≤A≤M, eigenvalue interlacing bounds the difference in log
determinants by codimension times log M. Thus the three relative
log densities agree in the limit. The periodic symbol integrand is
bounded and continuous off k=0, so the ordinary Riemann sum converges;
no unstated IR cutoff. Finite flat toron or gauge modes do not enter
an extensive determinant ratio.

In the site graph the two signed slots for each axis form four pairs.
Each distinct-axis corner gets conductance a_ij. Write w_i=Σ_{j≠i}a_ij.
The four antisymmetric pair modes have eigenvalues 2w_i. Constant-within-
pair modes see twice the weighted K₄ Laplacian on directions. Removing
the one constant and applying the tree theorem (or deleting one pinned
row and column) gives
  Θ(a)=64 (Π_i w_i) T₄(a),
where T₄ is the ordinary K₄ sum of spanning-tree products, Θ(1)=82944.
This also fixes the normalization of all sign-slot contrasts without
using an accidental degeneracy at equal weights.

### One real orientation, two genuinely different relative geometries

Let x_i=4sin²(k_i/2), Q=Σx_i, l_ij=(x_i+x_j)/Q. The compression
of the unweighted curl projection onto the (ij) row has diagonal l_ij.
Between complementary (ij),(kl) it is zero; between (ij),(ik) its
absolute square is x_j x_k/Q². This follows directly by taking the
inner product of the corresponding two rows of k∧ on one-forms
(the irrelevant Fourier phases drop out). Therefore the exact
single-plane nonlinear response for any u≥0 is
 F_12(u)=−(3/2)log[(1+u/3)²(1+u/2)]
         −(3/2) integral log(1+u l_12).
In particular the physical spin loss per site per orientation is 5/2;
six orientations recover 15.

For complementary planes (12,34), even at arbitrary finite sources,
 F_12,34(u,v)=F_12(u)+F_34(v).
Both the curl determinant and the actual boost-star determinant factor:
the affected pair-symmetric K₄ directions are orthogonal and the
four degree factors split. For adjacent (12,13) the *whole genuine
signed free energy* instead has strictly positive nonlinear excess
 F_12,13(u,v)−F_12(u)−F_13(v)>0   for u,v>0.
The adjacent-site star determinant ratio is
 [(1+(u+v)/3)(1+u/3)(1+v/3)] ×
 [(1+u/2)(1+v/2)−uv/16],
and its angular symbol ratio is
 (1+u l_12)(1+v l_13)−uv x₂x₃/Q².
The product of separate ratios strictly exceeds each joint one for
positive sources (the angular one strictly on a positive-measure set).
At limiting zero source the adjacent mixed log-response coefficient is
 (3/2)[1/9+1/16 + integral x₂x₃/Q²]>0,
whereas it is identically zero for complementary planes. The two
rational contributions respectively come from slot-antisymmetric
and slot-symmetric boosts. They do NOT occur in a pure compact
free-Maxwell calculation. This is a statement about the second
derivative OF THE ALREADY DETERMINED limiting intensive response;
not an unconditional signed susceptibility limit or a finite-physical-
wavelength dispersion law. Likewise complementary factorization at
speed V does not imply that the pressure-compensated order-one
cross-partition factorizes. This last distinction matters for R(2B).

Stock 7bdd4b6d enumerates the actual K₄ trees (16; 8 per edge;
3 containing an adjacent pair, 4 an opposite pair), boost weight
factor and nonzero angular minor. The analytic Fourier, cofactor
and reflected-transfer joins above are not new kernel receipts.
