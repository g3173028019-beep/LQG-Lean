[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Complete bare original EPRL amplitudes on arbitrary branching triangulated-polygon disks joined to a cyclic rim

CP16 continuum #338. This is a genuine finite-amplitude theorem on complexes of arbitrarily many true *dynamical interior metric edges*, including vertices with all five tetrahedra internal (true K5 interior vertex, not a K4 vertex with a bounded fictitious exterior leg). It extends the free-seam 8-cell result to an arbitrarily branching base. It keeps the original uncut Lorentzian EPRL integrations, physical face weights and all independent face labels and normalized intertwiner sums. The physical metric stationary solutions for every polygon disk are not assumed; nor is existence of a noncollapsed fixed-G continuum.

## The native combinatorial four-ball and its interior variables

Take any finite simplicial triangulation D of a polygonal disk with no interior vertices, and the simplicial cycle C_m, m>=6, with disjoint vertex sets. Let n be the number of triangles of D, and e the number of interior diagonals of D. Euler and the boundary-incidence count give e=n-1; the dual graph T on triangles joined across their actual interior diagonals is connected, hence a tree, with vertex degrees q_t in {0,1,2,3} (degree zero occurs only for the single triangle). The original four-complex is the simplicial join D*C_m, a four-ball with boundary (∂D)*C_m. Its n m four-simplices are precisely a base triangle joined to one rim edge. There is no common interior cone apex. Original every base vertex and every actual rim vertex is on the boundary; every base interior diagonal remains a genuine interior metric edge, not contained in any exterior tetrahedron. There are e such free interior metric lengths; every other physical edge belongs to the actual boundary. In particular arbitrarily many of these lengths can occur independently as chart variables, subject to the open Lorentzian simplex nondegeneracy conditions when an admissible metric is provided.

The inner triangles have exactly two types:

* every base triangle t itself, with one actual doubled spin p_t;
* for each actual interior diagonal d and each rim vertex i, d joined to i, with actual independent doubled spin h_{d,i}.

There are n+em such triangle labels. All other physical triangles are truly exterior, including each boundary base vertex joined to a rim edge. The inner tetrahedra have exactly two types:

* t joined to one rim vertex, n m actual tetrahedra; the four face labels are p_t, h_{d,i} for the q_t internal diagonals at t, and the remaining 3-q_t truly exterior labels;
* interior diagonal d joined to one rim edge, e m actual tetrahedra; the two inner labels h_{d,i},h_{d,i+1}, with two truly exterior triangle labels (the two base endpoints joined to that rim edge).

Both types have exactly two incident four-simplices. Exterior tetrahedra equal one actual boundary base edge joined to a rim edge. Thus the true physical count of four-simplices is n m, interior tetrahedra (n+e)m and exterior tetrahedra (n+2)m. Each four-simplex lies above some base triangle of degree q_t; it has 2+q_t actual interior tetrahedral nodes, and 3-q_t actual exterior nodes. Its inner triangle count is 1+2q_t. For q_t=3 the entire original tetrahedral graph has five true internal nodes and seven true independent inner labels; the other three actual exterior labels connect pairs of diagonal-side nodes. There is no exterior tensor at that simplex. Lean verifies independently the hexagonal example with middle triangle [0,2,4] and three leaves, C_6: 24 genuine four-cells, 42 interior tetrahedra, 36 outer tetrahedra, 22 inner triangles and three free internal diagonals. The six middle cells really have all five tetrahedra internal and four-inner-label true base tetrahedra.

## Uniform real-Lorentz tensor marginal estimate, now including all five internal nodes

The absolute pointwise baseline from the true full projected K5 vertex extends exactly to this incidence. In the full contraction split the singular values of each actual projected face transfer into its two adjacent tensors. At every actual normalized invariant tensor that is internal, select its largest inner leg. Its reduced density on this leg is I/d_j, exactly by SU(2) irreducible symmetry, independently of its other physical labels (including when every leg is an actual inner label). The true projected transfer op norm is at most phi(R), and the nuclear envelope is C phi(R) J2(R). The selected tensor has weighted Hilbert–Schmidt norm factor d_j^-1/2 J2(R)^(1/2), with all other factors bounded by their ordinary phi norms. All external tensors, when there are any, are normalized, and do not add a dimension factor. Product tensor Cauchy–Schwarz contracts the genuine K5 graph.

There are at most five selected directed links; every selected node has outdegree at most one, even if every vertex tensor is interior. Thus the selected-link singularity support is a pseudoforest exactly as in the previously verified normalized-marginal integration. Reciprocal doubled edges have singular exponent at most two, simple cycles at least three have powers one, and trees integrate by leaves. In the p_H=4/3 product-cell Holder estimate the reciprocal exponent is 8/3<3 in the physical H³ relative coordinate; split k-cycles into their k spanning paths, raising simple edge powers to at most (4/3)k/(k−1)<=2. The full untruncated W=product of ten phi envelopes still gives the integrable noncompact K5 cell sum, with the selected short link factors uniformly integrated on each product cell. This proof doesn't require an exterior tetra node: choose one ordinary common Lorentz gauge as always, so there are four real H³ integration variables. If the gauge node participates in a selected component, its rooted tree is integrated in the same relative coordinates; otherwise integrate all relative positions with a remaining ordinary net-cell position. The finite possible directed supports and the established W integration yield
\[
 |A_v|\le C\prod_{u\ {\rm true\ internal\ tet\ at}\ v}
       (1+\max{\rm inner\ doubled\ label\ at}\ u)^{-1/2}.
\]
This holds at any fixed finite labels, without a comparability condition, uniformly on compact real gamma intervals, even at the degree-three fully interior vertices. The stronger K4-specific angular/slack improvement is not used here.

## Actual radial offset reduction, no frozen physical spin

Let B bound the doubled exterior labels. At an actual diagonal-times-rim-edge tetra, the two exterior legs imply by the ordinary SU(2) polygon constraint |h_{d,i}-h_{d,i+1}|<=2B; the actual invariant dimension is <=B+1. Follow the true rim cycle from a chosen reference r_d=h_{d,0}: every h_{d,i} is within 2mB of r_d. Hence choosing all m-1 actual offsets at fixed r_d costs at most (4mB+1)^(m-1) for that diagonal (a possibly loose exterior polynomial). Every such variable is still summed. For any actual valid assignment, each of the shifted dimensions 1+h_{d,i} differs from the reference 1+r_d by at most the factor 1+2mB, in both directions.

The actual original face dimension weights for every diagonal cancel directly with the largest-leg baseline of its diagonal-times-rim-edge tetrahedra: each true inner tetra has two vertex occurrences, yielding max(1+h_{d,i},1+h_{d,i+1})^-1. In the whole rim cycle
\[
 \prod_i \frac{1+h_{d,i}}{\max(1+h_{d,i},1+h_{d,i+1})}\le1.
\]
Its actual finite invariant multiplicities cost only the stated exterior polynomial, independent of r_d. This is an inequality of the genuine weights on the whole native assignment; it is not an alteration of the original face amplitude.

At each true t-times-rim-vertex tetra define
\[
 M_t=\max(1+p_t,\{1+r_d:d\sim t\}),\qquad
 L_t=\min(1+p_t,\{1+r_d:d\sim t\}).
\]
Up to another exterior polynomial the largest genuine inner dimension at each of its actual m occurrences is M_t. If q_t<=2 at least one of the four labels is actual exterior, and the true invariant dimension is bounded by B+1. This follows by coupling the pair containing that exterior spin into all its possible irreps; the number of choices is at most that spin's dimension. If q_t=3 the four labels are interior, so the actual invariant dimension is at most the minimum of the four dimensions, by choosing as one coupling leg the smallest actual irrep. Therefore it is at most (1+2mB)L_t. Two vertex incidences of every such tetra give M_t^-1. After summing the true normalized tensor indices and the diagonal offsets, with constants fixed by D and m and polynomial in B, the remaining absolute sum is bounded by an actual sum with majorant
\[
 \prod_t (1+p_t) M_t^{-m}
      \prod_{t:q_t=3}L_t^m ,
\]
over the n independent p_t and e independent references r_d. The summation is still restricted to references that can occur in valid actual assignments, particularly the physical tetrahedral polygon constraints. All ordinary face weights have been included; the sole positive factor for each base t is its actual base triangle face dimension.

## Good dyadic layers and the honest forest margin

For each of these n+e positive dimensions use integer dyadic levels ell(z)=floor(log_2 z). Grouping the independent variables in their actual boxes costs at most the product of 2^ell(z), so in each layer we pay 2 for a high base p_t (one actual variable and its true face weight) and 1 for a high diagonal reference (one actual variable). The product majorant gains m when an actual triangle t is active (some high label incident) unless q_t=3 and all four of its labels are high. This follows directly by writing log_2 M_t as the sum of indicator levels where at least one label is high, and log_2 L_t as the sum of indicator levels where every label is high. The replacement of log_2 values by dyadic levels costs only fixed powers of two.

We must not assume the high support has exact polygon constraints at every dyadic layer. Choose exterior baseline ell_0 large enough that 2^ell_0>=16m(B+1). From any true invariant at a t-times-rim-vertex tetra, its largest inner doubled spin is no greater than the sum of the other actual three labels. Replace all h by their reference r with error at most 2mB. Adding one to labels yields the analogous largest-reference dimension bound by at most three times its second largest plus a fixed multiple of m(B+1), when at least two inner dimensions exist. Above ell_0 a largest reference dimension can exceed its second-largest dyadic level by at most a fixed constant (e.g. six; increasing ell_0 by a fixed roundoff factor is harmless). If there is only one inner label (q_t=0) its label is bounded by the sum of the three physical exterior spins, so there are no active high levels above ell_0. Consequently a layer where t has exactly one high dimension can occur at most a fixed number of levels above ell_0, regardless of the largest spin. Across all finite t, discard at most O(n) exceptional layers, each with bounded absolute exponent cost (depending on D,m but not highest spin). Low baseline ell_0=O(log(1+B)) similarly costs only an exterior polynomial. No cancellation or overcount of exceptional spin patterns is needed.

At every remaining good nonempty high layer let H be the subset of true high diagonal references, a subgraph of the **actual** base dual tree. If a triangle has high p_t and no high diagonal, it has exactly one high label, impossible at a good layer. Every high diagonal is incident to two genuine active triangles. Thus active triangles are precisely the vertices incident to H. H has no isolated vertices in this definition, and each of its components is a tree with degrees 1,2,3. Let its numbers of degree-1,2,3 vertices be n1,n2,n3, edges E, components c>=1, total active vertices V=n1+n2+n3. The exact forest and handshake equations give
\[
 E+c=V,\qquad n_1+2n_2+3n_3=2E,\qquad n_1=n_3+2c .
\]
Let N_p be the number high base p_t labels, at most V. A triangle loses its m marginal decay only if q_t=3 and all four labels are high, hence degree three within H; the number b of such triangles is at most n3. There are at least g=V-b gaining triangles. Since V>=2b+2c,
\[
 m g-(2N_p+E)
 \ \ge\ 6(V-b)-[3V-c]
 \ =\ 3V-6b+c\ \ge\ 7c\ \ge\ 7 .
\]
This exact arithmetic is independently proved in Lean, using only actual tree incidence identities rather than assumed independent spins. All four-inner invariant dimensions are included via the full-minimal loss at fully high degree-three nodes. The result does not hide those unbounded multiplicities in an exterior polynomial. It also does not need a rank certificate for three- or four-spin saturations; the strict tree margin already bounds them with their complete unrestricted variable widths. Saturation and parity only reduce the included physical count.

If at least one physical inner label is arbitrarily large, a reference or a base label becomes arbitrarily large up to a fixed exterior offset. Thus every layer from ell_0+1 through the largest dyadic level is nonempty. Except for O(n) exceptional layers the net favorable exponent is at least 7. The number of possible finite dimensional dyadic width lists at a given largest level is a polynomial in that level, with degree n+e; sum their true counts using the above bound and absorb this polynomial into the spare exponent between 7 and 6. We obtain for any fixed D and m>=6
\[
 \sum_{\max {\rm genuine\ inner\ doubled\ label}>K}
 \Big(\prod_{f\ {\rm inner}} d_{j_f}\Big)
 \sum_{\iota_{\rm true\ normalized}}\prod_v |A_v|
 \le C_{D,m}(1+B)^{P_{D,m}}(1+K)^{-6}.
\]
The finite total absolute sum and lower K regime follow with a possibly larger fixed exterior power. All native physical independent p_t,h_{d,i}, normalized tetrahedral identity sums and ordinary uncut Lorentzian integrations are present. This is a proof for arbitrarily branching actual polygonal disk joins, with arbitrarily many physical internal metric edges, including fully internal K5 vertices. No approximation which picks a few boundary-adapted labels is made. At fixed exterior data it gives absolute maximum-area moments q<6 at fixed positive G and real gamma (ordinary area law), not positivity of a general unreflected amplitude. Gaussian sums over the true finite exterior boundary labels and their entire independent phase generating functions again follow from the exterior polynomial. Constants in this theorem are permitted to grow with n,m; it is not a thermodynamic uniform estimate.

Every native internal edge in this topology is a real metric length variable, but its physical saddle and actual Lorentzian metric must be separately constructed. In particular this topology has no interior base vertices, so it does not establish absolute convergence for arbitrary stellar refinements of a four-simplex (the #336 forty-cell or other general interior-vertex complexes). In this specific family the reason fully internal K5 vertices are harmless is the genuine tree of physical internal diagonals and the paired spins at the diagonal-rim tetrahedra. Extending to arbitrary closed bubbles or arbitrary 4d triangulations would need new incidence and estimates, not this tree inequality alone.
