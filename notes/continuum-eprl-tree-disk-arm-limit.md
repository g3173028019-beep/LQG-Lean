[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual three-arm spatial refinement and a nontrivial limiting local physical state

CP16 continuum #341. Use the original complete zero-exterior join-disk amplitude with a genuine branching center and arbitrarily long three arms of distinct actual internal diagonals. At fixed rim m>=6, positive physical G,gamma and fixed original face weight, establish the normalized complete spin-state limit near the branching center, with exponential convergence and finite physical area/volume moments. The local nonzero volume and true two-seam conditional correlation proved in #340 persist in this limit, rather than disappearing into the vacuum. An original compact transfer and finite-distance area correlations exist along each arm. This is a controlled spatial/combinatorial thermodynamic limit with growing distinct physical length variables, not the fixed-volume Lorentzian proper-time continuum problem.

## Genuine native growing three-arm disks

Start from one triangle. Attach three ordinary triangulated-polygon arms to its three actual boundary edges, recursively adding one new triangle along the exposed terminal edge and one new boundary vertex at each step. Its base dual tree has one central degree-three triangle, all interior arm triangles of degree two and three terminal degree-one triangles. All base vertices remain truly exterior; each attachment adds one actual inner diagonal (a free interior metric edge of D*C_m) and one triangle. There is no shared single interior cone apex. With L_i degree-two triangles on arm i, plus one terminal triangle, there are 1+sum(L_i+1) base triangles and sum(L_i+1) true independent interior metric edges. The actual rim is one disjoint cycle C_m. All the native 4-cells and physical independent labels are those of #338. Lean constructs and checks one uneven-length actual instance with 7 base triangles, 42 four-simplices, 78 true inner tetrahedra and 6 true independent metric diagonals. We are not iterating a fictitious transfer on the same edge; each arm step adds a distinct physical inner edge and its actual faces.

At zero true exterior labels the genuine bivalent identity forces each diagonal's rim labels all equal to its own physical j, and #340 gives the complete positive coefficient with local positive Gram matrices. Split each original diagonal factor d_j^m equally between its two incident actual base triangles; this is just multiplication of the same true face weights. A degree-one leaf, a degree-two intermediate arm triangle, and the degree-three branching center then have the exact weights
\[
 \begin{split}
 u(j)&=d_j^{m/2}\,d_j\,V_1(j,j)^m,\\
 A(j,k)&=d_j^{m/2}d_k^{m/2}
      \sum_{p\ {\rm admissible}}d_p V_2(p,j,k)^m,\\
 C(j_1,j_2,j_3)&=\prod_{i=1}^3 d_{j_i}^{m/2}
      \sum_{p\ {\rm admissible}}d_p
         \operatorname{tr}( V_3(p;j_1,j_2,j_3)^m).
 \end{split}
\]
Here d_j=2j+1; at q=1 the base p is forced equal to j and its normalized invariant unique. At q=2 its trivalent space is unique when admissible. At q=3 the actual four-valent invariant space is not discarded: the displayed full normalized trace is present. All matrices are the genuine complete integrated original vertex matrices with the real Lorentz group Haar and original projections. Every infinite sum below is of actual independent physical labels; it does not assume an independent spin density for each arm. The original complete absolute theorem applies at every finite L_i.

The true central partition at fixed lengths is consequently
\[
 Z_{L_1,L_2,L_3}=\sum_{j_1,j_2,j_3}
    C(j_1,j_2,j_3)\prod_{i=1}^3(A^{L_i}u)(j_i).
\]
This is an exact consequence of the full tree amplitude and normalized index sums, not a model of chosen classical rates.

## Actual compact arm transfer and its positive simple Perron state

From the original highest-leg normalized marginal proof, at degree two the two bivalent intermediates give d_j^-1/2 d_k^-1/2, and the two genuine trivalent endpoints give H^-1, where H=max(d_j,d_k,d_p). The p interval is finite, p<=j+k, and the sum of its actual face dimensions is at most a constant times max(d_j,d_k)^2. Thus the ordinary face halves just cancel the two bivalent factors on the m vertex powers, and
\[
 0\le A(j,k)\le C_m\max(d_j,d_k)^{2-m}
                 \le C_m\max(d_j,d_k)^{-4}\quad(m\ge6).
\]
It is a real symmetric matrix by the true endpoint reversal and identical branch slot pairing. This proves Hilbert–Schmidt compactness on the actual countable half-integer spin basis and the row estimate
\[
 \sum_k A(j,k)^2\le C_m d_j^{-7}.
\]
Indeed below k=j there are O(d_j) entries at most C d_j^-8; above it the tail sum of d_k^-8 is O(d_j^-7). No large-spin approximant of the true amplitude is inserted.

The exact leaf bound is u(j)<=C_m d_j^{1-m}, since the actual q=1 active triangle vertex is bounded by C d_j^-3/2. Thus u belongs to l². The actual active triangular projection value V_1(j,j) is strictly positive for every j at real gamma by the previous real-Lorentz projection cycle proof. So u(j)>0 and A(0,j)>0 for every j, since with one diagonal zero the physical triangle condition forces p=j and V_2 reduces to precisely the same genuine triangle. In particular A(0,0)>0. This is the actual fixed-G spin-space transfer, not a chosen positive matrix. Its compact real symmetric nonnegative kernel has a simple top positive eigenvalue rho>0, a strictly positive normalized eigenvector psi and an absolute spectral gap. One can use the compact variational/Perron argument directly: replacing a maximizing vector by its modulus does not reduce its quadratic form; the positive vacuum row connects every component and forces a nonnegative top vector to be strictly positive. Equality for another maximal-modulus eigenvector requires consistent signs along every actual positive matrix edge; connection through the vacuum and its strict self-loop enforce the same sign for the positive eigenvalue and exclude a negative eigenvalue of modulus rho. Compactness then gives || A/rho restricted to psi-perp ||=theta<1. This is the same true spectral mechanism as the earlier positive radial transfer, here occurring along chains of different actual dynamical diagonal edges rather than repeatedly around a central cone; no proper-time interpretation follows.

Put c=<psi,u>>0. The normalized genuine inward message
\[
 v_L=A^L u/\rho^L
\]
converges to c psi in l² with error O(theta^L). Moreover for all L>=1, using the actual row estimate and ||(A/rho)^{L-1}u||<=||u||,
\[
 0\le v_L(j)\le C_m d_j^{-7/2},\qquad
 |v_L(j)-c\psi(j)|\le C_m \theta^{L-1}d_j^{-7/2}.
\]
The analogous bound holds for psi itself by its actual eigenvalue equation. This strong weighted estimate is needed because the center has an unbounded genuine four-valent multiplicity, so its tensor cannot simply be assumed bounded on l²⊗l²⊗l².

## True branching-center tensor majorant and weighted limit

At fixed center p,j1,j2,j3, let H=max(d_p,d_j1,d_j2,d_j3), and N=dim of its actual four-valent Gauss invariant space. The identical baseline marginal proof with all five nodes interior gives the uniform entry envelope C (product d_ji^-1/2) H^-1 for the actual matrix V_3. Its operator norm is bounded by N times this envelope, hence the full actual trace tr(V_3^m) is bounded by N times its m-th power. The true Clebsch–Gordan constraints give d_p<=C max_i d_ji and N<=min_i d_ji. Writing the ordered diagonal dimensions a<=b<=c' (c' here is the maximum dimension, not the eigenvector overlap), one obtains
\[
 C(j_1,j_2,j_3)\le C_m a^{m+1}(c')^{2-m}
                 \le C_m a^7(c')^{-4}.
\]
The three half-face factors cancel exactly, and the genuine finite p sum contributed at most C(c')². The last inequality uses m>=6 and a<=c', not a false bounded-invariant-dimension assumption. The q=3 trace over every actual interior invariant is included.

Multiply by the three arm-message envelopes d^-7/2. On this ordered region the resulting absolute majorant is
\[
 C_m a^{7/2} b^{-7/2}(c')^{-15/2}.
\]
Summing a<=b yields O(b^{9/2}), and then summing b<=c' yields O((c')²). Thus the final maximum radial sum is bounded by a constant times sum_(c'>=1) (c')^-11/2, absolutely finite; all six permutations of the labels are covered. With an extra maximum physical area/spin moment of any exponent r<9/2 the same estimate is summable. For convenience retain the safe strict budget r<4 (it includes the full second moment of intrinsic volume). The conditional base p is bounded by the sum of the three incident diagonal j's, so the same estimate bounds its moments as well. This direct weighted control is substantial at degree three; it does not follow simply from a pointwise compact arm transfer or from absolute existence at each finite graph size. It is uniform in every arm length at fixed m.

Dominated convergence (or telescoping the three weighted pointwise message errors) now gives the true normalized coefficient limit
\[
 \rho^{-(L_1+L_2+L_3)} Z_{L_1,L_2,L_3}
 \longrightarrow c^3\sum_{j_1,j_2,j_3}C(j_1,j_2,j_3)
                         \prod_i\psi(j_i)>0 .
\]
Positivity is strict because the actual all-zero center term is positive and psi(0)>0. The exponential error is O(sum_i theta^{L_i-1}), also in every stated weighted norm (fixed m). Dividing by the positive normalizations proves total-variation convergence of the full joint central label distribution, with moments of max labels of degree r<4, and convergence of the actual base p and center Gauss-state insertion distribution (the normalized conditional V_3^m remains the original matrix). In particular this is not just an asymptotic partition ratio: the limiting local physical state is explicitly positive and its true geometry measurements have controlled moments.

## Original Markov interface on different actual arm edges

To keep a finite number r of successive physical diagonal labels j0,...,jr on one arm, leave their original factors A(j_l,j_(l+1)) uncontracted, and replace only the tail's genuine v_(L-r) message by c psi. The same bounded summation, or the exact conditional row formula, yields their limiting conditional transition rule
\[
 P(j,k)=A(j,k)\psi(k)/(\rho\psi(j)).
\]
The genuine original eigenvalue identity gives row sums one. The stationary measure psi(j)^2 and detailed balance follow by symmetry. Conditional on a central label and the other center data, the three actual arms become independent Markov chains with this transition along their distinct actual internal diagonal edges. For a stationary segment the connected area correlation at distance r is exactly
\[
 \left\langle F-\pi(F),P^r(F-\pi(F))\right\rangle_\pi,
 \quad \pi(j)=\psi(j)^2 ,
\]
with absolute bound theta^r Var_pi(F). Physical area is square-integrable by the row envelope. Because the vacuum row is strictly positive, this is a nontrivial original geometric transition, not a deterministic single-area propagation. The three arms are physically coupled through their center law C times product psi; it is not replaced by a product law.

## Nonvanishing physical center geometry in the actual growing family

In the actual limiting center law every finite positive-witness label tuple from #340 remains of positive probability, because all three psi(j)>0. At the same fixed sufficiently small positive gamma used there, the all-zero tuple and the tuple with all three diagonals and center base p equal half-spin still have strictly positive actual V_3^m trace. On the latter actual physical center Gauss space, the intrinsic four-valent triple-flux volume has positive scalar eigenvalue kappa_gamma(3/16)^(1/4); on the former it is zero. Consequently the limiting actual center volume has positive mean and variance, and both are finite by the weighted uniform r<4 bound (volume squared grows at most as max-label cubed). This is a local positive noncollapse statement at fixed G,gamma as arbitrarily many actual distinct inner length/face stars are included, not a statement that a fixed physical four-volume is represented faithfully.

Similarly, the actual readout event p_center=j3=0 has positive limiting probability. The two distinct actual physical diagonal area measurements A1=A2 on that event retain both vacuum and equal-half-spin positive probability, so their conditional covariance remains strictly positive in the limiting complete state. These quantum readouts and their moments are inherited from the original normalized amplitude, not selected by a boundary prediction. No proper-time dynamics, no shape-regular shrinking of the rim at fixed Planck scale, and no identification of the whole unrestricted amplitude with this zero-exterior coefficient are asserted.

Lean EPRLTreeDiskArmLimit verifies the true polygon-arm growth counts, multiple distinct internal metric diagonals in an uneven native example, and the exact inverse-power budget for the compact physical transfer, row and unbounded-center weighted sum. The actual positive transfer, spectral and weighted summation arguments are the analytic proof above; all physical labels and true original vertex matrices remain in the statement.
