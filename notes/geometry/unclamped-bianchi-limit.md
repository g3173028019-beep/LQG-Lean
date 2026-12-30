[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Removing the inverse-volume floor on genuine paired tetrahedra

Consider a physical four-leg singlet with doubled spins (m+p,m+p,m,m),
m≥1,p≥0. Write a=m+1 and b=m+p+1. In the orthonormal intermediate-spin
basis 0..m the positive offdiagonals of the phase-rotated x=4Q are
 h_s²=φ(s) Γ(s) (s=1,...,m), φ(s)=s⁴/(4s²−1),
 Γ(s)=(a²−s²)(b²−s²).
This is the actual magnetic Schwinger/Haar matrix as in PairedVolumeTrace
and PairedVolumeSpectralReadout: neighbor products fix h_s²; positive
diagonal similarity and the alternating phase make the matrix real symmetric.
Write F_s=√φ(s), G_s=√Γ(s). F increases for s≥1 and G decreases. Exact
check: after clearing denominators,
 φ(y)−φ(x) has numerator (y²−x²)(4x²y²−x²−y²)≥0 for y≥x≥1.
F_s≥s/2 and G_s≥a(a−s). These rational squared-factor bounds are
in PairedGapFactors; positivity holds on every included bond.

Reorder channels into even and odd. Let d=floor((m+1)/2), the number
of odd vertices. The block B from odd to even has entries h_{2i+1}
on the diagonal, h_{2i} on the subdiagonal (zero-based i). The first
d rows are a square lower bidiagonal T with positive diagonal, even
when the full B has one extra final row. For 0≤j≤i<d,
 |(T^{-1})_{ij}| = [h_{2j+1}]^{-1} ∏_{t=j+1}^i h_{2t}/h_{2t+1}
 ≤ 1/[F_{2j+1}G_{2i+1}].
Indeed the F-factors in the product are ≤1; the G factors telescope
upward after G_{2t}≤G_{2t−1}. For j>i the entry is zero. Consequently
 |(T^{-1})_{ij}|² ≤ 4/[a² (2j+1)² (a−2i−1)²].
Both positive index lists are duplicate-free, hence their reciprocals'
squared sums ≤Σ_{l≥1}1/l² ≤2 (telescoping 1/[l(l−1)] for l≥2).
Thus ||T^{-1}||₂≤||T^{-1}||_F≤4/a. Since ||By||≥||Ty||,
every nonzero eigenvalue of the full bipartite x-matrix satisfies
 |x|≥a/4, i.e. |Q|≥(m+1)/16.
In particular a zero eigenvalue for integer smaller spin causes *no*
exponential crowding of the nonzero spectrum. This is a deliberately
nonsharp lower bound, not a valence-independent volume gap. No
assumption of equal p/m, of density limits or of a classical phase-space
quantization is needed for this finite-dimensional estimate.

Now fix strictly positive base paired spins, scale them by an integer k,
and take any fixed nondegenerate closed coherent tetrahedral packet
(or its SL2 equivalent). Denote q=f_i·(f_j×f_l)≠0 and X_k=Q/k³, where
f_i=m_i n_i/2 for the base labels. For normalized Gauss ket ψ_k the true
Gauss-space Bianchi volume obeys
 V_B/k^{3/2} = sqrt(κ³/12) sqrt(|X_k|), κ>0.
Here all four oriented triple grasps are ±Q on the singlet; this identity
is about the RS/Bianchi convention of the project, not arbitrary AL
embedding. Put R_k=(V_B/k^{3/2})^+ (Moore–Penrose). From the gap,
 ||R_k|| ≤ sqrt(12/κ³) sqrt[16 k³/(k m_min+1)] = O(k),
where m_min is the base doubled smaller spin. The kernel itself is mapped
to zero. Moreover X_k is uniformly norm-bounded on this entire sector:
each scaled J norm is bounded and the signed triple is cubic.

For any fixed polynomial word B_k in true J_i/k which is invariant and
uniformly bounded (also finite sums with uniformly bounded coefficients),
and each fixed integer r≥1,
 ||(X_k−q)^r B_k ψ_k||=O(k^{-r/2}).
Indeed the squared norm is an invariant polynomial expectation, equal to
the anchored one-sided Haar functional from coherent-shape-central-limit.md.
Expand each factor about f. Each X_k−q has at least one centered insertion
and hence factor k^{-1/2}; all bounded-length anchored word moments
are uniformly bounded, including words in noncommuting coordinates.
B_k need not commute with X_k. This gives superpolynomial, not merely
o(1), Born tails outside any fixed neighborhood of q, also on such
polynomially perturbed packets.

For completeness: let r(x)=(κ³/12)^{-1/2}|x|^{-1/2} near q, r(0)=0
for its pseudoinverse definition at kinematic zero. Outside this
neighborhood the actual spectral multiplier is bounded by O(k), by
the gap. Let P_D be the Taylor polynomial of r about q of fixed degree D.
Inside |x−q|<|q|/2 its remainder is ≤C|x−q|^{D+1}; outside this band
P_D is uniformly bounded on the fixed finite interval containing all X_k.
The high-moment bound gives
 ||(R_k−P_D(X_k)) B_k ψ_k|| =
 O(k^{-(D+1)/2})+O(k^{1-r/2})
for each r separately. D and r may be chosen sufficiently high for any
requested fixed polynomial precision. Fixed positive powers of R_k
satisfy the same argument, with the polynomial loss O(k^h) for R_k^h.
In particular the *actual unclamped* R_k converges in mean square to
r(q), and all its fixed moments converge on these packets.

Let W_k=κ⁴(J_i×J_j)†·(J_i×J_j)/k⁴ on the singlet (quantum wedge
ordering and exchange term retained). It is a uniformly bounded
invariant polynomial with symbol w=κ⁴|f_i×f_j|². The true Bianchi
length satisfies L_{ij}/√k = (1/2) sqrt(R_k W_k R_k).
To control the noncommuting sandwich replace the right R_k by P_D(X_k)
on ψ_k to accuracy o(k^{-1}); multiplying by R_k W_k then costs O(k).
For the left R_k apply the same estimate with B_k=W_k P_D(X_k).
Thus R_k W_k R_k ψ_k=P_D(X_k) W_k P_D(X_k) ψ_k+o(1).
The last bounded invariant polynomial converges in mean square on ψ_k
to r(q)^2 w by the ordered moment control. Positivity and
(√x−√y)^2≤|x−y| give the same conclusion for L_{ij}/√k with center
 (κ²/2) |f_i×f_j| / sqrt[(κ³/12)|q|].
No unproved uniform inverse bound on the whole infinite-spin sequence,
nor a substitution E sqrt(A)=sqrt(E A), was used.

For the project's explicit closed packet with all j=k/2, classical
triple 16/27 in unit normals, q=2/27. Four face pairs have cosine
−1/9 and two have −7/9. The *unregularized* L/√k centers are respectively
sqrt(5κ/2) and sqrt(κ), with mean-square concentration. The older
fixed-floor theorem is not being renamed: control at the zero-volume
end comes from the new spectral-gap estimate and the all-orders
calculation. Degenerate q=0 and unrelated higher-valence physical
spaces are not covered.

Verification boundary: PairedGapFactors checks the real transfer weight
factorization over its rational coefficients. Inverse transfer and
finite operator estimates are tracked separately in the lane note.
The Haar moment asymptotic and full unregularized functional calculus
passage above are analytic arguments, not advertised as full Lean receipts.

**Kernel update:** `PairedPhysicalGap.nonzero_measured_gap` now proves the
finite spectral lower bound directly for an eigenfunction of the physical
Schwinger action, with just the standard three Lean axioms. It does not
need a singular value decomposition: the even/odd monic continuants
remain strictly of their zero-energy sign off zero whenever
x² times the positive transfer budget is <1. For the odd continuant its
simple kinematic factor x is removed first. The local estimates and the
full true signed gap therefore have direct receipts separately from the
stationary-phase and functional-calculus argument.
