[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Genuine extreme angular geometry becomes relatively semiclassical throughout the whole growing sublinear-defect interval

The high-spin fixed-total-volume physical dynamics reached the true D=6 extreme signed-cubic angular pair and its thin-cell Gram/volume relation, with fixed finite transverse quantum fluctuations. Here prove actual intrinsic geometry concentration of the extreme signed-cubic angular states at all balanced intermediate equal-small-spin fibers when D→∞ but D=o(j), including the range far beyond sqrt(j) where the full highest-weight HP isometry need not approximate high eigenvectors. Use the actual Heron recoupling matrix and spin-D/2 Casimir directly. The result gives the genuine large-defect geometric targets, relative semiclassical Gram and original AL-volume agreement throughout this intermediate regime. It does not prepare them dynamically from the bare geometry.

## True equal-small spin fiber and actual extremal orientation states

At a true selected four-ray graph history choose current genuine spins (k,k,k,L), L=3k−D, integer D≥0. Along the actual balanced small+/large− cyclic mixed radial schedule the small colors are exactly equal after each three moves, so this applies directly to that genuine subsequence of balancing geometry. Other radial histories with the same labels carry the same real central representation, without identifying their multiplicity. Take k→∞, D→∞ and D/k→0; no D=o(sqrt k) hypothesis. For D much smaller than k the genuine allowed pair cut a for rays 0,1 is a=2k−r with r=0,...,D, and the actual Gauss angular fiber dimension D+1. Its true oriented AL signed cubic Q=4 J_0·(J_1×J_2) is the exact Hermitian nearest-neighbor Heron matrix with nonzero positive adjacent bond magnitudes after the original cut phases. All its signed eigenvalues are simple because a tridiagonal irreducible matrix's eigenvectors are fixed by their first entry and recurrence; that first entry cannot vanish for a nonzero eigenvector. The actual positive and negative extreme signed eigenvectors χ_+,χ_− therefore exist uniquely up to phase.

The previously proved true Heron diagonal congruence compares the complete actual Q in this cut basis to the genuine spin-D/2 SU(2) Jacobi matrix:

    Q= S Q0 S,    Q0=4 ω Y,
    ω=sqrt(k³(3k))=sqrt3 k²,
    Y=2 J_x  (or equivalently 2 J_y before phasing),
    ||log S||=O((D+1)/k).

Here J_x and its accompanying generators are the auxiliary spin-D/2 algebra ON THE SAME real actual finite cut-coordinate space, not a manually introduced physical oscillator model. Define X,Z as the other two corresponding generators multiplied by two, with Z diagonal in the true r-index basis, Z=2r−D up to the harmless conventional sign of the ordering. Its exact Casimir is

    X²+Y²+Z²=D(D+2) I.

The exact true congruence gives a relative spectral result for all D=o(k), and an operator norm bound

    || Q/(4ω) − Y || ≤ (2||S−I||+||S−I||²) ||Y||
                      = O(D(D+1)/k)=:ε.

This ε can itself be large when D≫sqrt k; we will only use its smallness relative to D, NOT fixed eigenvector norm closeness or absolute spectral gaps. Since top Y eigenvalue is D, the actual positive true signed extreme eigenvalue / (4ω) is at least D−ε by min-max, and the opposite extreme ≤−D+ε. Hence on the actual normalized angular states

    ⟨Y⟩_(χ+) ≥ D−2ε,
    ⟨Y⟩_(χ−) ≤ −D+2ε.

These are true strong relative polarization bounds in the exact spin-D/2 cut algebra for the two actual Q extreme states; no global HP collective-mode error needs to be small.

## Actual pair-deficit concentration from Casimir

By the ordinary positive operator inequalities and Casimir,

    ⟨Z²⟩_χ <= D(D+2)−⟨Y²⟩_χ
             <= D(D+2)−⟨Y⟩_χ²
             <= 2D+4D ε

for large k when D−2ε>0. Because the actual pair-cut is a=2k−r, the true J_0·J_1 has exact diagonal eigenvalue [a(a+1)−2 k(k+1)]/2. Thus its deficit from k² is exactly

    k²−J_0·J_1=(2k+1/2)r−r²/2.

As 0≤r≤D on the entire actual fiber, its normalized difference from the auxiliary diagonal coordinate 2r/D is uniformly O(D/k+1/k):

    L_01=(k²−J_0·J_1)/(k D)
           =2r/D+O(D/k)=I+Z/D+O(D/k)

in true matrix operator norm (reverse the sign of Z if using the reverse cut indexing). This is a direct actual Casimir relation on the physical angular fiber. Therefore on either actual χ_±

    ||(L_01−1)χ_±||² = O(1/D+(D+1)/k).

There is no reliance on the old full highest-weight norm comparison at growing D. For the other pairs, cyclic permutation of equal small spins is an actual unitary of the central representation preserving the exact Q triple, so commutes with its unique signed eigenlines. The true geometric pair operators are carried to one another. This is a statement about magnetic representation symmetry, not a diffeomorphism claiming the graph's distinct radial histories are identified. The same bound therefore holds for L_12,L_20 individually on the actual extremal states. By linearity and the triangle inequality it also holds, up to a fixed factor, for EVERY normalized coherent superposition in the actual two-dimensional opposite extreme angular pair. In particular the true individual pair-Casimir measurements on these states concentrate relatively at the corresponding classical thin shape: outside a fixed tolerance δ>0, each normalized deficit probability is at most O((1/D+D/k)/δ²). A finite collection of these generally noncommuting Gram effects can be read jointly by the previous high-success final-event Lueders estimate, since each one has probability tending to one in its expected interval. This gives a real operational concentration of intrinsic shape on these angular states, not just agreement of expectation values.

## Exact true pair mean by Gauss and cyclic symmetry

In either genuine signed extreme eigenstate χ individually, its uniqueness under cyclic permutation implies the three genuine small-pair dot expectations are exactly equal. By the true SU(2) scalar identity for the total first-three spin L,

    2 sum_(i<l small) J_i·J_l
       = L(L+1)−3k(k+1),

so for EVERY such exact signed extreme state their true common expectation is

    ⟨J_i·J_l⟩ = k²−kD+(D²−D)/6,    i≠l<3.

This formula is exact at finite k,D, not a leading coherent-shape approximation. The true diagonals equal k(k+1). All true fourth-row means are supplied by exact Gauss closure. For arbitrary superpositions of the two extreme states the same exact equality of means is not asserted; however the concentration estimate from the preceding section implies their off-diagonals are k²−kD+o(kD) uniformly, which is enough for the following relative comparison.

For a single exact extreme signed state, the small-ray matrix of mean physical flux Grams C has two equal transverse eigenvalues and one collective eigenvalue before the physical factor eta²:

    γ_t = k(D+1)−D(D−1)/6,
    γ_a = (3k−D)(3k−D+1)/3.

Both are strictly positive throughout the genuine stated sublinear regime. For growing D=o(k), γ_t∼kD, γ_a∼3k². On an arbitrary true extreme-pair coherent superposition, the same leading eigenvalue scalings follow from the just-proved off-diagonal error o(kD), small against the transverse eigenvalues and hence also the much larger axial eigenvalue. Thus the four face Gram means reconstruct an actual positive closed near-stretched tetrahedral geometry by the previous exact cofactor/closure construction. Its calibrated classical volume from this matrix of means is

    V_rec=sqrt(2/9) det(C)^(1/4)
         ∼ eta^(3/2) k sqrt[(2 sqrt3/9) D].

The actual true signed extreme spectrum from the genuine Heron congruence has |Q|=4√3 k²D(1+O(D/k)). Thus its actual AL volume on this entire opposite-extreme pair is the same fixed positive eigenvalue, and in the same physical tetrahedral comparison convention V_AL^cal=eta^(3/2) sqrt(|Q|/18),

    V_AL^cal ∼ eta^(3/2) k sqrt[(2 sqrt3/9)D],
    V_AL^cal / V_rec → 1.

A different fixed original AL prefactor is restored as the corresponding constant calibration factor; the actual ordinary H and its volumes are not changed. Unlike the D=6 finite-defect shape where the reconstructed volume contained the extra D+1 and relative transverse fluctuations remained finite, here the genuine original AL and reconstructed Gram volumes agree RELATIVELY in the entire growing sublinear intermediate regime, and the actual relative small-ray flux deficit fluctuations vanish. This proves a true semiclassical intrinsic shape target at growing sublinear defect even when absolute eigenvector closeness to an ideal extremal oscillator fails.

At fixed old physical ell²∼eta k, that common volume scales ell³ sqrt(D/k) and its reconstructed height from the large face scales ell sqrt(D/k); both remain thin when D=o(k). Thus the true angular shape can be relatively semiclassical long before it is nondegenerate at a fixed physical cell scale. At the cyclic equal-small shapes the exact color lengths and Gram equations themselves are meaningful throughout the intermediate D family. What remains is the genuine physical dynamical bridge to these various extreme angular states and then D of order k, when the regular fixed-size shape becomes available.

Lean verifies the exact total-spin pair mean and Gram eigenvalue identities, the Casimir variance algebra and actual cut-deficit polynomial. The true Heron magnitude comparison, physical angular polarization/concentration, cyclic magnetic symmetry, geometric spectral measurement and calibrated reconstruction are analytic. This is a positive kinematical clarification of the missing intermediate near-stretched path, not an assumed dynamical realization or an unconfined proper-time statement.

