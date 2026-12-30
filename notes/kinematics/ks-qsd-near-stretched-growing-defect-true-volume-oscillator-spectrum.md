[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual near-stretched four-ray volume spectrum: uniform two-transverse-oscillator contraction through growing spin deficit

The stretched old-color depth barrier and exact zero-volume departure show that adding a few real arcs starts a genuine low-volume quantum geometry sector, not a frozen source. Here derive its actual central magnetic volume spectrum throughout a much larger near-stretched regime: if the first-three total-spin deficit D grows as o(sqrt(j)), the true four-ray signed cubic has, after dividing by its natural j² frequency, an explicitly spaced two-transverse-boson spectrum with vanishing uniform error. The result includes the exact parity zero branch, sharp order-j² nonzero gap and controlled eigenvectors, and does not freeze actual angular/radial endpoint multiplicities. It is a genuine representation-theoretic asymptotic on actual current spin fibers, not a replacement angular Hamiltonian or a proof of full time evolution between them.

## Exact defect carrier and auxiliary oscillator identification

Take an actual surrounding four-ray Gauss-invariant vertex with genuine CURRENT total ray colors k_0,k_1,k_2,k_3. Let K=k_0+k_1+k_2 and L=k_3 be the first-three total spin required by the singlet, D=K−L>=0 its integral saturation deficit. Assume k_0,k_1,k_2 are comparable to a large scale j (positive fixed lower/upper ratios; in the stretched balancing family these approach the original small-ray scale), and D=o(sqrt(j)). In the genuine magnetic highest subspace of the first-three carrier with total magnetic M=L, the basis occupation numbers n_i=k_i−m_i satisfy

    n_0+n_1+n_2=D,  0<=n_i<=2k_i.

All upper cutoffs are inactive in this regime. There is an exact isometric identification of this M-sector with the degree-D boson Fock space F_D on three modes by the ordinary normalized spin basis, NOT an assumed physical oscillator approximation of the Hamiltonian. The genuine highest vectors of total L are the kernel of the actual collective raising operator J_tot^+ in F_D; their multiplicity is D+1. Indeed J_tot^+ is surjective onto the M=L+1 sector (on each total-spin component above L its raising coefficient is nonzero), and the dimensions differ by (D+2 choose 2)−(D+1 choose 2)=D+1. This identifies exactly the central Gauss intertwiner fiber after coupling to the fourth true spin L.

Under this isometry the genuine spin operators are

    J_i^+ = sqrt(2k_i−N_i) a_i,
    J_i^- = a_i^† sqrt(2k_i−N_i),
    J_i^z = k_i−N_i.

These are exact finite-carrier formulas, using the actual action on the indicated occupation basis. They require no change to the graph or introduction of new physical degrees of freedom. On occupations <=D+1 the scalar inequality |sqrt(1−x)−1|<=C x gives

    ||J_i^+/sqrt(2k_i)−a_i|| <= C (D+1)^(3/2)/j,
    ||J_i^-/sqrt(2k_i)−a_i^†|| <= C (D+2)^(3/2)/j

on the relevant adjacent Fock degrees. The exact square roots never meet their old upper cutoffs.

Let a_col=sum_i sqrt(k_i/K) a_i. The normalized actual collective raising operator J_tot^+/sqrt(2K) differs from a_col by O((D+1)^(3/2)/j) in operator norm. Put P_hw for its actual highest-kernel projection and P_0 for ker a_col on F_D (the latter is precisely the two-transverse-mode degree-D Fock space). Every nonzero singular value of a_col on F_D is at least 1, because a_col^† a_col is the number of occupations in its normalized collective mode. For a unit vector in the actual highest kernel the projection loss outside P_0 is thus at most the above error. Equal kernel dimensions D+1 imply the corresponding principal-angle bound in both directions, giving

    ||P_hw−P_0|| <= C (D+1)^(3/2)/j =: epsilon_j ->0.

This is the true highest-spin constraint contraction, not simply replacing three independently constrained old spins by unrelated Gaussian oscillators.

## Signed cubic and its exact leading transverse spectrum

The actual signed triple on the first three TRUE total ray generators expands as

    q=J_0·(J_1×J_2)
      = sum_(cyclic i,l,m) J_m^z (J_i^- J_l^+−J_i^+ J_l^-)/(2i).

Use the exact occupation formulas on the full degree-D sector and compare with

    q_0=(1/i) sum_(cyclic i,l,m)
                k_m sqrt(k_i k_l)(a_i^† a_l−a_l^† a_i).

The leading q_0 is the second quantization of a single Hermitian three-mode matrix with imaginary real antisymmetric off-diagonals. Its null eigenvector is the collective direction (sqrt(k_0),sqrt(k_1),sqrt(k_2)), and the exact two nonzero eigenvalues are ±ω with

    ω²=k_0 k_1 k_2 (k_0+k_1+k_2)=k_0 k_1 k_2 K.

This follows from the explicit cross-product matrix (equivalently sum of its three upper off-diagonal squared magnitudes), not from choosing a semiclassical oscillator fitting parameter. Therefore q_0 preserves P_0 exactly and its spectrum there is

    ω (2p−D),      p=0,1,...,D.

Its eigenvectors are the actual occupation-number vectors of the two orthogonal transverse complex modes of this antisymmetric matrix, one with positive and one negative eigenvalue. The norm on all F_D is at most ω D.

The actual cubic comparison costs only

    ||q−q_0|| <= C j (D+2)^2.

Indeed in each cyclic term one ladder replacement costs O((D+2)^(3/2)/sqrt(j)), the other normalized-unscaled ladder is O(sqrt(j(D+2))), their product error is O((D+2)^2), and multiplication by the z factor O(j) gives the displayed scale. Replacing the z factor −N_m by zero contributes at most O(D)*O(j(D+1)), the same budget. The actual triple preserves total magnetic M and the first-three total-spin representation. There is no growth from graph angular multiplicity since each fiber is this actual representation.

## Correct identification of the true kernel and the quadratic compression loss

Choose the canonical isometry U:P_0 F_D→P_hw F_D by the polar map

    U=P_hw P_0 (P_0 P_hw P_0)^−1/2 .

The kernel principal-angle bound gives ||(I−P_0)U||=O(epsilon_j), and its diagonal part P_0 U=(P_0 P_hw P_0)^1/2 differs from the identity on P_0 by O(epsilon_j²). Because q_0 commutes P_0, there are NO cross matrix elements of q_0 between P_0 and its complement. Thus the compression difference is quadratically small, not of first order in the kernel rotation:

    ||U^* q_0 U− q_0|_(P_0)|| <= C ||q_0|| epsilon_j²
                              <= C (D+2)^4.

In the last estimate use ω=O(j²), D+1 for its occupation factor, and epsilon_j²=O((D+1)^3/j²). Combining with the actual cubic error yields

    || U^* q U− q_0|_(P_0)|| <= C [j(D+2)^2+(D+2)^4].

Since ω is bounded above and below by positive constants times j², the normalized error tends to zero uniformly in the growing regime D=o(sqrt(j)):

    delta_j <= C [(D+2)^2/j + (D+2)^4/j²] ->0.

This is why the polar quadratic correction matters; multiplying the whole cubic norm by a first-order angle estimate would give an unnecessarily smaller admissible defect growth rate. The construction uses ordinary finite-dimensional spectral bounds and the exact true occupation representation.

## Actual signed volume eigenvalues, parity gap and eigenvectors

On the full four-ray Gauss intertwiner fiber for the surrounding tetrahedral signs the actual oriented cubic is Q=4 q. Coupling the first-three highest space onto the fourth spin L singlet is an exact isometric intertwiner, preserving this scalar operator. By the Hermitian eigenvalue min-max estimate, ordering the true signed cubic eigenvalues in this fiber gives

    Q_p/(4ω) = 2p−D + O(delta_j),   p=0,...,D,

uniformly in p. This is the true signed AL cubic (not just q_0) and an actual asymptotic spectral formula rather than a count of possible volume values. The true imaginary antisymmetric form in a real recoupling basis provides the exact parity conclusion: for even D the dimension D+1 is odd, so a zero eigenvalue is exact; the near-oscillator approximation with spacing two shows it is unique for all sufficiently large j. The other eigenvalues occur in nonzero paired branches with minimum normalized magnitude 2+o(1). For odd D the limiting signed magnitudes are odd integers, so no zero eigenvalue occurs in the regime and the minimum absolute normalized magnitude is 1+o(1). For D=0 the original stretched singlet is exactly zero as already established. The distinct signed levels have uniform positive normalized gap; the standard spectral projection separation estimate then gives convergence (after U identification and arbitrary eigenvector phase) of the genuine one-dimensional signed eigenprojectors to those of the transverse occupation basis, with error O(delta_j).

The actual AL volume eigenvalues in this fiber (common AL normalization c_V suppressed) consequently have the law

    V_p/[eta^(3/2) sqrt(4ω)] = sqrt(|2p−D|)+O(sqrt(delta_j)).

Here sqrt|·| is used through zero with its genuine Hölder bound. For even D the zero eigenvalue remains exact; every other volume has minimum positive order eta^(3/2) j, with the leading sqrt(2) factor in the displayed normalization. For odd D the leading minimum factor is one. Maximal volumes grow as eta^(3/2) j sqrt(D). At fixed old physical length ell=sqrt(eta j), their regularized aspect relative to ell³ is O(sqrt(D/j)), in agreement with the earlier rigorous depth barrier but now with full low-volume spectral detail and parity structure.

For D=1 and the actual one-arc mixed/plus channels this agrees at leading order with their independent exact cubic poles, including the single paired volume value; it is not inferred by fitting those cases. Each old middle graph history or radial-spin multiplicity supplying the same current total labels carries an identical true central spectrum. Their multiplicity factor is not removed by the auxiliary highest-weight isometry; the result applies to every such actual invariant fiber.

This gives a concrete near-degenerate geometric spectral bridge through growing arc/spin deficit, from the stretched zero-volume singlet to a two-mode low-volume tower, with controlled genuine eigenvectors and nonzero spectral gap. It does not yet determine all original E/T matrix elements between successive D, prove the autonomous ordinary QSD physical propagation up the tower, or extend across D~j into the nondegenerate smooth metric sector. Those are the remaining dynamical questions, rather than a lack of a true geometric spectral description. Lean verifies the exact frequency-square algebra, occupation spacing/parity and scale budgets. The SU2 highest-kernel isometry, operator norm estimates and actual eigenvalue/eigenvector perturbation are analytical.

