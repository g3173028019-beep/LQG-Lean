[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual temporary near-zero AL clusters: second-order splitting, exact single-spinor zero, and controlled ordinary Euclidean volume expansion

The previous packet extended the stretched low-volume oscillator spectrum to actual TEMPORARY open-spin source carriers of original QSD by an O(j^(3/2) sqrt(D)) cubic correction. Near the exact zero-volume branch that perturbation estimate alone is too crude, because fractional volumes are sensitive to even small signed cubic eigenvalues. Here exploit the true angular-momentum selection rules and signed-cubic reality: the FIRST-order perturbation vanishes exactly inside the union of closed-like zero branches. The actual temporary near-zero cluster can therefore split only in second order O(j D), not O(j^(3/2) sqrt(D)). For the genuine SINGLE fundamental open spinor of the ordinary Euclidean insertion, its one possible zero multiplicity remains exactly zero by signed cubic parity. This permits a controlled first-order volume expansion on the Euclidean temporary word without an artificial regular positive-volume cutoff around that genuine zero. Larger nested Lorentzian temporary sectors may retain a small split zero cluster and have an extra leading contribution to track.

## Exact vanishing of the first-order zero block

At fixed current total-ray spins in the already specified near-stretched regime k_i~j for the first three, let g be the bounded actual total open source spin (fixed by the finite number of actual temporary spinors). Write D_L=K−L for the allowed first-three coupled representations; they lie in the finite interval near D0=K−k3 and differ by integer steps. The actual full oriented signed cubic has the exact decomposition

    Q = A+E,
    A=4 q012,
    E=T·G,
    T=−J0×J1+J0×J2−J1×J2.

The true closed-L signed spectrum of A in each allowed first-three multiplicity space has a unique zero branch exactly when D_L is even; otherwise none, and all nonzero levels have a gap of order j² even for D_L=o(j), by the exact Heron congruence. On the fixed g multiplicity space put P the total projection onto these zero branches across L, and R=I−P. Coupling to the fourth ray for total g adds multiplicity one; the common magnetic 2g+1 factor is immaterial to this scalar cubic matrix.

The crucial identity is

    P E P = 0.

Proof: T is a genuine rank-one vector operator with respect to the first-three total SU2, as each cross product of two distinct first-three vectors is a vector. Its components can connect first-three L only to L,L±1 (ordinary tensor product with rank one). The total G generator acts within existing first-three L and cannot change this selection rule. Thus E cannot connect two distinct closed A-zero branches: even D_L means their L values differ by at least two. In a SAME L zero branch the multiplicity is single. E is a genuine scalar for total G, and in a real spin-coupled basis its multiplicity matrix is imaginary antisymmetric: the signed cubic Q and closed triple A are both imaginary Hermitian matrices, hence their difference E is too. Its diagonal on a one-dimensional real zero-vector branch therefore vanishes exactly. The zero eigenvector of A can be chosen real in that basis. This proves the stated block identity, not a smallness estimate. No total source Gauss spin was set to zero.

## Exact second-order bound for the true small temporary spectrum

On the fixed g multiplicity block the uniform closed nonzero gap is Δ>=c j², and previous actual open correction estimate gives

    ||E|| <= C_g j^(3/2) sqrt(D0+g+2) = e,

so e/Δ→0 for D0=o(j). If P=0 there is no small cluster; suppose P nonzero. For large j the actual Hermitian Q has precisely rank(P) eigenvalues in the small central cluster separated from the other bands, by ordinary spectral perturbation and the true A gap. If Q u=λ u with |λ|<=Δ/3, project the actual eigenvalue equation into P and R. Since P A=0, PEP=0, solve the second equation:

    R u = − [R(A+E−λ)R]^-1 R E P u.

The true inverse on the R space exists with norm O(Δ^-1) for these small λ because e and |λ| are separated from the A nonzero spectrum there. Substituting into the P equation gives the exact Schur relation

    λ P u = − P E R [R(A+E−λ)R]^-1 R E P u.

P u cannot vanish for such an eigenvector. Thus the entire actual small-cluster spectrum satisfies

    |λ| <= C e²/Δ = O_g(j (D0+g+2)).

This is the first nonzero possible split scale. It is parametrically smaller than j^(3/2)sqrt(D) for sublinear D. The leading effective matrix, if needed for computing the genuine split volume rather than just bounding it, is

    −P E R (R A R)^−1 R E P,

with replacement error O(e³/Δ²) plus the still smaller λ term obtained from the elementary resolvent difference. It is a true quantum low-volume effective matrix on the exact closed-zero cluster, not a regular scalar Taylor derivative at vanishing volume. In a real multiplicity basis the sign-reversal property is retained.

The actual small-cluster projector P_small differs from P in norm by O(e/Δ), by the standard separated spectral-projection estimate. Its true temporary AL volume has norm at most

    C_g eta^(3/2) sqrt(j(D0+g+2))

on that small cluster. Moreover this bound applies to the volume acting on any normalized state ψ in the original P zero-block itself, including its leakage out of the actual cluster: Qψ=Eψ, and on the high complement with |λ|>=cΔ,

    ||sqrt(|Q|)(1−P_small) ψ|| <= ||Qψ||/sqrt(cΔ).

The right side is O(e/sqrt Δ)=O(sqrt(j(D0+g+2))). The actual low-cluster contribution has the same bound. Thus no crude full-volume norm times projection-angle loss is needed; a true closed zero input has weighted temporary volume controlled on BOTH spectral pieces. This is the natural order sqrt(j) at fixed defect that the exact stretched one-arc computation found.

## The actual single auxiliary fundamental zero cluster has exactly zero volume

For the ordinary Euclidean holonomy-volume commutator there is one genuine temporary fundamental spinor at the source. Starting from the Gauss invariant old state, the combined total g is exactly 1/2, not a mixture of large magnetic total colors. In each actual current ray-spin tuple there are at most two allowed first-three L values, k3−1/2 and k3+1/2, whose genuine defects differ by one. Thus at most one is even and supplies a closed A-zero branch. If only one of the possible L values is admissible the same statement is immediate. The small true Q cluster therefore has multiplicity at most one. Because the actual Q multiplicity matrix is imaginary antisymmetric, its eigenvalues occur in ± pairs; the separated symmetric small cluster with multiplicity one can only be an EXACT zero. If there is no closed zero branch, no actual small zero cluster occurs. This is a result about the genuine combined-ray spin blocks of the ordinary temporary volume, not a supposition that the temporary insertion leaves Gauss=0.

For larger bounded g (which may occur in the actual nested ordinary Lorentzian word) there may be several closed zero branches of different L separated by two; their first-order direct matrix entries still vanish, but second-order mixing through nearby nonzero levels can yield genuine paired small eigenvalues. One cannot substitute exact zero for that larger temporary cluster without analyzing the displayed second-order matrix.

## Smooth first-order actual Euclidean temporary volume expansion through its true zero level

Normalize the true signed cubic at each actual temp block by j²:

    A_bar=A/j², E_bar=E/j²,
    ||E_bar|| <= C sqrt((D0+2)/j)

for the single-spinor case. All its nonzero actual eigenvalues and those of A_bar are separated from zero by a fixed positive constant c on the sublinear defect regime. The possible isolated zero level is EXACTLY zero on both. Hence choose a fixed smooth real even function f on R agreeing with sqrt(|x|) for |x|>=c/2 and identically zero sufficiently near zero. Its functional calculus is EXACTLY the true normalized fractional volume on both these actual operators, despite the original volume's non-differentiability at zero. This is not imposing a new regularized volume on a small nonzero spectrum: no such nonzero spectrum lies near zero in the actual single-spinor block.

The ordinary smooth operator derivative and remainder can be chosen uniform even if D grows and the norm of A_bar grows: take f as above, with its large-|x| derivatives inherited from sqrt(|x|). Then f'' is integrable, has integral zero, and f''=O(|x|^−3/2) at large |x|. Its Fourier transform near frequency t=0 is O(|t|^1/2), by subtracting its zero integral and splitting ∫min(|t x|,2)|f''(x)| dx at |x|=|t|^-1. Away from zero high-order derivative integrability yields rapid decay. Consequently the Fourier transform of f away from a constant at zero behaves at most O(|t|^−3/2) near zero and decays to any prescribed high power at infinity. The Fourier-Duhamel representation of f on bounded self-adjoint matrices (using f(0) subtraction) therefore has finite integrals of |t| and t² times this Fourier weight. The first and second variation bounds depend only on f, not on the norm of these matrices or their dimension:

    f(A_bar+E_bar)
        = f(A_bar) + Df_(A_bar)[E_bar] + O(||E_bar||²),

where the exact first derivative on actual spectral blocks is their divided difference of f, including the true zero-to-nonzero blocks. This also holds when D grows sublinearly, since the chosen nonzero spectral margin is fixed in normalized units. Restoring volume normalization,

    V_temp = c_V eta^(3/2) j [
           f(A_bar)+Df_(A_bar)[E_bar] + O((D0+2)/j)].

The Euclidean word's fixed eta^-1 factor turns the volume expansion remainder into O(sqrt(eta) (D0+2)). Thus for D0=o(sqrt(j)) this remainder is smaller than the natural selected Euclidean scale sqrt(eta j) demonstrated by both exact stretched transitions. This is a controlled genuine volume-insertion expansion THROUGH its true zero level, not a formal Taylor expansion of sqrt|Q| around an unspecified zero. It reduces an actual near-stretched Euclidean mixed-transition calculation to its true first-order divided difference and the genuine spinor recoupling maps. Those maps and the possibly comparable leading difference with the original closed volume must still be evaluated; one cannot infer nonzero transitions at every D solely from the expansion.

For larger auxiliary total g with small nonzero split cluster, the volume in that cluster can contribute at order eta^(3/2) sqrt(j(D0+g+2)), the same potential order as the first correction from the other blocks. Replacing that cluster by a smooth exact-zero cutoff would then drop a real contribution. The displayed second-order effective cubic matrix is the appropriate input for that part of the actual nested Lorentzian analysis. This sharpens both the available Euclidean calculation and the remaining low-volume difficulty of the actual T word.

Lean verifies the exact Schur substitution and actual angular rank-one parity separation/count and scale arithmetic; the true magnetic selection, imaginary antisymmetric multiplicity, spectral Schur bound and smooth analytic operator expansion are analytical.

