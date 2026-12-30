[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact Heron diagonal congruence gives the true near-stretched AL volume spectrum for every sublinear deficit

The previous genuine highest-weight oscillator contraction controlled signed AL cubic eigenvalues with vanishing ABSOLUTE error in units j² for D=o(sqrt(j)). The actual four-ray Heron recoupling formula affords a sharper result: factor its exact neighboring bonds, compare them with a spin-D/2 generator, and use an explicit positive diagonal congruence whose entries differ from one by O((D+1)/j). This gives RELATIVE control even of the smallest nonzero signed eigenvalue over the full larger regime D=o(j); no accumulation of a large operator-norm error obscures the low-frequency spectrum. It also identifies the empirical large-defect volume law and genuine near-zero eigenvectors. The calculation is on the actual central gauge-invariant current-spin fiber, not an arbitrary oscillator truncation.

## Factor the true Heron bonds at the stretched edge of the actual cut interval

Let the first three genuine current total-spin labels k0,k1,k2 be comparable to large j, K=k0+k1+k2, and fourth label k3=L=K−D (D integral nonnegative). Write A=k0+k1. For D much smaller than each k_i, the real intermediate pair cut interval on the four-ray Gauss fiber is exactly

    a=A−D, A−D+1, ..., A.

Indeed the first-pair lower triangle difference is well below A−D since D<2 min(k0,k1), while the second-pair lower difference is k3−k2=A−D. The respective upper bounds are A and k2+k3=A+2k2−D>=A. Thus the actual dimension is exactly D+1, as in the independent highest-weight description. Both D=0 and the genuine admissible parity are included.

In the normalization of the preceding actual oriented Q=4 q012 volume recurrence, its positive magnitude of adjacent Heron matrix entry between cuts a−1 and a is

    h(a)^2=T_01(a) T_23(a)/(4a²−1),
    T_il(a)=[(k_i+k_l+1)²−a²][a²−(k_i−k_l)²].

Choose the same fixed diagonal cut-basis phases making the signed Q a real symmetric nearest-neighbor matrix with positive off-diagonal bonds; equivalently all conclusions can be in its usual imaginary antisymmetric Hermitian representation. For r=A−a=0,...,D−1, the two exact numerator factors expand to

    T_01(a)=(r+1)(2A+1−r)(2k0−r)(2k1−r),
    T_23(a)=(2k2−D+1+r)(2K−D+1−r)(D−r)(2A−D−r).

The denominator is (2A−2r−1)(2A−2r+1). These are the actual four-spin Heron factors including the important +1 offsets, not a large-spin replacement imposed at the outset. Define

    ω=sqrt(k0 k1 k2 K),
    h_r^0=4ω sqrt((r+1)(D−r)).

The leading matrix Q0 with these ideal bonds is precisely 8ω times a standard spin-D/2 generator (J_x in the real phase basis or J_y in the imaginary phase basis). Its EXACT eigenvalues are 4ω(2p−D), p=0,...,D. This is the same two-mode signed spectrum obtained by the independent true highest-weight oscillator method, now in the actual intermediate cut r basis.

The real actual coefficient ratio c_r=h(A−r)/h_r^0 is strictly positive. Removing (r+1)(D−r) and its exact prefactor 16ω² leaves only six large affine factors and the two large denominator factors. At D=o(j), each large factor is a fixed comparable-to-j leading constant times [1+O((D+1)/j)] uniformly in r. Their logarithmic derivatives with respect to r are bounded by C/j on the entire real interval [0,D−1], since all large positive factors stay a fixed distance from zero in normalized units. Therefore

    sup_r |log c_r| <= C(D+1)/j,
    |log c_(r+1)−log c_r| <= C/j.

These bounds are uniform over any near-stretched current spin tuple with the stated comparability constants. They also hold with finite constants if D/j is restricted to a sufficiently small fixed interval, where the affine factors remain positive and large.

## Exact positive diagonal congruence, avoiding accumulated off-diagonal error

For D>=1 define positive diagonal entries d_0,...,d_D by

    log d_0=(log c_0)/2,
    log d_(r+1)=log c_r−log d_r.

Then d_r d_(r+1)=c_r exactly, so with S=diag(d_r),

    Q = S Q0 S

EXACTLY in the same actual intermediate recoupling basis (after the harmless common phases). This is a diagonal congruence, not a similarity claiming identical eigenvalues. Its size is controlled much better than summing each possibly O(D/j) edge error: the two-step recurrence is

    log d_(r+2)=log d_r+[log c_(r+1)−log c_r].

The even and odd log subchains each begin at half log c_0 and accumulate at most D/2 of the O(1/j) adjacent differences. Hence

    ||log S|| <= epsilon_j=C(D+1)/j,

with no D²/j growth. D=0 is the exact zero cubic on the stretched singlet and needs no congruence construction. The new estimate is a property of the ACTUAL slowly varying Heron coefficient ratios; for an arbitrary alternating perturbation to the ideal oscillator the same conclusion would not follow.

## Relative signed eigenvalues and the actual low-volume gap for D=o(j)

For Q=S Q0 S, set y=S x. Its generalized Rayleigh quotient is

    <x,Q x>/||x||² = <y,Q0 y>/<y,S^−2 y>.

The denominator is between exp(−2 epsilon_j)||y||² and exp(2 epsilon_j)||y||². On any subspace where the quotient is positive these give the corresponding multiplicative bounds for the positive Rayleigh values. The standard min-max principle applied to the positive ordered eigenvalues (choose the first k positive eigenspaces for the lower bound; apply the inverse quotient comparison to the actual first k positive eigenspaces for the upper bound) gives

    exp(−2 epsilon_j) λ_k^+(Q0)
          <= λ_k^+(Q) <= exp(2 epsilon_j) λ_k^+(Q0).

Apply the same argument to −Q for the negative magnitudes. The inertia including zero multiplicity is exactly preserved by this invertible congruence. Hence, in signed order and with the exact possible zero level, every nonzero true eigenvalue obeys

    Q_p = 4ω (2p−D) exp(O((D+1)/j)).

The error here is RELATIVE to each actual level's signed magnitude. It is not the previous absolute O(D²/j) after scaling by ω, so it still yields sharp near-zero gap information when D grows much faster than sqrt(j), provided D=o(j). In particular the even-D unique exact zero and next magnitude 8ω(1+o(1)), or the odd-D minimum magnitude 4ω(1+o(1)), now hold for all sublinear saturation deficits. No new physical spectral regularity assumption is needed. The actual AL volume eigenvalues have the same relative error with half the log bound:

    V_p=c_V eta^(3/2) sqrt(4ω) sqrt(|2p−D|) exp(O((D+1)/j))

for the nonzero levels, with the exact zero level retained.

For eigenvectors near the center of the signed ladder we also obtain a sharp extension. If x is a normalized true eigenvector and y=Sx/||Sx||, then Q0 y=λ S^−2 y. Its residual relative to the ideal oscillator eigenvalue is bounded by C |λ| epsilon_j, including the relative eigenvalue approximation. Since the ideal signed spacing is 8ω, the true low-index eigenvectors with fixed |2p−D| have norm distance O(epsilon_j) (up to phase) from the corresponding actual cut-basis oscillator eigenvectors after the positive scaling. More generally the bound includes |2p−D| epsilon_j. For the exact even zero, the true zero vector is exactly proportional to S^−1 times the ideal spin-D/2 zero eigenvector. No claim that all high signed-|p| eigenvectors converge in this larger regime is made.

## Growing-defect empirical actual volume law

When D→∞ but D=o(j), the uniform relative formula proves the empirical signed spectrum normalized by 4ω D converges to the uniform distribution on [−1,1], since the ideal values (2p−D)/D are a uniform mesh and the maximal normalized displacement tends to zero. The actual normalized AL volume spectrum of that same true central gauge-invariant fiber,

    V_p/[c_V eta^(3/2) sqrt(4ω D)],

then has the limiting CDF t² on 0<=t<=1 (density 2t), by the continuous map x→sqrt(|x|) and uniform signed-spectrum convergence. This is the equal-count/dimension empirical spectral law of the actual volume on that invariant fiber; it is NOT a statement about a particular dynamically prepared physical state's spectral probability law. Each genuine fixed-current-spin radial multiplicity yields the exact same central spectral distribution and does not change the normalized count.

Thus the near-stretched low-volume description now covers the whole sublinear actual spin-defect regime, including the former sqrt(j)−to−j gap of the highest-kernel perturbation. The required original dynamical transitions between those successive fibers, and eventually from D=o(j) to a regular D~j sector, remain separate; no continuum time evolution claim follows solely from this spectral information. Lean verifies the exact factorized Heron polynomials and two-step logarithm recurrence algebra. The actual recoupling spectrum formula, positive diagonal congruence construction, min-max relative bounds, eigenvector estimates and empirical law are analytical.

