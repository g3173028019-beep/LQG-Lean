[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Trace-norm convergence and entropy convergence for the actual whole Perron-normalized half channel

The common actual full EPRL transfer T_all is compact and, in the true reflected-half vectorization and actual seam phase, a completely positive self-adjoint operator Phi on the countable physical HS space. Its actual common pressure rho_*>0 is attained among finitely many external h sectors. Let Y be the genuine positive unit HS maximal-support Perron eigenoperator of Phi, D=Y² its actual stationary half density. The previous results established its faithful support normalization and finite-dimensional persistent observable algebra, with convergence in genuine KMS L² and weak-star topology; perron-half-density-tail.md gives full entropy and physical spin-tail properties of D. Here we prove actual TRACE NORM convergence for ALL normal half-state preparations on that support, and additional uniform relaxation and entropy consequences for a natural class of initial densities dominated by D. We do not identify the CP Perron similarity with the raw ordinary spin amplitude or a continuous proper-time gravity evolution. Every integer step of the CP channel is conjugate to the original unmeasured whole operator on its genuine Perron support as previously proved.

## 1. The actual predual sandwich intertwines the original normalized physical S

Let K_Y be the true support of Y, blockwise over all actual half label and seam entries. Its genuine bounded observable algebra is the direct product of those support operator algebras with predual the corresponding trace-class direct sum. The actual Perron-normalized Heisenberg channel E is normal unital CP and D-stationary (all genuine A_i entered its support Douglas factors). The normal state predual E_* is trace preserving CP, a contraction in trace norm. Define the original pressure-normalized physical HS transfer S=Phi/rho_* restricted to the support corners. Its complete actual conjugacy to this bounded channel is

    Gamma_Y(E W) = S Gamma_Y(W),
    Gamma_Y(W) = Y^(1/2) W Y^(1/2).

Note that Y^(1/2) belongs to S_4 and ||Y^(1/2)||_4=1. The SAME sandwich on HS operators now defines a different, trace-class-valued embedding

    J_Y(X) = Y^(1/2) X Y^(1/2) in S_1.

Indeed Schatten Holder with exponents 4,2,4 gives ||J_Y(X)||_1<=||X||_2. It is the actual adjoint of Gamma_Y for the adjoint-compatible trace/dot pairings: for self-adjoint X and W the real trace pairing is Tr(J_Y(X) W)=<X,Gamma_Y(W)>_2, and extend sesquilinearly to general operators. The true physical HS self-adjointness of S gives for every bounded observable W by that pairing

    Tr[E_* J_Y(X) W]
       = <X,Gamma_Y(E W)>_2
       = <X,S Gamma_Y(W)>_2
       = <S X,Gamma_Y(W)>_2
       = Tr[J_Y(S X) W],

with adjoints inserted consistently for complex operators. Bounded observables separate the trace class, so

    E_* J_Y(X)=J_Y(S X)                                    (1)

for EVERY HS X on the genuine support. Domain validity here uses the Schatten products, not a bounded inverse of a compact stationary density. In particular the exact ordinary integer-depth iteration E_*^k(J_Y X)=J_Y(S^k X) follows by induction. No intermediate tag projection is used. The cut support already arises from the actual eigenoperator, not a separately measured geometric regulator.

## 2. True trace-norm convergence for every normal state, not just equilibrium L² observables

Let E_+,E_- be the orthogonal HS spectral projections onto +1 and -1 of the actual S on this support. Since S is compact and self-adjoint, there is a fixed gamma_gap<1 bounding the absolute values of its remaining eigenvalues (take zero if no remaining nonzero eigenvalues). Its actual powers converge in HS operator norm as follows:

    S^(2k) -> E_+ + E_-,
    S^(2k+1) -> E_+ - E_-,
    (S^k+S^(k+1))/2 -> E_+,

with errors no larger than gamma_gap^(2k), gamma_gap^(2k+1), gamma_gap^k respectively (for the adjacent mean, use |(1+lambda)/2|<=1 off the two peripheral endpoints). The positive principal E_+ corresponds exactly to the true persistent observable algebra and the possible E_- to its period-two extension, as in the established peripheral algebra theorem. These are actual original normalized whole band powers, not projected geometric powers.

For any trace-class initial operator sigma=J_Y(X) with X HS, (1) and the sandwich contraction give immediate TRACE NORM convergence of its physical predual trajectories. For example

    || (E_*^k+E_*^(k+1))(sigma)/2 - J_Y(E_+ X)||_1
      <= gamma_gap^k ||X||_2.                               (2)

Analogous even and odd formulas hold with J_Y(E_+ X +/- E_- X) at the respective powers. These limits are positive and trace preserving on any positive density in the image because the actual predual maps and their adjacent averages are.

To remove the image restriction, exhaust the true positive support of Y by finite projections R_j onto finitely many eigenvectors with nonzero eigenvalues (across finitely many blocks). They converge strongly to identity on that support. For any trace-class sigma, the finite compressions sigma_j=R_j sigma R_j converge to it in trace norm. Each compression is in the image of the actual sandwich J_Y: set X_j=Y^(-1/2) sigma_j Y^(-1/2) using the inverse only inside that particular finite positive spectral subspace. This X_j is finite-rank HS and there is no global bounded-inverse hypothesis. All actual E_*^k and adjacent averages are uniformly trace-norm contracting on trace class. Therefore convergence on this dense image from (2) extends by the usual contraction approximation argument to strong TRACE NORM convergence on EVERY normal initial half-state:

    Lambda_even(sigma)=lim_{k->infty} E_*^(2k)(sigma),
    Lambda_odd(sigma)=lim_{k->infty} E_*^(2k+1)(sigma),
    Lambda_avg(sigma)=lim_{k->infty} (E_*^k+E_*^(k+1))(sigma)/2.

The limits are well-defined linear trace-norm contractions, positive, trace preserving and completely positive (apply the same finite-matrix amplification and density argument). They need not converge in channel norm uniformly over all normal states, and no such assertion is made. The adjacent limit is the predual of the genuine persistent-algebra conditional expectation: its dual agrees on every HS sandwich functional by (1) with the previously established normal conditional expectation and therefore on all bounded observables by dense trace-class separation. The even/odd limits have the expected actual period-two structure: continuity of E_* on trace class yields E_* Lambda_even=Lambda_odd, E_* Lambda_odd=Lambda_even, and their mean is Lambda_avg. If there is no negative peripheral sector, both equal Lambda_avg, so the sequence itself converges in trace norm. If additionally the true fixed observable algebra is only the scalars, the limit of every normal density is the actual D. This last condition is not established for the present EPRL model; in general the actual finite persistent algebra preserves its own quantum information. We give no assertion of uniqueness or mixing beyond that algebra.

For a concrete finite approximation error for any actual positive normalized sigma, put eps_j=Tr((1-R_j)sigma) and let y_min,j>0 be the smallest true Y eigenvalue in R_j. Using sigma^(1/2) and Holder,

    ||sigma-R_j sigma R_j||_1
       <= ||(1-R_j) sigma||_1 + ||R_j sigma (1-R_j)||_1
       <= 2 sqrt(eps_j).

Moreover ||X_j||_2<=y_min,j^-1 ||sigma_j||_2<=y_min,j^-1. Thus the genuine adjacent trajectory differs in trace norm from its own limiting density by at most

    4 sqrt(eps_j) + y_min,j^-1 gamma_gap^k.

This is a constructive bound for any chosen finite positive spectral support of the actual Y, valid for every k and j. It explains why arbitrary trace-class states enjoy convergence but a uniform rate over them is not asserted when the actual Y has arbitrarily small eigenvalues. The actual common all-h gamma_gap is strictly smaller than one off the peripheral spectrum by global compactness; we have not numerically evaluated it, nor assert a uniform gap for individual growing-h normalizations.

## 3. Uniform trace relaxation for true D-dominated initial states

A natural regularity class is initial densities sigma>=0, Tr sigma=1 with sigma<=C D, where D=Y² is the actual stationary state. For this class the order domination persists at every actual depth because the true predual is positive and D-stationary, and also in all its trace-norm limits. The exact Douglas two-sided support factorization gives sigma=Y B Y with 0<=B<=C I on the true Y support. (Prove the bounded positive form first on the dense range of Y using the displayed order, then extend.) Therefore sigma=J_Y(X) with X=Y^(1/2) B Y^(1/2) belonging to HS, and ||X||_2<=C by the Schatten 4, bounded, Schatten 4 estimate. Equation (2) immediately gives the UNIFORM genuine adjacent trace relaxation

    || (E_*^k+E_*^(k+1))(sigma)/2 - Lambda_avg(sigma)||_1
       <= C gamma_gap^k,

and the analogous uniform even/odd rates at their respective depths. This bound concerns the actual unconditioned integer-depth half-state transfer after Perron normalization and no chosen intermediate geometry. It uses the actual physical pressure similarity, not a claim that the original raw T is trace preserving.

## 4. Entropy convergence in that true dominated class

From the previous proved Perron half-density estimate, the actual half spin-log budget K has stationary tail Tr(D 1_(K>L))<=C0 (1+L)^B 2^(-2L/9). The actual half projection Q_L onto K<=L has rank at most C0 (1+L)^21 2^L. Moreover D's eigenvalues p_n satisfy p_n<=C n^-11/9 polylog n, so D belongs to S_q for every q>9/11. These are properties of the original complete principal state, not a finite regulator.

Every density tau dominated by C D therefore has a uniform true spin-tail bound p=Tr((1-Q_L)tau)<=C C0 (1+L)^B 2^(-2L/9), and the tail expectation Tr[K (1-Q_L) tau] has the same exponential factor times an enlarged polynomial in L. To see the latter use the scalar K probability distribution and sum its tail beyond L. These trace identities are valid even when tau does not commute with the physical spin projection. The logarithmic-budget Hamiltonian K is diagonal in actual physical half colors/tags and has finite Gibbs partition Z_beta=Tr e^(-beta K) for every beta>log 2, by the rank growth and the finite true h support. This is a purely dimensionless budget used for an entropy bound, not a physical thermal Hamiltonian.

For a density tau in the dominated class, split it into its normalized inside tau_in=Q_L tau Q_L/(1-p) and outside tau_out=(1-Q_L)tau(1-Q_L)/p when p>0. Dephasing between these two complementary projectors increases von Neumann entropy by at most the binary entropy h2(p); this follows by recording the binary outcome in an ancillary system of two states and applying subadditivity (its entropy equals h2(p)). The block-diagonal entropy identity is

    S(dephased tau) = h2(p)+(1-p) S(tau_in)+p S(tau_out).

The finite-dimensional inside entropy is at most log rank Q_L. For the outside part the Gibbs entropy variational inequality on the actual trace-class e^(-beta K) gives

    p S(tau_out) <= beta Tr[K (1-Q_L)tau] + p log Z_beta.

These inequalities are justified by finite rank approximation/monotone positive energy bounds if needed; all the right hand terms are uniformly finite by actual D domination. Consequently the difference between S(tau) and S(tau_in) is bounded in absolute value by at most

    2 h2(p)+p log rank Q_L
       + beta Tr[K (1-Q_L)tau] + p |log Z_beta|,

which tends to zero as L grows, UNIFORMLY over the class tau<=C D. This is a genuine physical spin-budget continuity bound, not an unqualified assertion that trace norm convergence preserves infinite-dimensional entropy.

Apply it to the actual dominated trajectories E_*^(2k)(sigma), E_*^(2k+1)(sigma), the actual adjacent means and their respective limiting states, all dominated by C D. For each fixed finite Q_L with p<1/2 their normalized compressed states converge in trace norm; finite-dimensional entropy continuity gives convergence of inside entropies. The uniform tail just proved then yields convergence of their true full von Neumann entropies to those of their corresponding limit states. For dominated states the quantitative trace error is O(C gamma_gap^k); choosing L proportional to k so that 2^(-2L/9) is at most gamma_gap^k (if gamma_gap=0 there is immediate convergence) and using finite-dimensional entropy continuity gives a bound of order gamma_gap^k times a fixed polynomial in k, with constants depending on the true fixed channel and C. We do not claim entropy monotonicity for von Neumann entropy, convergence for arbitrary states outside this bounded-domination class, or a uniform growing-h continuum timescale.

Relative entropy with respect to the actual D also converges for this dominated class. Indeed -log D is a nonnegative observable on its true positive support (D has trace one), with finite D expectation by the proven finite entropy. For any tau<=C D its expectations on the spectral tail of -log D are bounded by C times that D tail, tending to zero. Bounded truncations of -log D give continuous expectations under the true trace-norm convergence. Hence the full expectations converge and, together with the von Neumann result, so does

    D_rel(tau || D) = - S(tau) + Tr[tau (-log D)].

All states/limits considered are supported on the true Y support, have finite relative entropy and trace one. One can quantify the uniform D tail even exponentially in the logarithmic cutoff using Tr D^q<infinity for any 9/11<q<1: on p_n below e^-M, p_n (-log p_n)<=C_q e^(-(1-q)M/2) p_n^q. This ensures that the entropy pairing is not hiding an unbounded inverse of a stationary eigenvalue. The limiting relative entropy may remain positive if a nontrivial actual persistent algebra preserves information, and the odd sector can differ from the even limit. No actual uniqueness or physical thermalization claim is inferred beyond this precise channel result.

## 5. Verification

PerronPredualConvergence.lean verifies the finite realified adjoint intertwining nucleus: if the observable embedding intertwines the channel with a self-adjoint physical transfer, its adjoint embedding intertwines the predual with that SAME transfer. The existing actual ordinary operator, support Perron CP normalization, stationary spin-tail and density spectral bounds provide the analytic hypotheses here. Schatten duality, compact spectral convergence, trace-class density approximation and order/entropy continuity are proved explicitly above. No new alternative model, prior-paper correction, geometric branch coding, external communications or large tests are needed.
