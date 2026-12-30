[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original closed connection LQC: actual quantum clock readout resolves the alternating recollapse timing asymmetry

CP13 original Corichi–Karami [arXiv:1105.3724](https://arxiv.org/pdf/1105.3724), actual ordered quantum constraint Eq. (37)–(38), associated effective Hamiltonian Eq. (45). This is a concrete bounded relational holonomy-volume measurement for the true quantum state propagated through the entire alternating cycle in the previous packet `closed-connection-physical-full-cycle.md`. It resolves the leading scalar-clock timing asymmetry of `closed-connection-alternating-times.md`, a distinction not accessible merely by looking for the maximum of a broad volume wavepacket. Finite Lean verifies the timing/sign algebra; observable probability estimates are analytic.

Take the same fixed exceptional positive tail, matched source normalization, gamma²>1/24 and high-frequency physical Gaussian Psi_N projected to the actual positive spectrum. Let w=omega, N=w/√a, n=V/(2L), D=D0 n^-1/3, q=a n²[(sin k-D)^2+gamma²D²], b=a gamma²D0². The prior full-cycle theorem gives norm agreement, uniformly through any fixed number of cycles, between the actual clock-evolved physical state and the source orbit-centered moving Gaussian w(t). Its adaptive width is O((n(t)/√N) log N), and momentum width O((√N/n(t)) log N), with the same Gaussian derivative/moment bounds. No more stringent norm-error rate is assumed here.

## 1. Actual bounded measurement resolving a smaller timing scale

Define the explicit source holonomy/volume readout on the counting-measure gravitational initial-data Hilbert space

    W = S-D(n),    S=sin(lambda beta)

with the actual Hermitian step-two sine S and diagonal D0 n^-1/3 on n≥1. It is bounded and self-adjoint (S compressed to the positive tail, boundary finite). This is the same combination that vanishes at the source connection effective recollapse in Eq. (46). Since the physical state is in the positive-frequency range P_+, its genuine relational measurement in that space can be represented by the normalized POVM

    E(A)=P_+ 1_A(W) P_+,

evolved by the true physical scalar-clock unitary. Its probability in a physical state is exactly the original full-space bounded spectral measure of W in that state, so no commutation of W with the positive spectral projector is assumed. This is an operational holonomy/volume diagnostic, not an unjustified claim that W itself preserves the positive-frequency subspace as a self-adjoint operator.

Near a recollapse, n(t)~ n_r=b^-3/4 w^3/2 = C N^3/2. For the moving Gaussian g_t the true finite shift estimate gives

    ||(S-sin(k(t)))w(t)||≤C (√N/n(t)) log N
                         =O(N^-1 log N).

Indeed each shift of the envelope differs from its central value by its first derivative norm; the phase is factored exactly. The same bound holds for the variable volume readout:

    ||(D(n)-D(n(t)))w(t)|| ≤ C n(t)^(-4/3)
                                 (n(t)/√N) log N
                           =O(N^-1 log N).

Here the gaussian tail outside the adaptive neighborhood is superpolynomially small; D is bounded on the exceptional positive tail. Thus the true bounded W spectral variance around its source orbit value satisfies a strong scaled concentration:

    N^(5/6) ||(W-(sin k(t)-D(n(t))))w(t)||→0.

To transfer this to the exact physical unitary state, use its norm closeness to w(t): probabilities under *any* spectral projection, even the projection of the N-dependent scaled readout, differ by o(1). It is not necessary, and would not be justified from just o(1) state norm error, to multiply that norm error by the diverging rescaling to compare expectations. This probability argument with the original compressed spectral measure is the proper way to infer the scaled readout on the physical state.

## 2. Effective recollapse slope and scaled timing profile

At either actual source recollapse, sin k_r=D(n_r), n'_r=0, and q_n=(4/3)b n_r^(1/3). The exact k derivative for the deparameterized source Hamiltonian is

    k'_r = - q_n/(2w)
          = -(2/3)b^(3/4) w^-1/2.

Let sigma_j=lim cos k_r=+1 at the first recollapse after the larger-volume bounce, -1 at the second, and +1 at the third. In N variables put

    C_r = 2 b^(3/4)/(3 a^(1/4)) > 0.

Since the derivative of D(n(t)) vanishes at the recollapse, the classical readout W_cl=sin k-D obeys

    W_cl'(t_r)= -sigma_j C_r N^-1/2(1+o(1)).

On small intervals |t-t_r|≤C N^-1/3, the source orbit remains at n∼N^3/2, k velocity O(N^-1/2), and the rescaled derivatives of its smooth Hamiltonian bound W_cl''=O(N^-1/2). For example q_n~w²/n, n'≤C n and k'≤Cw/n; differentiating the explicit q derivatives gives k''=O(w/n) and n''=O(n), while D' and D'' have their exact n^-4/3,n^-7/3 orders. Thus Taylor with uniform remainder gives

    N^(5/6) W_cl(t_r+u N^-1/3)→ -sigma_j C_r u

for u in fixed compact intervals, as the error scales at most N^(5/6-1/2-2/3)=N^-1/3. Combine this with the actual quantum probability concentration in part 1. For every fixed tolerance delta>0,

    Prob_Psi_N(t_r+u N^-1/3)(
         |N^(5/6) W + sigma_j C_r u| > delta) → 0,

uniformly for bounded u. Here the experiment's observable is the explicitly defined true quantum relational POVM; the classical formula only supplies the independently compared center. This proves that the exact physical state resolves recollapse clock-time shifts of the order N^-1/3. In contrast, the volume changes quadratically about a maximum and at this time scale its shift cannot in general exceed its larger position width. The holonomy combination is linearly sensitive and its momentum uncertainty is sufficiently smaller.

## 3. Detect the alternating timing difference with one actual physical state

Denote the true effective half-cycle times from the preceding alternating-times theorem: T_+ from the larger-volume, lower-density bounce (sin k=+1) to recollapse, T_- from the smaller-volume bounce. Exact asymptotic:

    T_+-T_- =
       -A N^-1/3+o(N^-1/3),
    A=D0 B(2/3,1/2)/(3√a)>0.

Start the source orbit and the exact quantum Gaussian at the larger-volume bounce. Let t_1 be the first recollapse time, t_2=t_1+2T_- the next, t_3=t_2+2T_+ the next. The common average recollapse period is T_av=T_++T_-. Consider the time predicted by an exactly equal-period description after the first recollapse,

    t_2^nom=t_1+T_av,
    t_2^nom-t_2=T_+-T_-=-A N^-1/3+o(N^-1/3).

At the actual second recollapse sigma_2=-1, hence the genuine quantum scaled readout at this nominal time concentrates at -C_r A, a strictly nonzero negative value, rather than zero. More explicitly for every delta>0,

    Prob_Psi_N(t_2^nom)(|N^(5/6)W+C_r A|>delta)→0.

The next nominal time measured from the second actual recollapse has opposite timing offset T_-−T_+=+A N^-1/3; the next recollapse slope sigma_3=+1 reverses, and the same nonzero negative limiting readout is obtained. At the true source recollapse times themselves the quantum readout instead concentrates at zero. Because both nominal times are within a fixed number of source cycles, the earlier proven exact clock-unitary propagation applies. We are not comparing separate initial packets or unrelated effective models.

This gives an actual observable-level quantum distinction of the alternating scalar-clock periods, at the first nonvanishing asymptotic scale, using a single true propagated physical band state and a bounded holonomy/volume measurement. Its resolution beats the slowly shrinking effective timing difference as omega→∞. This is separate from a claim about exact spectral level spacings or universal sharp clock times for all physical states.

The original effective proper-time ordering has the opposite sign, as previously proved, but proper time as an additional quantum clock has not been constructed here; we do not transfer this scalar-clock POVM statement to a new full quantum proper-time observable.

## Scope

All results concern the original published connection-based k=1 quantization and its one fixed physical high-frequency state family for a fixed finite number of cycles. The bounded POVM is the compression of its actual original holonomy/volume combination. No new matter, quantum extension choice, exact periodicity or observational claim is introduced. The finite Lean algebra is separate from the actual operator propagation and probability estimates.
