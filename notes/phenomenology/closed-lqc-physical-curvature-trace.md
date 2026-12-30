[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original closed LQC: exact physical spectral-ensemble log-volume distribution and curvature moment

CP13 continuation of `closed-lqc-physical-weyl.md`, original APSV operator arXiv:gr-qc/0612104v2 Eq. (2.31). No new quantization. This advances from actual physical frequency counts to the genuine weighted physical volume observable at a reference scalar time, without claiming individual eigenfunctions are semiclassical. Companion Lean is finite variational and algebraic arithmetic; the trace limits are analytic.

Notation from the previous packet: H=√Theta is the actual positive-frequency scalar-clock generator, U=Theta−Theta_0 is its original diagonal positive spatial-curvature correction; U(v)=c |v|^{4/3}+O(|v|^{2/3}), c=pi G ell0² gamma²/(3 K^{4/3})>0. After exact B-density conjugation, each independent tail has unweighted coefficients a_n~a n², W_n~b n^{4/3}, v~4n, a=12 pi G, b=4^{4/3}c. Let s=1 for exceptional orientation-symmetric sector and s=2 for a generic one. The frequency count is

    N(omega)=s alpha omega [log(omega/beta)-1]+o(omega),
    alpha=1/(2 pi√a), beta=b^{3/2}/(128a).

Here P_omega=1_{[0,omega]}(H) is an actual finite-rank physical spectral projection. The trace is in the positive-frequency physical Hilbert space at reference clock time, with the original B(v) weight, equivalent under the exact unitary conjugation to ordinary ell² trace. Since P_omega commutes with H, all expectation values below for a relational observable U(phi)=exp(-iH phi)U exp(iH phi) or |v|(phi) are unchanged under arbitrary finite scalar-time shift in this specific ensemble.

## 1. Exact physical microcanonical log-volume distribution

For a threshold exponent 1<r<3/2, define the actual multiplication projection Q_{omega,r}=1_{|v|≤omega^r} (rescale omega by fixed reference units if desired). The claim is

    Tr(P_omega Q_{omega,r}) / N(omega) → 2(r-1).

Thus the spectral-ensemble random variable log|v|/log omega converges in distribution to the uniform measure on [1,3/2]. The actual ensemble includes both possible orientation halves; no classical ensemble replacement is used. This result can be proved by a convex finite-rank trace variational argument, rather than falsely interpreting the counting phase space as pointwise eigenfunction probabilities.

Introduce the mathematical probe Theta_{omega,t}=Theta + t omega² Q_{omega,r}, with |t|<1/2; the physical target is t=0. Let

    F_omega(t)=Tr(omega²-Theta_{omega,t})_+.

The trace is finite because the perturbed operator is bounded below and confining. The general variational expression is the supremum of Tr Gamma(omega²-Theta_{omega,t}) over finite-rank positive contractions Gamma, range in the form domain. It follows by the spectral theorem; choosing Gamma=P_omega at t=0 shows that -omega² Tr(P_omega Q_{omega,r}) is a subgradient of the convex function F_omega. This remains true even when omega is exactly an eigenfrequency (the threshold term contributes zero before perturbation). No passage through derivatives of individual eigenvalues is necessary.

Use the exact same rank-one block cuts as in the previous Weyl proof, cutting additionally at |v|=omega^r. Each cut's eigenvalue counting rank error is at most one; integrating the counting difference from the common lower bound -|t|omega² to omega² gives Riesz trace error O(omega²) per interface. There are O(log³ omega) interfaces, hence o(omega³ log omega). Low sites n≤sqrt(omega) contribute at most O(omega^{5/2}); high sites n>C omega^{3/2} have no count and no contribution, since r<3/2 and W_n>omega². On constant-coefficient Neumann blocks use the exact cosine spectrum. Each block sum is within O(omega²) of its phase integral by monotonicity in theta. The bounds on a_n,W_n and block coefficients are as in the Weyl packet; their relative discrepancies are O(log^-2 omega), hence negligible at the leading omega³ log omega scale.

At n in the logarithmic bulk, between omega^{1+delta} and omega^{3/2-delta}, for fixed 0<delta<min(r-1,3/2-r), W_n/omega²=o(1) and the allowed theta tends uniformly to zero. Thus its local Riesz phase integral in the probe region is, uniformly on this bulk,

    (1/pi) ∫_0^pi [omega² (1-t)−4 a n² sin²(theta/2)−W_n]_+ dtheta
       =(1+o(1)) (2/(3 pi√a)) omega³ (1-t)^{3/2}/n.

Outside the probe region the same formula has t=0. This is obtained by the substitution theta=omega z/(√a n) and the exact integral ∫_0^{√(1-t)}(1-t-z²)dz=(2/3)(1-t)^{3/2}. The transition region n≤C omega contributes O(omega³), because each site contributes at most C omega². The omitted strips of logarithmic width delta log omega contribute at most C delta omega³ log omega: for n≥C omega their phase length is ≤C omega/n and their phase value ≤C omega². This estimate includes the upper curvature turning zone and is uniform for fixed small t. Let omega→∞ then delta→0. On each tail:

    F_omega(t)/(omega³ log omega)
       → (2/(3 pi√a))[(r-1)(1-t)^{3/2}+(3/2-r)].

The fixed factor 4 between v and n shifts its logarithmic boundary by only O(1), harmless in the leading formula. Sum s identical tails up to the negligible finite joins. The limit is differentiable at t=0. Bracket every normalized subgradient by its left/right secants at fixed t=±h, pass omega→∞ and then h→0. Therefore

    Tr(P_omega Q_{omega,r})/(omega log omega)
       → s(r-1)/(pi√a).

Divide by N(omega)/(omega log omega)→s/(2pi√a) to obtain the claim. Monotonicity gives limiting cumulative probability 0 for r≤1 and 1 for r≥3/2; this also controls finite small v=0 exceptions. Exact equality of the distribution under reference clock shift follows from the trace relation above. The same limit holds in a fixed-ratio high-frequency band [d omega,omega], 0<d<1, by subtracting the two counts and two local trace asymptotics; the logarithm of d shifts the threshold exponent only o(1) and monotonic comparison handles this shift. Thus this is not dominated by the low-frequency levels included in P_omega.

## 2. A second-order exact physical curvature trace, stronger than the log-volume limit

Use now a different variational probe Theta_t=Theta_0+(1+t) U, with fixed |t|<1/2. This is only a source term for a trace derivative, and at t=0 it is exactly the original published operator. The form domains agree for this positive perturbation. The original Weyl proof is unchanged for t in a fixed compact neighborhood of zero: a is unchanged and b→b(1+t), hence beta_t=beta(1+t)^{3/2}. The exact physical count for its positive square root is

    N_t(z)=s alpha z [log(z/beta_t)-1]+o(z).

This formula holds separately at each fixed t and uniformly in compact t intervals by the same coefficient bracketing, though uniformity is not even needed for the one-sided convex argument. The variational Riesz mean is now

    G_omega(t)=Tr(omega²-Theta_t)_+
       =2 ∫_0^omega z N_t(z) dz
       =(2 s alpha/3) omega³ [log(omega/beta_t)-4/3]+o(omega³).

The formula uses positivity of Theta_t; the o(z) error integrates to o(omega³) using its definition and a bounded low-frequency integral. In particular

    [G_omega(t)-G_omega(0)]/omega³ → -s alpha log(1+t).

The variational subgradient at zero is -Tr(P_omega U), again from the exact physical projection and not an assumed derivative of frequency gaps. Bracket it by one-sided secants (finite as U form-bounded by Theta), pass first omega→∞ for fixed h and then h→0. Obtain the sharp actual trace identity

    Tr(P_omega U) = s alpha omega³ + o(omega³).

This trace is independent of fiducial lattice offset within the specified multiplicity, and U is the genuine original curvature term, not an arbitrary volume power substituted into a kinematical constraint.

Since U(v)=c |v|^{4/3}+O(|v|^{2/3}+1), and U≥(c/2)|v|^{4/3}−C globally, it first follows that Tr(P_omega |v|^{4/3})=O(omega³). Cauchy–Schwarz on the positive trace measure gives

    Tr(P_omega |v|^{2/3})
      ≤ sqrt[N(omega) Tr(P_omega |v|^{4/3})]
      =O(omega² sqrt(log omega)) = o(omega³).

Subtract the exact lower-order error in U. Thus

    Tr(P_omega |v|^{4/3}) ~ (s alpha/c) omega³,
    Tr(P_omega |v|^{4/3})/N(omega) ~ omega²/[c log(omega/beta)].

The actual volume operator is V=L |v| with L=(8 pi gamma/6)^{3/2} ell_Pl³/K from Eq. (2.20); its 4/3 moment is obtained by multiplying by L^{4/3}. The logarithmic volume distribution from part 1 is fully consistent with this large-volume dominated moment: the upper scale v~omega^{3/2} occupies only a logarithmically small probability but controls the curvature trace. For a high-frequency relative band, subtract the sharp omega³ numerators and omega log omega denominators; this gives the same inverse-log suppression with factor (1-d³)/(1-d) in the mean powered volume.

Finally the actual physical squared-frequency trace is

    Tr(P_omega Theta)=omega² N(omega)-G_omega(0)
       =s alpha omega³[(1/3)log(omega/beta)-1/9]+o(omega³).

Hence the fraction of spectral-ensemble constraint energy carried by the closed-universe positive curvature term is

    Tr(P_omega U)/Tr(P_omega Theta) ~ 3/log(omega/beta).

This is a concrete dynamical spectral invariant of the original scalar-clock theory. It is not a claim that curvature is negligible at an individual recollapse or that individual states have a uniform clock-volume distribution. The rare upper-volume region is specifically responsible for that trace's finite coefficient.

## Status

The actual physical ensemble is defined by trace of the finite-rank positive-frequency projector. The variance-like intuition from phase-space measures is made rigorous by the convex perturbation insertion and exact uniform block comparison. Neither derivative acts on an assumed lattice dispersion formula for individual eigenfunctions. No claim of full interacting LQC, off-diagonal dynamics of one eigenstate, or sharp per-eigenvalue volume law. Finite Lean certificate covers only the stated algebra/ordered comparisons.
