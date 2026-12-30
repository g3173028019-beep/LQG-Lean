[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Two-sided, finite-channel threshold rigging for all clock-local sources

Fix the original regular full-line self-adjoint realization A_U. The ordinary scalar normalization of the full signed spectral measure is not known in general. There is nevertheless a **two-sided positive, data-calibrated** zero-threshold construction, using only the actual spectral projection Π_r=1_[−r,r](A_U) and finite-dimensional Gram matrices on any finite list of target volume channels. It includes *all* compact-scalar-clock original sources in its natural dense domain. This is a matrix-calibrated rigging, not a claim that the uncalibrated (2r)⁻¹Π_r has an ordinary nonzero limit.

## Signed-window Gram is invertible at every tested finite rank

Take a bounded preparation L:K→H_J on any bounded nonempty scalar window J normalized by b(0;Lξ)=ξ, where b is the actual original zero-current mismatch. Fix a finite-dimensional Z⊂K; its vectors need not be finitely supported in volume. Put X=Π_r L|_Z and G_Z=X*X. The [signed upper](lqc-two-sided-threshold-and-fractional-rigging.md) and [positive-side lower](lqc-actual-positive-band-density-and-threshold.md) give, for all sufficiently small r,

    c_Z r^{3/4}∥x∥ ≤ ∥X x∥ ≤ C_J r^{1/4}∥x∥     (x∈Z).

For the lower estimate, J(E) tends uniformly to I and the bounded injective volume-weight map D⁻¹ᐟ²U*D⁻¹ᐟ² has a strictly positive minimum norm on the finite-dimensional unit sphere of Z. The actual density bound can be integrated over (0,r) *inside* the signed projector; no negative-side spectral-type assumption is made. Thus G_Z is invertible, ∥X^†∥≤C_Z r⁻³ᐟ⁴ where X^†=G_Z⁻¹X*, and XG_Z⁻¹ᐟ² is an exact isometric preparation of the finite channel space in the true signed band.

For two legitimate clocks/preparations L_a,L_b normalized to the same zero mismatch, the [analytic band formula](lqc-entire-band-one-clock-anchor.md) and its signed upper bound show ∥Π_r(L_a−L_b)|_Z∥=O_Z(r⁵ᐟ⁴): the constant Taylor coefficient cancels, leaving one power of r beyond the raw r¹ᐟ⁴ norm. Consequently even the actual normalized isometries corresponding to the two windows differ by O_Z(√r) in the global auxiliary Hilbert norm. For detail, let X=U H, Y=V K be their rectangular polars with H,K≥sI on Z and ∥X−Y∥≤δ. With S=U*V,

    H(I−S)+(I−S)K=U*(X−Y)−(X−Y)*V.

The exponential integral for this Sylvester equation bounds ∥I−S∥≤δ/s, and ∥(I−UU*)V∥≤δ/s follows by multiplying Y−X by K⁻¹. Thus ∥U−V∥≤2δ/s, which yields the asserted power. Finite-rank calibration remains necessary here; no everywhere-bounded inverse of the infinite-channel Gram is used. The normalized states obey ∥A_U Ux∥≤r∥x∥. They are physical-value approximants, not normalizable zero eigenstates.

## A natural algebraic quotient and actual measured coordinates

Let D=Ran A_U + L K in the original auxiliary Hilbert space. This sum is algebraically direct by the [same-source criterion](lqc-whole-compact-source-spectral-matching.md): Lx lies in Ran A_U precisely when x=0. If L changes to another normalized finite-window preparation then (L_a−L_b)x has zero mismatch and lies in Ran A_U, so the domain and its coordinate map do **not** change. Every F supported after a finite clock (in particular all compact-clock sources, arbitrary volume support) belongs to D, with

    F=A_U v+L x,      x=b(0;F),     v=R_ret(F−L x).

This uses the strict retarded maximal solution and the true domain-matching criterion. More generally D is dense because Ran A_U is dense in the absence of a zero atom. The map η(F)=x has kernel Ran A_U, is onto K, and sends exp(isA_U)F to the same x since (exp(isA_U)−I)/A_U is bounded by |s|. On its smooth restriction D∩⋂ Dom A_U^k the constraint also annihilates the quotient; that restriction is still dense and onto since energy-cutting Lx with a compact spectral cutoff equal to one near zero changes it only by a range vector. This equivalence to the quotient by the self-adjoint range uses past uniqueness and the actual reflection law, not just an abstract choice of a dense test space.

The quotient coordinates have a physical two-sided extraction. For any finite test family choose Z containing all its desired x coordinates. From genuine signed spectra form

    x_r(F)=G_Z⁻¹ (L|_Z)* Π_r F = X^†Π_r F.

If F=A_U v+Lx with x∈Z, then x_r(F)−x=X^† A_U Π_r v, whose norm is at most C_Z r¹ᐟ⁴∥v∥. For original compact-clock F this improves to O_F,Z(r¹ᐟ²) by the vanishing first mismatch order of F−Lx and its O(r⁵ᐟ⁴) projected norm. Therefore

    lim_{r↓0} <x_r(F),x_r(G)>_Z = <η(F),η(G)>_K.

Both signs of the true physical-value band enter **at every r**. This is a positive finite-resolution Gram measurement, not a signed subtraction or an invented model cutoff. The answer is consistent for every finite Z containing the coordinates tested, every normalized finite anchor, and every extension implementing the same strict U on these causal preparations. The number-space K norm is explicitly the chosen channel calibration. Compatible limits over all finite tested families produce exactly K as the completion. No uniform estimate in the tested dimension, no interchange with an infinite matrix inverse, and no fixed-Z reconstruction of arbitrary unknown coordinates outside Z are asserted. If the target labels are not controlled in advance, adjoining further independent probes is an additional measurement task.

The form differs conceptually from a *scalar-normalized* ordinary dense-test group average. Here the measured Π_r Gram is divided out channel by channel; it answers the relational question calibrated with the same finite reference states. The raw two-sided density and any extra structure fixing its normalization still require the anchor measure at zero. This construction and the earlier [one-sided ordinary group average](lqc-zero-rigging-clock-anchor-independence.md) thus close different parts of the physical threshold problem.

Lean 4.37.1 `LQCExponentialSignedCalibrationRigging.lean` verifies uniqueness of the range-plus-preparation coordinates, finite Gram inversion, exact residual amplification powers and the rectangular polar numerator. Full operator estimates, positive measured inverses and compatibility of the physical quotient are analytic.
