[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Electric–magnetic calibration of actual Gauss curvature probes

The shrinking-loop result reconstructs color curvature up to gauge by six area experiments and a positively attenuated orientation readout. In fact the same data can be recovered, **without an unknown attenuation or nonlinear moment fit**, on a single honest three-loop Gauss preparation. It needs additional *actual* flux–holonomy correlation measurements, not separately imposed color axes.

Use the critical positive metric Hall times t_(i,ε)=a_i ε⁴+o(ε⁴), at actual holonomy centers exp(ε² X_i+o(ε²)) of smooth shrinking loops sharing one vertex. X_i are the curvature two-form on the three template bivectors as before. Let v be neutral, or a fixed finite-dimensional matter evaluation vector for which the leading projected packet survives. Its limiting position-space wavefunction on the tangent connection variables is
  f(Y)= ∫_(SU2) D(h)v exp[−Σ_i |Y_i−Ad_h X_i|²/(4a_i)] dh .
Write P_i=−2i∇_(Y_i). In these units the prelimit P_i is the true source-frame electric generator 2 ε²J_(i,out); Y_i is the leading observable (2/ε²) times the imaginary quaternion vector of the genuine V_i. Only common-color invariant contractions of them are measured.

**Ward identity on the limiting *normalized* state.** For any simultaneous-color invariant polynomial q in commuting vector coordinates,
    q(Y_i+i a_i P_i) f = q(X_i) f.
Indeed Y_i+2a_i∇_(Y_i) multiplies each individual translated Gaussian in the integral by Ad_h X_i, and the operators' components commute before orbit averaging. Polynomial invariance makes the result independent of h, including in the presence of surviving matter. This is the *linear tangent* implementation of the standard coherent annihilation idea; an unbounded raw holomorphic Wilson coordinate is not a bounded physical multiplier on the original graph.

For quadratic and oriented cubic invariants, the real Hermitian parts give particularly simple actual observables:
  ⟨Y_i·Y_j⟩−a_i a_j ⟨P_i·P_j⟩ = X_i·X_j,
  ⟨det(Y₁,Y₂,Y₃)
     −a₁a₂ det(P₁,P₂,Y₃)
     −a₁a₃ det(P₁,Y₂,P₃)
     −a₂a₃ det(Y₁,P₂,P₃)⟩ = det(X₁,X₂,X₃).
The i=j special case retains the canonical single-loop zero-point contribution in both terms and cancels it. In the cubic all three operators act on different loop factors, so there is no hidden ordering prescription. These self-adjoint contractions can be measured in separate repeats of the same state; they are not asserted to be simultaneously diagonalizable. For off-diagonal colors P_i·P_j is the genuine vertex pair grasp, recoverable from the squared total pair grasp and individual Casimirs, not a product of gauge-noninvariant measurements. The cubic mixed terms are the genuinely contracted two electric insertions and a holonomy on the remaining loop. A single simple geometric disk that isolates each arbitrary pair in a bigger bouquet is **not** assumed.

In particular, with q=(real quaternion scalar/vector convention),
    V_i=(c_i,v_i),    Tr V_i Tr V_j−2Tr(V_iV_j)=4 v_i·v_j.
Thus the entirely real-graph measurable formula is
  lim_{ε↓0} { ε^(−4) ⟨Tr V_i Tr V_j−2 Tr(V_iV_j)⟩
        −4a_i a_j ε⁴ ⟨J_(i,out)·J_(j,out)⟩ } = X_i·X_j .
For i=j replace the first numerator by 8(1−⟨Tr V_i/2⟩) if desired: the difference is O(ε⁸) before division. The second term is then precisely the actual private transverse area square. On one circle the separate analytic means in the critical limit are a+|X|²/(1−exp[−|X|²/(2a)]) and a+|X|²/(exp[|X|²/(2a)]−1), with common central limit 3a. Their difference is *exactly* |X|² at any finite signal/width ratio. The cubic combination similarly retains the full sign and magnitude rather than the raw ordered Wilson's residual 1/4-to-1 attenuation. The Gram and oriented triple now come from the same Gauss projection.

Direct check before any frame averaging: for a pair of centers p_i=R X_i, q_i=S X_i let M_i=(p_i+q_i)/2, D_i=(p_i−q_i)/2. Relative frame overlap contributes a common Gaussian factor. The position dot contributes M_i·M_j+3a_i δ_ij and the electric dot contributes −D_i·D_j/(a_i a_j)+3δ_ij/a_i. After the subtraction their sum is (p_i·p_j+q_i·q_j)/2, the genuine input invariant. In the degree-three case the odd cross terms cancel between the two orientations p=M+D and q=M−D. These pairwise identities explain why nontrivial matter weights or coherent inner products over frames do not introduce an extra factor.

For lifting the identities to actual finite-graph measurements, rescale the ordinary compact heat kernels and their left/right derivatives in exponential coordinates about the identity. The leading derivative of source-frame translation is −i ε^(−2)∂_Y; multiplication by the quaternion imag part is ε²Y/2+O(ε⁶|Y|³). The compact parametrix with a fixed finite number of derivatives gives convergence of the rescaled packet, up to the indicated derivatives, in polynomially weighted L² on bounded charts with Gaussian tails; outside an identity neighborhood all contributions are exponentially small. Equivalently for the one-loop calibration both limits follow directly from its exact character basis and its projected magnetic position Gaussian. The critical result is about expectations and repeatable graph experiments. It is not a claim that the AL vacuum admits a pointwise curvature operator, nor that unrelated loop/flux readouts on arbitrary states obey these equalities.

**Receipt.** Stock LQG.Kinematics.ALHallElectricMagneticCalibration, SHA-256 6a2f3b0c118b7fcee610bf940824148153752c9e9e1ffad23e22b27442003a94, checks the exact genuine quaternion trace Gram, magnetic/electric frame-pair polarization, all terms in the handed cubic, and equal-edge contact cancellation. Weighted heat-kernel/derivative convergence and finite-graph interpretation remain the written analysis. See also [Hall](https://doi.org/10.1006/jfan.1994.1064), [Bahr–Thiemann](https://arxiv.org/abs/0709.4636).

