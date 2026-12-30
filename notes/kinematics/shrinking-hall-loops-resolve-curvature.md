[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Curvature resolution from shrinking physical area and Wilson probes

**Question and setting.** Put an ordinary smooth SU(2) connection A on an analytic 3-space with smooth positive external q for the length electric operator. At p choose an oriented embedded analytic template circle bounding a small regular disk and rescale its chart size by ε. Denote its true q-length by ℓ_ε=Lε+O(ε²), L>0. In a fixed gauge frame at p,
  Hol_A(C_ε)=exp[ε² X+O(ε³)],
where X is the template’s oriented tangent-plane area times the corresponding component of the actual curvature F_A(p). This is the first nonzero small-loop expansion, e.g. in radial gauge; no flatness or commutation of different components is assumed. Work with a true **finite-graph AL Hall coherent state centered at these holonomies**, with parameter s_ε times the length Casimir. It has zero prescribed classical electric field (real center). A loop here is smooth at its basepoint, so an extra fixed analytic-germ coefficient would not affect its one-loop trace sector; the three-loop calculation below specifically uses metric heat only.

## Local electric area has a curvature/width threshold

The Casimir-normalized eigenangle is θ_ε=(|X|/2)ε²+O(ε³), whereas the single-loop Hall time is t_ε=s_εℓ_ε. Assume t_ε→0. For the actual private-disk area J²=(A_disk/A_*)² in that loop packet, what matters is θ_ε/√t_ε, not the coordinate length alone.

- s_ε≫ε³: 4t_ε J² ⇒ χ²₃. Smooth nonzero curvature is not resolved by this normalized area law.
- s_ε ~ λ ε³, 0<λ<∞: τ=|X|/(2√(λ L)). The density of √(4t_ε J²) at y≥0 is proportional to exp(−y²/2) sin²(τy), with normalized Maxwell limit at τ=0. Its second moment, *the measured area square*, is
    M(τ)=lim 4t_ε⟨J²⟩=1+4τ²/[exp(2τ²)−1].
  It is strictly decreasing from 3 to 1, so an actual conjugate electric-area fluctuation determines the magnitude of a magnetic curvature component, including its vanishing. The strict derivative follows from exp(−x)>1−x at x>0.
- s_ε≪ε³ and X≠0: the same normalized area-square law instead tends to χ²₁. For this simultaneous regime use sin²(nθ)=[1−cos(2nθ)]/2 in the exact Haar character probabilities. Summation by parts bounds the oscillatory part of the scaled Gaussian Riemann sum by O(√t_ε/|sinθ_ε|)→0. At X=0 there is no universal resolved formula in this regime without knowing the next curvature jet.

This is not a curvature operator acting on the AL vacuum. The width of the *prepared graph state* is varied, not the background relation F=dA+A∧A. Working in six calibrated plane directions, each in its own one-loop packet, gives |B(n)| for B(n) the contraction of the curvature two-form with the oriented plane. Polarizing in three coordinate bivectors and their pair sums gives the entire color Gram matrix of the three magnetic vectors. It does **not** distinguish the remaining handedness at full rank. In fact all electric quadratic-form laws in the neutral central √s packet are unchanged by sending *every* X_i to −X_i, since its residual-orbit Fourier amplitude is then complex conjugated.

## A genuine bounded Wilson word resolves what the area fluctuations cannot

Mark three small smooth circles with only the common vertex, whose tangent oriented disk areas form a basis of coordinate bivectors. Such embedded loops with no further mutual crossings can be chosen in three independent planes by generic placements of their centers relative to the common point. Use a single Gauss projection at that vertex, *not* three independent color axes. Write a_i=λ L_i>0 at the same critical s_ε ~ λε³, and take T_a=−iσ_a/2 so unit quaternion product has the positive three-dimensional cross term. Let V_i denote the actually measured loop holonomy. In local coordinates V_i=exp(ε² Y_i), the normalized state, up to constants, tends to the true position-space packet
  f_X(Y)=∫_(SO3) exp[−Σ_i |Y_i−R X_i|²/(4a_i)] dR.
This follows directly by rescaling the finite product compact heat kernels with their true shared Gauss average. The Haar volume rescales to Euclidean volume. Exponential off-diagonal bounds before rescaling imply Gaussian domination outside a fixed multiple of the width and bounded moments of all orders for the limiting polynomial observables. These are expectation-level/comparable-measurement limits, not a statement that nearby edges of an AL sample define a smooth field.

Use the true complex-independent physical observable
  O_ε=−2 ε^(−6)[Tr(V₁V₂V₃)−Tr(V₁V₃V₂)] .
For each ε this is a scalar multiple of two bounded genuine Wilson traces. The unscaled difference is −4 times the determinant of the imaginary quaternion components, so O_ε tends in these coordinates to det(Y₁,Y₂,Y₃). When |f_X|² is expanded, conditional on two group frames R,S the three Y_i are independent Gaussians with means (R+S)X_i/2. Their oriented-volume expectation is exactly the determinant of those three means by multilinearity. For the relative SO(3) rotation Q=R⁻¹ S of angle φ,
  det[(I+Q)/2]=cos²(φ/2).
It follows that
  lim ⟨O_ε⟩ = det(X₁,X₂,X₃) · A(X),
  A(X)= [∫ cos²(φ/2) exp(−Σ_i |X_i−QX_i|²/(8a_i)) dQ] /
        [∫ exp(−Σ_i |X_i−QX_i|²/(8a_i)) dQ] .
This is not a guessed product of separate Wilson means. The exact conditional sign is never negative, and in fact 1/4≤A(X)<1 for all finite inputs. To see the lower bound, under Haar SO(3) the rotation axis and rotation angle are independent, with E cos²(φ/2)=1/4 (lift to Haar unit quaternions). At a fixed axis n the reweighting is exp[−sin²(φ/2) Σ_i |n×X_i|²/(2a_i)], a nondecreasing function of cos²(φ/2). Their covariance is nonnegative; integrate over axes. The inequality is strict on the left if any X_i≠0. In particular the *sign* of the third-order local non-Abelian curvature orientation survives finite critical heat without any inversion of A(X). Together with the six Gram readings it recovers the three-dimensional SU(2) magnetic curvature at p up to one actual color rotation; at deficient rank the Gram already suffices. This concerns the curvature of the chosen connection, not all spacetime curvature when A is an Ashtekar–Barbero connection.

No single tiny puncture has a noiseless output. One can use separate repeated preparations; alternatively realize the one-loop components disjointly and place an additional three-loop bouquet in an arbitrarily nearby chart location with its own Gauss group. Smoothness makes the recovered limiting curvature the same. For statistical interpretation, at dyadic ε enough disjoint copies fit in a neighborhood of diameter √ε→0 to average, say, k² measurements on the kth scale. Their scaled area and scaled oriented-Wilson variances are uniformly bounded in this critical regime, so Chebyshev followed by Borel–Cantelli yields almost-sure convergence on a common product experiment. This does not produce a single normal coherent vector for **all** refinements.

**Evidence.** Native ALHallShrinkingCurvatureOrientation, SHA-256 51adc424ebeca3ade3e77bd6fa0d573a5714199781bae8abefa7c64703d3aad4, kernel checks the actual quaternion relative-frame midpoint, oriented determinant, full ordered physical Wilson difference, its scaling and the covariance sign. Prior charged/real circle leaves supply the actual spin basis. The strong-limit/heat/continuum arguments are given analytically, not misreported as a formal reconstruction of GR. Primary finite-graph coherent-state background: [ALMMT](https://arxiv.org/abs/gr-qc/9412014), [Bahr–Thiemann](https://arxiv.org/abs/0709.4636).

