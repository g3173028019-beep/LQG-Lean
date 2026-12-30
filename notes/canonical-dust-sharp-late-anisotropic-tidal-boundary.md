[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A sharp 2/5 logarithmic tidal boundary for BOTH genuine full HLL clocks, with sign reversal while the physical cells still go to zero

The positive Gaussian growing-time theorem did not identify the scale at which a small cosmological tidal signal can fail. A genuinely anisotropic, exactly invariant full-graph experiment now resolves it. Both clocks follow the same real strictly positive dust orbit. The continuum directional shape is correctly recovered over a much wider range, yet on the critical late slice the density-normalized physical tide is −1769/135 instead of +1. This is far BEFORE the known positive-Λ large-plaquette turn: every physical cell has shrunk to zero, even in absolute units. It is a nonuniform measurement of a decaying tide, not a sign reversal of an O(1) de Sitter curvature or a repudiation of fixed-time continuum consistency.

**Explicit physical spacetime and undistorted clock.** Units hΛ=√(Λ/3)=1, so Λ=3; compact unit material T³, initially a_i(0)=1 and directional expansion (2,1,1). With g=8πG the initial dust satisfies gρ=2, normal current exactly zero. The expanding Bianchi I Einstein–dust solution is
  a₂=a₃=e^t,    a₁=(4e^t−e^(−2t))/3,    V=a₁ a₂ a₃=(4e^(3t)−1)/3.
The conserved directional shears c=(2/3,−1/3,−1/3), H_i=V̇/(3V)+c_i/V, give the ADM scalar constraint and gρ=2/V; e.g. V̇=3V+1. The compact-torus final ruler ratio is a₁/a₂→4/3. The actual proper normal tides are R_nini=−ä_i/a_i, so V(R_n1n1−R_n2n2)=1 and V(H₁−H₂)=1 at every t. Thus the small tide has a precise matter-relative interpretation, not a subtraction of numerical near-equalities made without a continuum signal.

Use a cubic comoving mesh μ=1/n. The original Gauss data have homogeneous axis-aligned link angles θ_i and face fluxes p_i=ℓ_jℓ_k, ℓ_i=μ a_i. Independent translations and simultaneous proper half-turns force all classical vector constraints to vanish identically, at every site throughout the flow. On this fixed set Gauss is exact and each site has the same positive conserved energy. Brown and Gaussian classical positive Hamiltonian vector fields coincide there; one does not replace the quantum Hamiltonian by a minisuperspace operator. Start with ℓ_i=μ and θ_i=β ℓ_i (2,1,1)_i. The conserved per-cell e is strictly positive for small μ, e/μ³→2/3, and regular volumes remain positive. Actual full graph propagation is used before reading directional areas. Symmetry reduction here is an exact property of full classical trajectories, not a truncation of graph fluctuations.

**Exact shear transport with the complete Lorentz term.** Write b=β², u_i=θ_i/(βℓ_i), x_i=log ℓ_i, v=∏ℓ_i. The true homogeneous diagonal HLL proper-time normalization is e=vF/3, with
  F=Σ_(i<j) [sin θ_i/(βℓ_i)] [sin θ_j/(βℓ_j)]
        [(1+b)(cos θ_j+cos θ_k)(cos θ_i+cos θ_k)/4−b]−Λ ,
where k is the remaining direction. This is the original [HLL](https://arxiv.org/html/2005.00883v3#S2.SS2) signed scalar restricted AFTER the clover and global Euclidean/volume brackets; its diagonal derivation and normalization were checked in canonical-dust-true-lorentzian-triaxial-area-exchange.md. The exact canonical equations are ṗ_i=3β∂_θ_i e, θ̇_i=−3β∂_p_i e. With H_i=ẋ_i and Θ=ΣH_i=ΣF_ui/2 they imply
  H_i=Θ−F_ui,       (u_i−u_j)dot+Θ(u_i−u_j)=F_xi−F_xj
(the x derivatives hold all u fixed). Indeed ∂_(log p_i)x_j=1/2−δ_ij, giving u̇_i=−(F+ΣF_x−Σu_jF_uj)/2+F_xi−u_iΘ. The right side is the precise regulator source that spoils conserved continuum shear; guessing a modified Friedmann equation for each axis would not give it.

For bounded u, d=max ℓ_i small, put A=(5+3b)/12, D=(1+b)/2. The explicit analytic expansion and all derivatives needed below are
  F=Σ u_i u_j−Λ
    −b Σ_(i<j) u_i u_j [A(ℓ_i²u_i²+ℓ_j²u_j²)+Dℓ_k²u_k²]+O(d⁴).
Both cosine insertions matter. As the late solution nears u_i=1,
  F_x1−F_x2=−2b(2A+D)(ℓ₁²−ℓ₂²)+o(d²),
  H₁−H₂=(u₁−u₂)+b(5A+D)(ℓ₁²−ℓ₂²)+o(d²).

**The expansion controls the joint late-time limit, not just a derivative at fixed time.** Take t→∞, μe^t→0. On any fixed [0,t₀] the finite-dimensional analytic ODE converges to the stated continuum solution. Choose t₀ large, so u_i are near 1 and differences small. On the expanding branch e=vF/3 gives, with ū the mean u_i,
  3 ū²=Λ+3e/v+Σ(u_i−ū)²/2+O(d²).
As long as d is small and the u's stay near 1, Θ and every H_i are positive and bounded away from zero. The exact inhomogeneous first-order shear equation bounds the traceless u by the exponentially decaying initial shear plus O(d(t)²), by integrating its source O(d²). Also e/v decays from t₀. Thus H_i−1 is bounded by these decaying quantities plus O(d²). Integration up to t costs at most a constant times their small values at t₀ plus O(d(t)²): while the bootstrap holds each ℓ_i grows at a uniformly positive rate, so ∫d²≤C d(t)². Consequently ℓ_i(t)≤Cμ e^t; one cannot exit the small-d or velocity bounds on any prescribed interval with μe^t→0. Taking t₀ large after ordinary fixed-time convergence proves the actual simultaneous limits
  ℓ_i/(μe^t)→(4/3,1,1)_i,    V_μ/e^(3t)→4/3,    H_i,u_i→1,
where V_μ=v/μ³ is the physical volume of the unit torus. This proves fixed nonzero anisotropy persists in the correctly measured final shape. No high-frequency stability for arbitrary nearby nonsymmetric graphs is claimed.

For the sharper tidal reading set ΔL=ℓ₁²−ℓ₂². Multiply the exact u-difference equation by V_μ; its initial constant is exactly 1. On the late tail V_μΔL is asymptotic to (28/27) μ² e^(5t), and its logarithmic derivative tends to 5. Any contribution from early bounded times to the integral of V_μ F_x-difference is O_t₀(μ²), negligible relative to that endpoint even on sequences where V_μΔL→0. The o(d²) integrand is controlled by the same exponentially endpoint-dominated estimate. Hence
  u₁−u₂=1/V_μ−[2b(2A+D)/5]ΔL+o(d²),
  H₁−H₂=1/V_μ+K ΔL+o(d²),           K=b(41+27b)/20.
To obtain the tide do NOT differentiate an unbounded-time little-o: use the exact transport equation for the first term and the analytic kinematic formula for H₁−H₂. The latter's leading correction differentiates to 2b(5A+D)ΔL+o(d²), since H_i→1, u̇_i→0 by the exact equations and the differentiated O(d⁴) term remains O(d⁴). It follows that
  (R_n1n1−R_n2n2)_μ = H₃/V_μ−4K ΔL+o(d²),
where the LHS denotes the physical directional proper-acceleration meter, −(Ḣ₁−Ḣ₂)−(H₁+H₂)(H₁−H₂). One need not postulate a spacetime metric at individual graph vertices; it is the measured acceleration of its homogeneous orthogonal torus rulers.

**Sharp exponent and concrete flip.** For t=c log(1/μ)+s with s fixed:
* 0<c<2/5: V_μ times the measured velocity difference and the tide difference both tend to the Einstein value +1.
* c=2/5: their respective limits are 1+(28/27)K exp(5s) and 1−(112/27)K exp(5s). In particular for β=1,s=0 the first is 611/135 and the second is −1769/135.
* 2/5<c<1: the normalized tide goes to negative infinity while the absolute curvature correction still goes to zero; the directional shape tends to 4/3 throughout. Do not extrapolate this expansion past the small-proper-cell condition at c=1.

The critical proper widths are O(μ^(3/5)), so this error is not due to the individual graph cells reaching the de Sitter radius. The absolute discrepancy is small, but the true dust/shear signal is decaying still faster. In physical units the critical time coefficient is 2/(5hΛ) for this uniformly rescaled example. Along the continuum orbit gρ=2/V; the actual graph conserved energy carries the same initially normalized constant asymptotically, so expressing the benchmark as a dust-relative tidal reading gives the same sign.

**Original quantum experiment and checks.** Compute each material ruler as the total true volume divided by the transverse torus face area from the original Casimirs; all geometry caps can be chosen equal to these smooth positive values on the finite orbit. For each μ evolve a genuine Gauss packet from the initial data by either full quantum Hamiltonian. Spatial symmetry here protects the classical center only. Read the rulers at three nearby proper times using independently prepared copies; at fixed μ take h→0 before the time-difference spacing→0, or choose both resolutions small enough along the specified μ sequence. Measurements do not require a new late-time preparation of the continuum metric. There is no fixed-ħ uniform Ehrenfest claim. The short independent replay differentiates the exact cosine/sine Hamiltonian, not its series, and at μ=10⁻³,10⁻⁴,10⁻⁵ obtains V_μ(H₁−H₂)=4.52108464, 4.52562066, 4.52590670 against 611/135. The Lean leaf verifies the exact expansion coefficient, radius asymmetry and two critical rational limits. Long-time ODE control and quantum transfer are analytical.
