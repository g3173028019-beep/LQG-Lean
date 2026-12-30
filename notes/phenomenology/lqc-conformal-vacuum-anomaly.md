[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Zero particle creation does not give zero vacuum source on the actual kinetic LQC bounce: exact conformal anomaly averaged null response and renormalization-independent lower bound

Consider the genuine spatially flat standard LQC effective massless-scalar bounce used in the earlier actual tensor and null convergence analyses:
    a(t)=a_B(1+x²)^(1/6), x=t/t_B,
    t_B=(24πGρ_c)^(-1/2), ρ_φ=ρ_c/(1+x²).
We now couple ordinary free real massless conformally coupled spectator fields to this actual metric, in the conformal (Minkowski pullback) vacuum on spatial ℝ³. This is a fixed-background QFT calculation, not a microscopic LQG quantization of the spectator or an assumed semiclassical LQC backreaction equation. It quantifies a genuine source term missing from a particle-number-only criterion. The effective background equations determine the metric here; no ordinary Einstein dynamical equation for that metric is used. The quantum trace anomaly in the standard Lorentz signature −+++ is fixed by the usual conserved Hadamard renormalization, e.g. Meda–Pinamonti–Siemssen [arXiv:2007.14665, Eq.17 and the subsequent coefficient v₁](https://arxiv.org/html/2007.14665); the local R² and Ric² renormalization freedoms are also described there. For the free conformal field content Euler coefficient and dimension-four trace freedom see del Río et al. [arXiv:1703.00908v2, Eqs.105–106](https://arxiv.org/html/1703.00908v2). All trace/stress calculations below use −+++ and T=−ρ+3p.

## 1. Exact absence of creation but unavoidable curvature trace

Conformal time satisfies dη=dt/a and spans all ℝ since a∼const |t|^(1/3). Each conformal massless scalar canonical mode is exactly v_k(η)=exp(−ikη)/√(2k); the full physical mode is v_k/a. Hence its in/out Bogoliubov β is identically zero for all k>0. The resulting Minkowski pullback vacuum is homogeneous, isotropic and Hadamard by smooth positive conformal transport; it has no state-dependent comoving radiation term. Equivalently, relative to the conformal transformation of the ordinary Minkowski vacuum, the state-dependent traceless stress is zero. In homogeneous/isotropic flat FRW all such traceless conserved pieces are a constant/a⁴; the conformal vacuum fixes that constant to zero (no Casimir term since space is ℝ³). Finite low-curvature cosmological/Newton couplings are taken fixed; the remaining local curvature-squared renormalization freedom is retained, not arbitrarily set to zero without comment.

In the four-dimensional conformally flat FLRW metric the Weyl tensor vanishes, R=6(H_dot+2H²), and the Euler density is
    E₄=24(H⁴+H² H_dot).
The conserved renormalized trace of real conformal scalar species is
    T=−A E₄+B □R, A=N/(5760π²)>0,
where B is a real scheme-dependent constant (the finite R² counterterm changes it). This follows from the fixed Hadamard coefficient (Riem²−Ric²)/(2880π²), which equals −E₄/(5760π²) on conformally flat four-metrics, and the remaining □R freedom. More generally N may be replaced by the standard weighted free conformal field content when appropriate. We use only real conformal scalars in the explicit species count. For homogeneous R and our signature, □R=−R_ddot−3H R_dot.

With T=−ρ+3p and covariant conservation,
    ρ_dot+4Hρ=−H T.
In this geometry the unique local particular source with zero extra a^-4 radiation is
    ρ_E=6A H⁴,
    ρ_B=B[H R_dot+H²R−R²/12]
       =B[6H H_ddot+18H² H_dot−3H_dot²].
Direct differentiation gives (d/dt+4H)ρ_E=24A H(H⁴+H²H_dot) and (d/dt+4H)ρ_B=B H(R_ddot+3H R_dot), proving exact conservation with the prescribed anomaly. For example in the second calculation the extra R contribution cancels because R/6=H_dot+2H². This identifies the full homogeneous vacuum energy for the chosen state and fixed finite couplings, not just a trace. In particular at the bounce H=0 the scheme-independent Euler energy vanishes, but the curvature-squared part in general does not.

## 2. Exact vacuum energy of the original standard LQC kinetic trajectory

For the actual bounce,
    H=x/[3t_B(1+x²)],
    H_dot=(1−x²)/[3t_B²(1+x²)²],
    H_ddot=2x(x²−3)/[3t_B³(1+x²)³].
Put y=x². Substitution gives the exact dimension-four vacuum term
    ρ_anom(t)= [ (2A/27)y²+(B/3)(y²−8y−1) ] /
                [t_B⁴(1+y)^4].
This demonstrates that zero particles is not zero renormalized source on the actual LQC background. In the B=0 prescription the Euler energy is nonnegative, vanishes at the bounce, and its ratio to the massless driving scalar density is proportional to y²/(1+y)^3; the ratio's exact maximum occurs at y=2 with value
    (8A/729)/(ρ_c t_B⁴) = (4N/3645) G²ρ_c.
But B=0 is only one admissible finite coupling choice. At y=0 the exact energy-density ratio in units 1/(ρ_c t_B⁴) is −B/3. At y=2 it is 8A/729−13B/81. Therefore for every real B (with fixed low-curvature couplings and the selected vacuum)
    sup_t |ρ_anom(t)/ρ_φ(t)| ≥ A/(135 ρ_c t_B⁴)
                               = N G² ρ_c/1350 .
To prove this lower bound without a parameter search, call the scaled supremum m. Evaluating at those two times implies B/3≤m and 8A/729−13B/81≤m, hence 8A/729≤m+13(3m)/81=(40/27)m, or m≥A/135. The result does not assert that this two-point lower bound is globally sharp; it is a robust strictly positive bound for any B. It cannot be eliminated by the finite R² ambiguity alone. This is a physically concrete species scaling and local polarization cost despite exact absence of particle production. It is not a proof of a minimum backreacted change in the geometry, since the self-consistent modified gravitational constraint with local curvature-squared terms has not been derived in this note. For small N the bound may be numerically small; large N increases it linearly for fixed effective background.

## 3. Exact complete null averaged anomaly and the one renormalization ambiguity

The actual background has complete radial null geodesics; Killing spatial momentum magnitude P>0 gives k^t=P/a and dλ=a dt/P. The quantum stress null contraction is (ρ+p)(P/a)². Its affine integral is
    A_null=P∫(ρ+p)dt/a .
Conservation gives ρ+p=−ρ_dot/(3H) on H≠0 and extends continuously by the explicit expressions at the bounce. The two geometric contributions are
    ρ_E+p_E=−8A H² H_dot,
    ρ_B+p_B=−(B/3)(R_ddot−H R_dot+2R H_dot).
The first follows by differentiation of ρ_E; for the second, differentiation of ρ_B simplifies to H times the parenthesis because R/6=H_dot+2H². As a check, the same pressure follows from (T+ρ)/3. The integral of (R_ddot−H R_dot)/a is a boundary term [R_dot/a], vanishing at both actual ends. Likewise
    ∫ H² H_dot/a dt = (1/3)∫ H⁴/a dt
because [H³/a] vanishes at both ends. Define the positive integrals
    I₁=∫ H_dot²/a dt, I₂=∫ H⁴/a dt.
Since R H_dot=6H_dot²+12H²H_dot, the exact null integral becomes
    A_null=−P[4 B I₁ +(8/3)(A+B) I₂].
This uses the complete physical affine ray, not a finite conformal-time window or an energy density evaluated at the bounce. Both integrals converge absolutely on the true massless background.

The ratio I₁/I₂ is exactly computable from the original a,H:
    I₁=(9a_B t_B³)^(-1)(J₀−2J₁+J₂),
    I₂=(81a_B t_B³)^(-1)J₂,
    J_n=∫_ℝ x^(2n)(1+x²)^(-25/6)dx
       =BETA(n+1/2,25/6−n−1/2), n=0,1,2.
Elementary beta recurrence gives J₁/J₂=10/9, J₀/J₂=160/27, hence I₁/I₂=127/3. Also
    I₂=BETA(5/2,5/3)/(81 a_B t_B³)>0.
Therefore the complete physical anomaly null average is the exact simple expression
    A_null=−(8/3) P I₂ [A+(129/2)B].
The Euler-only contribution always violates averaged null convergence in the effective source sign (negative quantum stress null average for A>0). But the finite R² counterterm can shift the total complete quantum ANEC either sign. Its sharp sign threshold on this actual background is B=−2A/129. At that threshold the integral vanishes, although the local vacuum stress cannot vanish identically by §2. This is why neither zero creation nor the sign of a particular subtraction-scheme anomaly component alone gives an invariant quantum focusing claim without fixing that physical curvature-squared coupling. The source term scales as P/(a_B t_B³), as expected for an affinely integrated dimension-four stress with comoving momentum normalization.

## Scope and formal checks

This extends the actual standard LQC kinetic bounce to a separately derived, conserved renormalized conformal spectator source, with exact complete null averaged stress and a strictly nonzero curvature polarization lower bound even after varying the finite R² ambiguity. It assumes the physical fixed effective FLRW metric and ordinary relativistic conformal spectators, not every LQC perturbation prescription, an interacting matter sector, finite-volume torus Casimir vacuum, or microscopic quantum geometry. The anomaly itself is standard QFT; the physical exact source, beta integral and two-point bound are consequences of that standard input on this actual effective LQC background. LQCConformalVacuumAnomaly.lean checks finite polynomial, beta-ratio arithmetic and the two-time inequality (rational field); local renormalized QFT, curvature, conservation and affine integration are analytic proofs herein.
