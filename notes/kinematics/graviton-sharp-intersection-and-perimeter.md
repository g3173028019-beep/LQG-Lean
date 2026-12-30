[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# What returns of the sharp LQG loop–surface pairing in the actual two-helicity graviton vacuum?

Although an individual sharp real-Barbero line Weyl has **no** normal Fock limit, a product of actual commutators involving it does. For a general piecewise-smooth closed loop C, this experiment reconstructs the oriented intersection with an arbitrary transverse sharp spanning surface Σ (up to the separately excluded homogeneous mode). The ultraviolet fluctuation of the same tube reads geometric perimeter. These are linearized radiative-gravity statements, not the non-Abelian nonlinear Weyl algebra.

Use B,Π and the marked flat T³ convention of true-linear-graviton-barbero-and-sharp-observables.md, and keep nonzero k only. Let V be torus volume. Define the loop current J_C(k)=∮_C exp(−ik·x) dx and the surface vector S_Σ(k)=∫_Σ exp(−ik·x) n(x)dA. Fix a *constant material color* unit vector u. Define X_(u,ε)(C)=∮_C (heat-smoothed B_ai)(x)u^i dx^a, with full spatial Fourier multiplier exp(−ε²|k|²/2). Define the sharp oriented triad flux F_u(Σ)=∫_Σ n^a Π_ai u^i dA. We do not replace this signed flux by the nonlinear positive area operator.

## General sharp surface. Only its boundary matters in the radiative theory

The closed-loop current satisfies k·J_C(k)=0. Stokes gives J_(∂Σ)(k)=i k×S_Σ(k) up to simultaneous orientation convention. Put P=I−kkᵀ/|k|². The genuine TT covariance satisfies T_au,bu=P_ab P_uu/2 for the same color on both sides; the two possible mixed contractions cancel. Consequently

    Var F_u(Σ)=1/(4γ² V) Σ_(k≠0) |J_(∂Σ)(k)|² [1−(khat·u)²]/|k|³.

Indeed |P S|²=|k×S|²/|k|². This formula is independent of how the boundary is spanned and annihilates even closed nontrivial homology fluxes when the homogeneous triad moduli are excluded. It is finite for any surface whose boundary is a finite union of embedded regular piecewise C¹ curves with finite local Lipschitz charts; corners and separate components are harmless. To prove the upper bound write |k|⁻³ as the heat integral Γ(3/2)⁻¹∫₀∞ t^(1/2)e^(−t|k|²)dt. The mean-subtracted periodic heat kernel at large t decays exponentially, and at small t its local Gaussian bound gives at most C[1+log₊(1/dist(x,y))] after time integration. The double boundary arclength integral of this logarithm is finite: the length of each chart in a ball of radius d is O(d), and there are finitely many charts. One may first truncate/smooth the boundary currents and then use this uniform bound. Thus F_u is the usual normal self-adjoint Segal field even for *curved* sheets with sharply specified aperture. No assertion is made for arbitrary fractal boundaries or a color field varying along the sheet.

## Sum of three genuine color experiments restores the intersection phase

Take a common oriented orthonormal color basis u_i aligned with the background triad. For distinct i the following group commutators are scalars individually, so their product causes no inter-color ordering issue. The identity

    Σ_i T_(a i,b i)(k)=P_ab(k)

and the transversality of J_C cancel the *whole* TT projection in their summed bracket. Thus for transverse intersections in the interior of Σ with C disjoint from its boundary,

    lim_(ε↓0) Σ_i [X_(i,ε)(C),F_i(Σ)]/i
      = I(C,Σ) − J_C(0)·S_Σ(0)/V.

The finite-ε first term is the usual convolution-regularized oriented intersection: integrating the Gaussian approximate delta in arclength and surface coordinates gives the sign at each simple crossing, since the Jacobian is |tangent·normal|. The second term is precisely the suppressed k=0 Fourier mode and does not require a guess about large loops. For a contractible C, J_C(0)=0, so the exact signed integer or (when applicable) linking number with ∂Σ is recovered. For a once-winding longitude and a **closed** transverse two-torus, the correction cancels its geometric intersection 1, consistent with zero radiative flux.

In particular, for real s,t the product over i of

    exp(itX_(i,ε)) exp(isF_i) exp(−itX_(i,ε)) exp(−isF_i)

converges **in operator norm** to exp{−ist[I(C,Σ)−J_C(0)·S_Σ(0)/V]} I. Each bounded finite-thickness expression is a legitimate Fock operator; individual line Weyls can still converge weakly to zero. This gives a precise piece of the graph intersection dictionary surviving the Fock/loop mismatch. A *single* projected polarization need not give this integer, as the explicit straight-line result in the preceding note shows.

## General closed line: leading divergence reads perimeter and tangent polarization

For a simple regular piecewise C² closed curve with unit tangent t(l) almost everywhere, the true variance is

    Var X_(u,ε)(C)
      =(1+γ²)/(4V) Σ_(k≠0) |k| e^(−ε²|k|²) |J_C(k)|² [1−(khat·u)²],
    ε³ Var X_(u,ε)(C) → (1+γ²)/(64√π) ∫_C [1+(u·t(l))²] dl.

The equality uses J_C·k=0 and the same matched-color tensor formula. In particular

    ε³ Σ_(i=1)^3 Var X_(i,ε)(C) → (1+γ²) length(C)/(16√π).

The color trace removes tangent bias; the full polarization profile measures the integrated tangent dyads as well as length. A repeated traversal or an exactly retraced overlapping segment must be treated as a *signed current*, not assigned independent edge-noise length.

For details, the inverse Fourier kernel K of |p|[1−(phat·u)²]e^(−|p|²) on R³ obeys |K(z)|≤C(1+|z|)^(-4). Write the symbol as (|p|²−(u·p)²)|p|⁻¹e^(−|p|²), use |p|⁻¹e^(−|p|²)=π^(−1/2)∫₁∞(v−1)^(-1/2)e^(−v|p|²)dv and differentiate the Gaussian twice. The resulting integral has the stated decay. Periodization gives the torus kernel ε^(-4) Σ_N K((x+LN)/ε). In the arclength double integral, bounded local length in small balls and this decay uniformly bound the remaining ε^(-1) convolution along the curve. At regular simple points only the tangent contributes: put l'=l+εr; the tangent product tends to 1 and the inner integral tends to ∫_R K(r t)dr. Point crossings/corners of measure zero do not change this leading term in finite regular chart families. Fourier slicing makes that constant (2π)^(-2) times the integral of |p|e^(−|p|²)[1−(phat·u)²] on the plane normal to t. Its radial integral is π^(3/2)/2 and the angular factor is [1+(u·t)²]/2, giving the displayed coefficient. For a straight period-L z-line, u=z and division by L² for the previous averaged detector reproduce exactly its ε⁻³ coefficient.

Native LQG.Kinematics.ALTrueTTLoopSurface, SHA be6c77242340c8400fb4fe04fdf2c9d561f93d7dec7c98bbb96458199f156c1f, checks the same-color cancellation, all-color transverse trace, closed-current contraction, boundary energy and traced tangent identities. Norm convergence of the scalar phase, surface bounds and tube asymptotics are analytical as set out here.
