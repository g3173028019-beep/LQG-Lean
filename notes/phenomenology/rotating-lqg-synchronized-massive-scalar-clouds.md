[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact synchronized scalar cloud tower on the published rotating LQG effective black hole

## Scope and primary equations

For the actual symmetric Brahma–Chen–Yeom rotating effective metric [arXiv:2012.08785v3](https://arxiv.org/abs/2012.08785v3), we derive existence of an infinite discrete tower of massive scalar cloud masses at the true synchronous horizon frequency ω=mΩ_H, with an exact leading high-radial-node Coulomb accumulation. This is an exterior physical spectral theorem on the given effective metric, not a near-Kerr fit, no numerical QNM root assumption. It establishes actual smooth horizon-regular bound modes, not exponentially growing modes away from synchrony, nonlinear scalar hair, or a complete rotating loop quantization. The later scalar QNM paper arXiv:2310.00253 provides the same rewritten background functions but we use the original explicit Appendix D Klein–Gordon equations and the true horizon generator.

Restore length dimensions, M=M_B=M_W>0, 0<a<M, c=8A_λ M², q=6A_λ M² where the source's A_λ>0. At y>y_H on the positive exterior,
\[
 h(y)=\sqrt{y²+c},\quad b²=h(y)²-q,\quad P=b²+a²,\quad
 \Delta=h(y)²-2Mh(y)+a²=(h(y)-h_+)(h(y)-h_-),
\]
where h_±=M±√(M²−a²), y_H=√(h_+²−c)>0. Restrict to this strict nonextremal horizon domain, so all exterior coefficients smooth and b²≥b_H²>0. The angular velocity is the actual metric's Ω_H=a/P_H with P_H=P(y_H)>0, as derived independently in rotating-lqg-fixed-polymer-firstlaw.md. Fix m∈ℕ positive, any angular label l≥m, and the real frequency ω=mΩ_H>0. We vary only the free spectator mass μ>ω on this fixed actual background; write \delta=μ²−ω²>0.

For mode \Phi=e^{-iω t+imφ}Y(y)Z(z), z=cosθ, original App.D Eqs.53–54 give exactly
\[
 -\partial_z[(1-z²)\partial_z Z]
  +\left[\frac{m²}{1-z²}+a²\delta\,z²\right] Z=A_l(\delta)Z,
\quad C_l(\delta)=A_l(\delta)+a²ω²-2amω,
\]
and
\[
 -\partial_y(\Delta\,\partial_y Y)
   +\left[\mu² b²+C_l(\delta)-\frac{K(y)^2}{\Delta}\right]Y=0,\qquad
 K(y)=\omega P(y)-am .
\]
Both are the original separated physical equations with the same angular convention (the shift from Eq.53 uses m²z²/(1−z²)=m²/(1−z²)−m²). The regular angular eigenvalues are simple in each fixed m sector, and genuine self-adjoint Sturm–Liouville with smooth bounded potential a²δ z² perturbation gives continuous nondecreasing A_l(δ), via the min-max principle; Lipschitz constant at most a². Thus C_l(δ) is continuous and nondecreasing.

## 1. The physical synchronous horizon boundary is regular and self-adjoint

The synchronization imposes a genuine cancellation at the horizon:
\[
 K(y)=\omega(P(y)-P_H)=\omega(h(y)^2-h_+²),\qquad
 K²/\Delta=\omega²\frac{(h-h_+)(h+h_+)²}{h-h_-}.
\]
This vanishes linearly and is smooth at y=y_H because h_+>h_-. The radial potential after cancellation is finite there; Δ has a simple positive derivative in y. For each δ>0 define the radial real quadratic form on L²(dy):
\[
 Q_\delta[Y]=\int_{y_H}^\infty \left\{\Delta|Y'|²+
       [(\omega²+\delta)b²+C_l(\delta)-K²/\Delta]|Y|²\right\}dy .
\]
Use the closure of smooth compactly supported exterior functions in the Friedrichs form norm, with a harmless positive multiple of the norm added for coercivity. Near the horizon s=y−y_H, Δ is comparable to s. The change of variable r=2√s locally turns \int (\Delta|Y_s|²+|Y|²)ds into a norm equivalent to the standard radial H¹ norm on a two-dimensional disk. The origin has zero H¹ point capacity in two dimensions (a logarithmic cutoff explicitly approximates regular constants with energy tending to zero); finite Y regular at the horizon is admitted, while a logarithmic branch Y∼log s has infinite derivative form energy. Thus the form's boundary condition is precisely the analytic regular branch, not a Dirichlet wall at the event horizon.

As y→∞ the potential in the original Y form grows as \delta y²−2Mω² y+O_\delta(1), since b²=y²+O(1), \Delta=y²−2My+O(1), K=\omega y²+O(1). In particular for every δ>0 the form is bounded below and confining at infinity. Compact embedding on every inner finite interval follows from the radial disk equivalence and ordinary local Rellich away from the horizon; the positive y² tail controls escaping L² mass. Hence its Friedrichs radial operator has compact resolvent, with finite negative index. The normalizable zero modes used below are genuine radial eigenfunctions with the stated regular boundary condition.

A regular zero solution is analytically smooth on the future horizon in ingoing coordinates v=t+∫P/Δ dy, \tildeφ=φ+∫a/Δ dy. The phase factor from separation differs from e^{-iω v+im\tildeφ} by exp(i∫K/Δ dy), and K/Δ extends smoothly at y_H exactly because ωP_H=am. The ODE has one analytic Frobenius solution and one logarithmic solution; its finite form derivative norm removes the logarithmic one. At infinity δ>0 gives exponentially decaying radial solutions by the standard bound-state equation, with no incoming flux from infinity. Smoothness in horizon-penetrating fields and decay at infinity provide finite physical local energy and finite total energy on a smooth regular exterior horizon-penetrating spacelike slice. These are stationary bound configurations in the co-rotating sense, not imposed reflecting boundary modes.

## 2. Infinite sequence of actual scalar cloud masses by the physical radial index

For δ>0 the form domain can be taken common on every compact δ-interval inside (0,∞), with the same y² confinement weight. C_l continuous and nondecreasing and b²≥b_H² imply
\[
 Q_{\delta_2}[Y]-Q_{\delta_1}[Y]
 \ge (\delta_2-\delta_1)b_H²\|Y\|_2²,\qquad \delta_2>\delta_1>0.
\]
Therefore each ordered radial eigenvalue \lambda_j(\delta) is continuous and strictly increasing in δ; continuity follows by relatively bounded variation of the common y² form and the min-max characterization. For sufficiently large μ, all eigenvalues positive: K²/(Δb²) is bounded over the exterior (smooth vanishing at horizon and →ω² at infinity) and C_l bounded below by C_l(0), while μ²b² dominates uniformly.

On the other hand as δ↓0 the negative index diverges. At δ=0 the far potential in the Y form is −2Mω²y+O(1). On arbitrarily many pairwise disjoint far shells of radius R and width comparable with R, smooth bumps normalized in L² have derivative form energy O(1), whereas their potential energy tends to −∞ linearly in R. For each prescribed finite number of such shells choose R large enough for strict negativity, then continuity in δ on their compact supports preserves their negative-definite span for all sufficiently small positive δ. Thus \lambda_j(\delta)<0 for δ sufficiently close to zero for every fixed j. Its unique crossing of zero at some \delta_j>0 follows. At any zero the radial ODE with the regular horizon condition and square-integrable infinity condition has at most one independent solution, equivalently simple radial Sturm–Liouville eigenvalues. The crossing sequence is strictly decreasing \delta_1>\delta_2>\cdots>0, tending to zero because the negative index is finite for every positive δ. Therefore the actual metric has a countably infinite sequence of distinct synchronous scalar cloud masses μ_j=√(ω²+\delta_j)>ω, accumulating at the mass threshold ω from above. This is for every fixed nonzero positive azimuthal m and each permitted angular l on every fixed strict nonextremal background of the stated family.

## 3. Exact leading high-node Coulomb accumulation

The mass accumulation rate can also be obtained analytically without a matched-asymptotic approximation in the quantum interior.

Fix a sufficiently large R>y_H and impose a Dirichlet cut at R. This is one continuous scalar condition on the radial form on the entire exterior; its negative index differs from the original by at most one by the min-max principle. It decouples the inner and tail forms. The inner negative index is uniformly bounded as δ↓0 because Q_δ≥Q_0 on this fixed finite interval and the inner Q_0 is bounded below with compact resolvent by the just-established local embedding. It suffices to count negative directions in the physical tail problem with Dirichlet at R up to O(1).

On the tail make the exact Liouville amplitude substitution U=√Δ Y, retaining the original radial coordinate y. Integration by parts for functions vanishing at R and compactly supported at infinity, then form density, gives the exact sign-equivalent form
\[
 \int_R^\infty (|U'|²+V_\delta(y)|U|²)dy,\quad
 V_\delta=(\mu² b²+C_l)/\Delta-K²/\Delta²+
               (\sqrt\Delta)''/\sqrt\Delta .
\]
This is not a unitary map between the original L² norms, but is an invertible form transformation on the core and preserves the negative-index count. Its closure has the relevant tail form domain; alternatively the sign count follows directly by approximation on compactly supported tail functions in both forms. The homogeneous massive radial equation has exactly this transformed zero spectral equation.

The actual metric has a Coulomb tail with ADM mass M:
\[
 V_\delta=\delta-\frac{2M(\omega²-\delta)}{y}+O(y^{-2}),\qquad
 y\to\infty ,
\]
uniformly for δ in a sufficiently small bounded interval. To check the coefficient, b²/Δ=1+2M/y+O(y^-2), K²/Δ²=ω²(1+4M/y)+O(y^-2), C_l/Δ=O(y^-2), and the Liouville derivative is of still shorter range. Thus the far attraction at δ=0 is 2Mω²/y irrespective of the quantum throat corrections. For any ε>0 choose R large and then δ small enough that pointwise
\[
 \delta-\frac{2M\omega²+\epsilon}{y}\le V_\delta(y)\le
 \delta-\frac{2M\omega²-\epsilon}{y}.
\]
Choose ε<2Mω². Both comparison forms are ordinary Coulomb half-line operators restricted to y≥R with Dirichlet at R.

For completeness, the operator −d²/dy²−B/y on (0,∞) with regular Dirichlet origin has negative eigenvalues −B²/(4n²), n=1,2,…. Solving at −s² uses U=y e^{-sy}v(2sy) and the regular confluent hypergeometric equation; square integrability requires termination at degree n−1, so B/(2s)=n. The fixed inner interval (0,R) has finite negative index: the 1/y singularity is infinitesimally form-bounded by Dirichlet kinetic energy (use |U(y)|²≤y∫_0^y|U'|² near the origin and the bounded weight away from it). Dirichlet splitting at R changes index by at most one and removes only finitely many inner negative states. Consequently the tail Coulomb operator with additive δ has negative count B/(2√δ)+O_R,B(1). Min-max under the comparison yields
\[
 \frac{2M\omega²-\epsilon}{2}\le
 \liminf_{\delta\downarrow0}\sqrt\delta\,N_-(Q_\delta)
 \le\limsup_{\delta\downarrow0}\sqrt\delta\,N_-(Q_\delta)
 \le\frac{2M\omega²+\epsilon}{2}.
\]
Send ε→0. Thus \sqrt\delta\,N_-(Q_\delta)→Mω². By strict monotonic eigenvalue crossings and simplicity, at \delta_j the number of strictly negative radial eigenvalues is j−1 (starting j=1). It follows that the actual scalar cloud mass accumulation is
\[
  j\sqrt{\mu_j²-\omega²}\ \longrightarrow\ M\omega²,\qquad
  \mu_j-\omega\sim\frac{M²\omega³}{2j²}.
\]
The leading coefficient depends on the actual horizon frequency ω=mΩ_H and ADM mass, not directly on an assumed classical Kerr inner metric. Subleading shifts involve the modified effective radial geometry and angular spectrum and are not established here. This is a full infinite asymptotic sequence at fixed actual background and angular quantum numbers, not a finite radial sample or a claim about free-field unstable frequencies for arbitrary fixed μ.

## Verification boundary

RotatingLQGSynchronizedScalarClouds.lean certifies finite exact algebra for actual horizon synchronization cancellation, metric root factorization, the angular eigenvalue shift, Coulomb tail coefficient and the strict mass-order comparison polynomial. The existence and asymptotic count rely on analytic Sturm–Liouville form, compactness, min-max, Liouville, and exactly solved comparison Coulomb problems in this note, not claimed kernel-checked by the finite leaf. No full build, no standalone priority allegation, no proof of nonlinear scalar hair.