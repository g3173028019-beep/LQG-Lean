[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual HKSW entropy-admissible postbounce release shock and analytic M² release time

## Scope and primary model
Use the actual marginally bound dust effective conservation law in Husain–Kelly–Santacruz–Wilson-Ewing [arXiv:2109.08667v2](https://arxiv.org/abs/2109.08667v2), Eqs.17–21 and 25 (Godunov evolution). In the same dimensionless Planck/Immirzi convention as their numerical examples, we construct an exact weak entropy solution for a specific idealized **already postbounce** shell preparation, starting from vacuum on the expanding polymer branch behind a mass-M front and the collapsing exterior vacuum branch ahead. The front is a genuine compound rarefaction plus moving shock (not simply a discontinuous vacuum-to-vacuum line), its continuous dust mass and shell mass are nonnegative, and its remaining release time to the original exterior trapping radius has analytically the coefficient 8π/3 in M² for the large-mass family. This supplies an actual entropy-admissible realization of the physical release scaling found numerically by the original work, not a proof of their arbitrary collapsing smooth initial profiles, not a correction of their Godunov algorithm, and not a claim of bounded classical curvature at a distributional shock.

## 1. Actual physical conservation law and characteristic chart
The gauge-fixed marginally bound model has B=xb, effective mass and flux identical:
\[
 B_t+\partial_x f(x,B)=0,\quad f(x,B)=\tfrac12 x³\sin²(B/x²)=m(x,t),\quad
 4πx²\rho=\partial_x m .
\]
The actual metric shift is N^x=−(x/2)\sin(2B/x²). Use the unambiguous B conservation variable selected by the source (not a different nonlinear weak extension). Define u=B/x² and F(u)=\frac12\sin²u. On x>0 the smooth characteristic equation is
\[
 u_t+x F'(u)u_x=-3F(u).
\]
The collapsing vacuum exterior mass M is B_R=−x² ε(x), ε(x)=arcsin√(2M/x³). It is an exact stationary solution for x>(2M)^{1/3}; its flux is M. Inside, B_L=−πx² is the expanding-polymer-branch vacuum with flux and shift zero. Fix any 0<ε_0<π/4 and take initial shell radius X_0³=2M/\sin²ε_0. Prepare at t=0 the vacuum interior 0<x<X_0 and stationary exterior x>X_0. This has a nonnegative mass measure concentrated at the radius X_0 and total mass M. It is an idealized postbounce weak datum rather than the original smooth pre-collapse data. The nonzero polymer branch at m=0 is legitimate in this selected physical B equation and is not transformed discontinuously into another conserved variable.

The left expanding branch of the fan is u=−π+θ, 0≤θ≤ε_0, with characteristic equations
\[
 \dot x=x\sin\theta\cos\theta,\quad
 \dot\theta=-\frac32\sin²\theta,\quad
 \cot\theta(t)=\cot q+\frac32 t,\quad
 x(t,q)^3=X_0³[1+3t\sin q\cos q+\tfrac94t²\sin²q] ,
\]
where q is the characteristic's initial angle at X_0. For q=0 take the continuous extension θ=0,x=X_0. The formulas follow from d/dt(cotθ)=3/2 and the exact constancy of m(q)=X_0³\sin²q/2 on each characteristic. This is a characteristic solution of the original PDE, not an imposed self-similar geometry. For t>0 and 0≤q<π/4, x_q>0 since the derivative of its cubed bracket is 3t cos 2q+(9/2)t² sin q cos q. Thus a smooth rarefaction fan is described by the invertible q↔x map, and its physical mass m(q) strictly increases outward.

## 2. The actual scalar-flux entropy condition at a compound wavefront

Translate the shock's polymer phase variable by π, so the frozen flux is F(θ)=\sin²θ/2 on [0,π]. At any shock radius X let ε=ε(X), right phase π−ε, left phase θ∈[0,ε]. The jump B_R−B_L=X²(π−ε−θ)>0. The Rankine–Hugoniot speed for the exact conservation law is
\[
 V=\dot X=\frac{M-m_l}{X²(\pi-\epsilon-\theta)}
 =X\frac{F(\pi-\epsilon)-F(\theta)}{\pi-\epsilon-\theta}.
\]
For a scalar law with smooth spatially varying flux, the local jump entropy condition is the frozen-flux condition: over an increasing jump the flux graph must lie on or above its secant. The smooth x-dependence introduces regular source terms in the entropy balance but no additional delta term; the shock condition is exactly as displayed. The initial pure vacuum-to-vacuum shock with θ=0 would not by itself be entropy-admissible because F'(0)=0<V/X. One therefore resolves the Riemann fan rather than simply declaring the abrupt line admissible.

For 0<ε≤ε_0<π/4, define
\[
 H_\epsilon(\theta)=F'(\theta)(\pi-\epsilon-\theta)
                       -[F(\epsilon)-F(\theta)].
\]
Then Hε(0)<0, Hε(ε)>0, and Hε'=F''(θ)(π−ε−θ)>0 on [0,ε], since F''=cos2θ>0. There is a unique tangent threshold θ_*(ε)∈(0,ε). For each left θ∈[θ_*,ε) the increasing shock is entropy-admissible. Indeed its positive secant slope S=V/X obeys F'(θ)≥S. As phase moves right, F' first increases up to π/4, then decreases to zero at π/2 and is negative on (π/2,π−ε); the slope difference F'−S changes from nonnegative to negative exactly once. Since graph-minus-secant vanishes at both ends, it stays nonnegative on the whole interval. At θ=θ_* the wave is tangent to the left rarefaction. This solves the correct nonconvex scalar local jump problem for this postbounce preparation, without claiming the original smooth simulation used a single isolated discontinuity.

## 3. Global explicit fan and entropy shock construction

Let q_* = θ_*(ε_0). We construct an actual shock X(t)=x(t,q(t)) on the characteristic fan, with q(0)=q_*. Take θ(t)=θ(t,q(t)), m_l=m(q(t)), ε(t)=arcsin√(2M/X(t)^3). The Rankine–Hugoniot equation is the single ODE
\[
 x_q(t,q)\dot q=V(t,q)-x_t(t,q),\qquad
 V(t,q)=\frac{M-m(q)}{x(t,q)^2[\pi-\epsilon(x(t,q))-\theta(t,q)]}.
\]
All quantities are explicit from the original characteristic flow. Although x_q vanishes at t=0 (fan apex), the correct tangent condition makes this a regular singular IVP. Put G(t,q)= [V-x_t]/[x_q/t], a real analytic function near (0,q_*); x_q/t at t=0 equals X_0 F''(q_*)>0. Tangency makes G(0,q_*)=0. The derivative of the secant slope with respect to q is (S−F'(q))/(π−ε_0−q), zero at q*, while the left characteristic derivative is X_0 F''(q_*). Thus G_q(0,q_*)=−1. Let d=q−q_*. Then t d'+d=\widetilde H(t,d), where \widetilde H=O(t+d²) with ∂_d\widetilde H=O(t+|d|). The integral equation
\[
 d(t)=t^{-1}\int_0^t\widetilde H(s,d(s))ds
\]
gives the unique local solution with d=O(t) by contraction on a small interval in the weighted continuous norm sup |d(t)|/t. It solves the original ODE for t>0 and has the right initial limit. This handles the apex rather than postulating a freely chosen fan label.

Now verify the entropy condition and global continuation. Let α=√(m(q)/M), so \sinθ=α\sinε, and 0<α<1 when 0<q≤q_*. The exact left characteristic speed is x_t=X\sinθ\cosθ. The entropy inequality V≤x_t is equivalently
\[
 E(q,X):=\frac{2\alpha\cos\theta(\pi-\epsilon-\theta)}{\sin\epsilon}
                  -(1-\alpha²)\ \ge0 .
\]
At fixed positive q, increasing X decreases ε and θ, increases cosθ and π−ε−θ and decreases the denominator; thus E strictly increases with X. At t=0,q=q_* one has E=0. Along that fixed q characteristic x_t>0, E_t>0; equivalently G_t(0,q_*)<0 because V−x_t has the opposite sign of E. The weighted integral solution has d(t)=G_t(0,q_*)t/2+o(t), so E>0 and q'<0 immediately (use the resulting limit of G/t). More explicitly throughout t>0, q'= (V−x_t)/x_q has sign opposite to E. If E were to become negative after the initial segment, at its first zero q'=0, while X'=V>0 and ∂_X E>0. Thus E' would be positive, impossible for a first crossing from positive to negative. The front stays entropy-admissible and 0<q(t)≤q_* decreasing. This also keeps θ≤q≤q_* and \sinθ/\sinε<1, so it stays in the correct increasing-jump entropy sector.

There is no later obstruction at a finite time. Since m(q)≤m(q_*)<M, the positive angle gap D=π−ε−θ stays between π−ε_0−q_*>0 and π, giving
\[
 \frac{3(M-m(q_*))}{\pi}\le\frac{dX³}{dt}
      =\frac{3(M-m(q))}{\pi-\epsilon-\theta}
      \le\frac{3M}{\pi-\epsilon_0-q_*}.
\]
Thus X increases, remains finite at finite t, and grows without bound at infinite t. A finite-time q=0 is impossible because x(t,0)=X_0 while X(t)>X_0. The explicit map x_q>0 for t>0 and the ODE is smooth away from the apex. Standard finite-interval continuation proves a global solution t>0.

Define B=−πx² at x≤X_0; B=x²(−π+θ(t,q(x,t))) in the fan X_0<x<X(t); and B=−x² ε(x) for x>X(t). At the inner fan edge θ→0 continuously, with zero flux. Across the actual moving shock the derived Rankine–Hugoniot condition holds and the entropy jump inequality is satisfied; all other regions are smooth solutions of the appropriate characteristic/ stationary equations. The initial fan width tends to zero; hence these pieces give an actual global piecewise smooth weak entropy solution of source Eq.20 with the specified initial trace and no flux through x=0. The smooth fan mass derivative is nonnegative because x_q>0, m'(q)≥0, and the shock jump of mass is M−m_l>0. Therefore the physical dust mass measure is nonnegative, comprising a continuous fan and a positive shell. The distributional shell metric is not asserted to be a smooth vacuum solution at the discontinuity.

## 4. Actual asymptotic release and horizon-scale time

The bounds above show X³=Θ_M(t). If q(t) had positive limit, the explicit characteristic radius would grow as t² in cube; contradiction. Thus q→0 and m_l→0, while ε→0 and θ→0. The exact shock ODE yields
\[
 \frac{X(t)^3}{t}\longrightarrow\frac{3M}{\pi}.
\]
There is additional physical information in the interior rather than just the shock position. Divide the actual cube characteristic formula by t:
\[
 \frac{X³}{X_0³ t}=t^{-1}+3\sin q\cos q+\frac94 t\sin²q .
\]
The first two terms tend to zero, and hence
\[
 t\sin²q(t)\longrightarrow\frac{4M}{3\pi X_0³},\qquad
 m_l(t)\sim\frac{2M}{3\pi t},\qquad
 \theta(t)\sim\frac{2}{3t}.
\]
The last asymptotic follows directly from cotθ=cot q+3t/2, cot q=Θ(√t). The physical shock carries M−m_l→M, with a decreasing fan mass and outgoing shock-to-left-characteristic speed ratio →1/2. This comes from the genuine entropy fan, not from setting its mass exactly zero at finite t.

For the stationary exterior the source apparent-horizon function is
\[
 \Theta_+=1-(N^x)^2
   =1-\frac{2M}{x}\left(1-\frac{2M}{x³}\right).
\]
For large M there is a strict outer root X_H=2M[1+o(1)] (set x=2Mz in the polynomial equation, then the outer root tends to z=1). The selected initial radius X_0=Θ(M^{1/3}) lies between the inner and outer scales for large M; in particular the exterior at the front is then initially future-trapped immediately outside the shell. At fixed ε_0, scale x=M^{1/3}\hat x. Both the exact characteristic law and shock ODE after dividing the radial speeds by M^{1/3} lose all M dependence. Thus the asymptotic X³/t→3M/π is a **single** rescaled solution's asymptotic, uniform for this prescribed large-mass family at its varying horizon release time. The shock reaches X_H at t_H determined by X(t_H)=X_H. Since X_H³/M→∞, t_H→∞ in that single scaled solution, giving the explicit leading coefficient
\[
 t_H\sim\frac{\pi X_H^3}{3M}\sim\frac{8\pi}{3}M² .
\]
This is the remaining time measured from the chosen idealized postbounce preparation, in the source units, not yet the general total lifetime from smooth collapse initial conditions. It agrees analytically with the leading numerical scaling of the original model in this particular entropy-admissible release sector.

The fan itself does not create future trapped surfaces: in its expanding phase N^x=−x sinθ cosθ≤0, outgoing null coordinate velocity 1−N^x≥1. During early fan evolution the scalar 1−N² may vanish in an anti-trapped rather than future-trapped region. By and after t_H for large M, even this does not occur in the smooth fan: θ(t,q)≤2/(3t) and x≤X(t)≤C[M(1+t)]^{1/3} uniformly, so |N^x|≤C M^{1/3}(1+t)^{1/3}/t=O(M^-1) at t≥t_H. The exterior for x≥X(t)>X_H is untrapped, and the smooth vacuum inside has N^x=0. We assert disappearance of the smooth effective trapping horizons on the two sides as the physical shell passes the stationary outer radius, not a global event-horizon or continuous-distributional-curvature theorem.

## Verification boundary

KSWEntropyReleaseShock.lean checks exact rational characteristic volume factor, label derivative positivity, Rankine–Hugoniot cube rate, tangent and regular singular ratio identities, fan mass coefficient and exterior invariant algebra. The actual conservation law, entropy graph and regular-singular shock construction, global ODE continuation, physical mass measure, uniform scaling and horizon release proof above are analytical, not claimed kernel-checked. No full build; we retain the source-selected weak B equation and distinguish the idealized postbounce datum from arbitrary physical collapse or alternative regularizations.