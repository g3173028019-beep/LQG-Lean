[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Existence of a genuine massive hybrid LQC tensor zero resonance and finite continuum in/out particle and produced-energy sector

The previous complete massive hybrid tensor result classified actual infrared scattering by the exact zero transfer C_h. If nonzero, β_k~const·k^-3; if zero, β_k~const·k^-1 with a rigorously nonzero L²-zero-mode coefficient, giving finite continuum infrared particle and produced-energy integrals. The latter case was left conditional. Here show it is actually realized by at least one finite positive mass parameter on the exact original family of standard LQC massive quadratic inflaton backgrounds with fixed pure-kinetic bounce data, not by an artificial tensor potential or a truncation. The proof is an analytical parameter-continuity argument between a true massless limit and a rigorously averaged genuine large-mass limit; it requires no scan or numerical root. This is an existence theorem, not a statement that a phenomenologically chosen particular inflaton mass realizes it.

## 1. Exact true massive homogeneous parameterization and finite optical interval

Fix a_B>0, ρc>0, G>0 and initial conditions φ(0)=0, φdot(0)=√(2ρc), H(0)=0. Set H0=√(8πGρc/3), t_B=2/(3H0), τ=t/t_B and M=m t_B. For M>0 write the original massive density variables in signed form
```
ρ=ρc/(1+x²),    H=H0 x/(1+x²),
φ=√(2ρ)/m sinθ,  φdot=√(2ρ) cosθ .
```
The actual source homogeneous equations (previous scalar global derivation) are exactly equivalent, smoothly across this bounce, to
```
x'=1+cos2θ=2cos²θ,                        x(0)=0,
θ'=M+[x/(1+x²)] sin2θ,                   θ(0)=0,
(log a³)'=2x/(1+x²),                     a(0)=a_B,
```
where primes here denote d/dτ. The first follows directly from energy conservation ρdot=−3H(ρ+P) and the signed parametrization; the smooth ODE form is valid at x=0 by the explicit reconstruction of ρ,H,φ,φdot. The second is the actual massive polar scalar equation. Thus positive τ is the expanding branch; negative τ is its time reverse with x,θ odd, a even. P/ρ=cos2θ. These ODEs have a smooth global solution (x' bounded, θ' bounded for fixed M, and logarithmic scale derivative bounded); at M=0 they give θ=0, x=2τ and a³/a_B³=√(1+4τ²), exactly the prior true massless kinetic bounce. In particular the background coefficients in this representation depend continuously on M on every fixed finite τ interval, including zero.

Put A=a³/a_B³ and use the exact physical-area zero-mode tensor canonical variable h=μ/a. The true hybrid-dressed mass difference Δ from the previous IR note is (8πG/(3ρc))a²ρ(ρ+3P). At k=0 its actual equation is
```
d/dt [a³ dh/dt] = −a³ (Δ/a²) h.
```
Introduce dimensionless optical coordinate y(τ)=∫_0^τ A(s)^−1 ds, equivalently y=(a_B³/t_B)∫_0^t a^-3 dt. Its exact original zero equation becomes
```
h_yy + q_M(y) h=0,
q_M(y(τ))=(4/9)[A/(1+x²)]² [1+3cos2θ].
```
The factor 4/9 follows from t_B² H0²=4/9 and has no dust replacement. Denote J_M=(−L_M/2,L_M/2), L_M=∫_R A^-1 dτ. For each M>0 the previously established actual massive dust tails imply L_M<∞ and q_M bounded on J_M; below we record locally uniform bounds needed for parameter continuity. The true zero transfer C_h=0 is precisely the presence of a nonzero Dirichlet solution of this optical equation at the two ends. This equivalence uses the actual full tensor zero tail: finite h,p_h limits, and decaying end with h=0 uniquely determined by its nonzero constant momentum. The two Dirichlet boundary conditions here are not extra rules for the finite-k dynamics: they identify the threshold L² zero mode of the actual all-line canonical μ equation, as in the previous classification.

Accordingly define the self-adjoint Dirichlet Sturm operator B_M=−d²/dy²−q_M on L²(J_M) by its ordinary H¹₀ quadratic form. The bounded real potential and finite interval give compact resolvent and a lowest Rayleigh eigenvalue λ₁(M). A zero λ₁ suffices to realize C_h=0, and gives a nodeless actual zero solution.

## 2. True small-positive-mass family has negative λ₁

At M=0 the optical coordinate is y=asinh(2τ)/2, covers the full real line, and the exact massless optical potential is
```
q_0(y)=(16/9) sech²(2y).
```
This agrees with the earlier exact Legendre zero-mode equation after y_old=2y. The whole-line quadratic form of −d²/dy²−q_0 has a negative compactly supported test function. Explicitly let h equal 1 on [−2,2], taper linearly to zero on the two adjacent intervals of length 2, and vanish outside [−4,4]. Its derivative square integral is 1, whereas ∫ q_0 |h|² dy≥(16/9)tanh4>1. Thus its quadratic form is strictly negative. This test is H¹ and can also be smoothed preserving the strict inequality.

For sufficiently small positive M the exact finite-τ background and y coordinate converge uniformly on compact intervals to their M=0 values. Since the limiting y covers every finite interval, J_M contains [−4,4] for all sufficiently small M. On that compact interval q_M converges uniformly to q_0 (invert y(τ), whose derivative is positive), so the same fixed test is negative. Consequently λ₁(M)<0 for all sufficiently small positive masses. No large-time uniform massless approximation is assumed at either massive end.

## 3. Uniform large-M averaging through the entire actual bounce and tails

Now let M→∞. Write f=x/(1+x²), so |f|≤1/2 and on positive τ
```
x'=1+cos2θ,   θ'=M+f sin2θ,
(log [A/(1+x²)])'=−2 f cos2θ.
```
For M≥2, θ is strictly increasing, with M−1/2≤θ'≤M+1/2. Over every full phase period of length π, elapsed τ is at most π/(M−1/2), and the corresponding x increment, using x'=2cos²θ, is at least π/(M+1/2). Counting periods gives x≥cτ−C/M with universal c>0, while x≤2τ and x nondecreasing. Thus for all M≥2, ∫_0^∞ f² dτ≤C, and ∫_0^τ |f| ds≤C log(2+τ), with constants independent of M. Also ∫_0^∞ |df/dτ| dτ≤1 by monotonic x and the finite variation of f(x) (from zero to maximum 1/2 and back to zero).

The exact phase identity
```
cos2θ = (sin2θ)'/(2M) − (f/M) sin2θ cos2θ
```
gives two useful uniform results. For x−τ integrate the identity and use the bound on ∫|f| to obtain |x−τ|≤C[1+log(2+τ)]/M. For the log volume ratio integrate −2f cos2θ and use integration by parts, the finite f variation and ∫ f² bound:
```
sup_(τ∈R) |log [A/(1+x²)]| ≤ C/M.
```
Negative τ follows by symmetry. In particular A/(1+x²)=1+O(1/M) uniformly through and beyond the whole bounce. Dominated convergence, using A^-1≤C/(1+τ²), gives L_M→∫_R(1+τ²)^-1 dτ=π. This rigorously derives the averaged dust interval and controls the far tails, rather than imposing a dust scale factor by hand.

The potential's oscillatory part cannot converge pointwise. Its exact expression gives q_M=4/9+(4/3)cos2θ+O(1/M) uniformly. The primitive of cos2θ in actual y is uniformly O(1/M) over the entire finite interval: it is ∫ w cos2θ dτ with w=A^-1, which is bounded and monotone on each half-line. Apply the same exact phase identity, integrate w(sin2θ)' by parts and use ∫ |w'|≤2, ∫ |w f|≤ C, w bounded. Thus for any actual optical subinterval the primitive is O(1/M). For h∈H¹₀(J_M), integration by parts against |h|² and Cauchy–Schwarz now give the uniform form estimate
```
|∫_(J_M) (q_M−4/9)|h|² dy|
   ≤ (C/M)(||h||²+||h|| ||h'||).
```
There is no phase restriction at a far endpoint; h vanishes there and the primitive is bounded. The lowest Dirichlet kinetic energy on J_M equals π²/L_M², and the form error can be bounded by (C'/M)(||h||²+||h'||²). Applying the min–max lower bound and the actual first sine trial function for the upper bound consequently gives
```
λ₁(M) → 1−4/9 = 5/9 > 0  as M→∞.
```
This is the true high-mass family, compact and globally uniform in the original background. It does not require the tensor perturbation physical frequency to be rapid or approximate the genuine zero mode by one on a finite bounce interval.

## 4. Continuity for positive masses and zero-resonance realization

Fix any finite M0>0 and a compact positive mass neighborhood. The true background energy tends to zero in each massive end, as proved from the homogeneous ODE earlier, hence x→∞. Choose a common finite T so x_M(T) is sufficiently large near M0 that |f|<M_min/2 for all subsequent τ (by monotonic x), with M_min>0 the neighborhood's lower mass bound. From then onward θ'∈[M/2,3M/2]; the phase-period argument yields x≥c(τ−T)−C with uniform constants. The finite interval before T depends continuously on M. The identical log-ratio integration identity and f-variation/f² bounds therefore give uniform A/(1+x²) upper and lower positive bounds throughout the line for M near M0, even if not close to one. Hence A^-1≤C/(1+τ²), q_M uniformly bounded and L_M continuous by dominated convergence.

Map J_M affinely to a fixed interval [0,1]. Its normalized Dirichlet form is L_M^-2 ∫|h'|²−∫ q_M(−L_M/2+L_M z)|h(z)|² dz. For any 0<z<1, the corresponding physical τ is finite and varies continuously by strict monotonicity of the continuous y map, continuity of L_M and its uniform tails. Thus q_M in the normalized coordinate converges pointwise on the interior to q_M0, and dominated convergence gives L¹ convergence. The potential form difference is bounded by its L¹ norm times ||h||_∞²≤||h'||² on this fixed interval. Together with kinetic-coefficient continuity this gives continuity of the lowest eigenvalue. Explicitly use the M0 minimizing trial for upper semicontinuity; normalized minimizing eigenfunctions for nearby M have uniformly bounded kinetic energy by the bounded potential and trial upper bound, so the form difference tends uniformly to zero on this family and gives lower semicontinuity. This avoids assuming uniform pointwise convergence at the infinitely oscillatory far endpoints.

Since the continuous λ₁(M) is strictly negative at sufficiently small positive M and strictly positive for sufficiently large M, there exists at least one M*>0 finite with λ₁(M*)=0. Its corresponding lowest Dirichlet eigenfunction h_* can be chosen strictly positive inside J_M* (replace by |h| and apply one-dimensional regular ODE uniqueness to an interior zero). It has finite first derivative up to the endpoints, nonzero at either Dirichlet endpoint: q bounded, h solves the equation, and zero value plus zero derivative would imply the identically zero solution by the integral equation. Consequently its physical decaying-tip behavior is exactly a nonzero multiple of the true left/right h^d tail, and its canonical μ=a h_* decays as |η|^-1 at both massive ends. Hence it is the actual L² zero mode of the full genuine hybrid tensor equation, C_h(M*)=0, and is nodeless.

The previous rigorous infrared and ultraviolet laws therefore apply to this **realized** source background at m*=M*/t_B:
```
β_k ∼ const·k^-1 (k→0), const≠0,
β_k=O(k^-9/4) (k→∞).
```
Both three-dimensional continuum momentum integrals ∫k²|β|²dk and ∫k³|β|²dk are finite (in/out particles and produced conformal energy, not a renormalized local stress-tensor claim). This proves existence of a genuine finite continuum infrared/ultraviolet propagation sector for the original hybrid massive tensor source. It does not claim every mass or kinetic fraction is resonant, the resonance mass is unique, or that a value not independently determined by phenomenology is preferred. The physical background remains the actual standard effective LQC trajectory, not a potential designed for scattering.

Lean checks exact polar transport, oscillatory phase/log-volume identities, massless Sturm potential and averaged spectral-gap arithmetic. Existence of the actual resonance uses the analytical ODE, uniform form averaging and Sturm min–max argument above.
