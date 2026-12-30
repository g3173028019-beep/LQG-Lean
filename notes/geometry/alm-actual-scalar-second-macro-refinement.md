[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual original positive scalar-clock refinement matches two material Gram observables through second macroscopic proper-time order

The preceding multi-ray compensated-loop construction repaired the actual finite-proper-time scalar/dust mesoscopic shape Weyl law separately, and matched the initial leading macro shape derivatives. We now give a constructive refinement in the scalar model matching two genuine physical grouped Gram observables ALSO at second order in their real macroscopic proper time, retaining the full evolving internal magnetic directions. This is not merely differentiating the restricted static-decoration energy: second derivatives include the actual internal net-flux motion. We prove existence by an explicit exact real interval-contraction certificate for a small three-parameter system, with positive admissible physical macro loop shares. All original outer-area/volume/positive physical norm and absolute scalar/dust material charge preparation and the earlier chosen scalar-clock mesoscopic match remain exact or controlled as stated in their respective limits. The two matched macro Gram observables are not asserted to specify the entire varying-ray-length second metric jet.

## 1. True component dynamics, no frozen internal ansatz

Use the actual original fixed-beta scalar material-time positive-root source and rigid graph compensated multi-ray refinement of the preceding packet. At macro scale use the actual initial four outward Kuhn fluxes f1=(1,0,0), f2=(-1,1,0), f3=(0,-1,1), f4=(0,0,-1) with lengths w1=w4=1,w2=w3=√2, and same true AL volume v∝sqrt|Q|. For each ray i the true external and positive internal components initially have the same direction n_i=f_i/w_i and the same local eligible-ray configuration. Their true direction equations are identical, so if aligned initially they stay aligned under the regular macro ODE; combine them as a positive macro direction with length l_i^+=w_i(t_i+1)/2. The genuine negative internal direction is −n_i with length l_i^−=w_i(t_i−1)/2. Both remain individual actual physical spin magnitudes, with the negative direction FREE to evolve. This reduction of the classical macro variables does not change the Hilbert state or replace the true min-CG coupled quantum vector (the actual high-spin moment proof already applies to that exact coupled state). On each ray the initial grouped sum is f_i, even when t_i>1.

Index the eight actual macro directions by α=(i,σ), σ=±, with unit vectors n_α and fixed positive lengths l_α. Every true eligible pair is i≠j; no within-ray interaction is inserted. Ignoring the same positive universal actual source factor c and scalar proper-time factor s/ħ (common to parent and daughter), the true scalar calibrated material proper macro rate is
    dn_α/dτ = v^(-1) Σ_(β,ray β≠ray α) l_β ell'(d_αβ) n_β×n_α,
    ell(d)=sqrt(1−d²)(arccos d−π/3),   d_αβ=n_α·n_β.
This is EXACTLY the actual positive-root classical scalar source force after the true rest-lapse calibration: the conserved scalar charge p=√(2s b) cancels the root derivative with dφ/dτ=p/v. The actual local smooth macro ODE retained all different-ray internal/external pairs. One may normalize v=1 initially at this Kuhn shape and set the shared positive physical force units to one for computing derivative comparisons; a common multiplicative rate cancels in first and second derivative matching.

Let G_i(τ)=Σ_(α in ray i) l_α n_α(τ) denote the true grouped ray normalized flux. Our two measured material Gram variables are X_g=G1·G2,Y_g=G1·G3 (do not confuse with the internal parameter X below). Initially their chart values are −1,0. Initially all individual directions on a ray are aligned/opposed; every direction velocity is perpendicular to its own direction, hence d|G_i|²/dτ=0 at this section, even though grouped ray lengths are NOT fixed at later times. True closure is preserved by rotational invariance. The true initial determinant D=|G1·(G2×G3)|² has partial derivatives D_x=2,D_y=0 in the fixed-initial-face shape chart, so true v_dot/v = X_g_dot/2 at this initial section. This use of fixed lengths is legitimate at FIRST derivative only; the second derivatives below use genuinely evolving G_i, not the restricted chart constraint imposed at later times.

For every eligible pair the exact derivatives used are
    ell'(d)=−d(arccos d−π/3)/sqrt(1−d²)−1,
    ell''(d)=−(arccos d−π/3)/(1−d²)^(3/2)+d/(1−d²).
Put U_α=Σ l_β ell'(d) n_β×n_α at the initial v=1. Then genuine initial n'_α=U_α, and
    n''_α=Σ l_β [ell''(d)(U_α·n_β+n_α·U_β)(n_β×n_α)
               +ell'(d)(U_β×n_α+n_β×U_α)] − (X_g'/2) U_α.
All signs come from the same original magnetic cross force; this retains the actual initial internal relative directions' velocities as independent dynamical terms. Form G_i',G_i'' by length-weighted sums and then genuine
    X_g''=G1''·G2+2G1'·G2'+G1·G2'',
    Y_g''=G1''·G3+2G1'·G3'+G1·G3''.
This is the actual second proper-time derivative at the initial section of the original full macro ODE. It is not the second derivative of the restricted b_dec evaluated while holding internal directions fixed.

## 2. Exact finite force polynomials and the positive scalar matching equations

At the reference all eligible signed direction cosines are ±1/√2,±1/2,0, with angles rational multiples of π. The finite contraction above is thus exact algebra over Q(π,√2,√3) with t1,...,t4. The reproducible symbolic script alm_scalar_second_macro_refinement_certificate.py implements these original vector operations directly, evaluates the exact trigonometric constants and expands the two polynomials. It uses no approximate fit or oscillator simulation. The resulting first derivatives are
    X_g' = −π√3(t2 t3+1)/18,
    Y_g' = −π[3t1t2−√3 t2t3+3t3t4−√3+9]/18,
consistent with the previous actual scalar Hamiltonian gradient and symplectic shape normalization. Let P_x=−648 X_g''/π and P_y=−648 Y_g''/π. The full exact expanded second-polynomial expressions are appended below for reproducibility.

For the actual coarse/eight congruent child physical subdivision, write child internal factors t and parent factors T. Previous physical positive scalar calibration requires energy B(T)=4B(t) and grouped first jet (V_T+1)=2(V_t+1), X_T+3=2(X_t+3) where V=t2t3,X=t1t2+t3t4 and
    B=3+√3+X+√3 V+√2(t1t3+t2t4)+t1t4.
This matches actual absolute leading V,E,P, the genuine scalar-clock finite material-proper-time mesoscopic grouped shape Weyl law, and leading macro first derivatives. The actual normalized proper duration of a half-linear-scale child is twice the parent's, so two actual grouped macro observables match additionally at second order precisely if X_g''(T)=4 X_g''(t), Y_g''(T)=4 Y_g''(t). There is no additional ad hoc clock retiming.

We choose all children the SAME fixed-ratio genuine decoration
    t=(21/20, 99/80, 121/100, d)
and unknown d>1. Set V=15979/4000, X=4479/800+121d/50; these are exactly 2V_t+1, 2X_t+3. Define the real parent factors
    T=(x/r, r, V/r, (X−x)r/V).
This makes both first-gradient equations exact for any admissible r,x,d. It remains to solve the actual energy and second-derivative equations. Let
    F0(d,r,x)=r²[B(T)−4B(t)],
    F1(d,r,x)=r² (648/π)[X_g''(T)−4X_g''(t)],
    F2(d,r,x)=r² (648/π)[Y_g''(T)−4Y_g''(t)].
The multiplying r² is positive when r>0 and clears all denominators introduced by T; these are exact real polynomials of degree at most five, with respectively 9,11,11 monomials. Their coefficients are given in the Lean interval certificate and obtained by the exact symbolic contraction above. No numerical fit of the physical equations occurs.

## 3. Verified existence in a strictly positive physical parameter box

An approximate midpoint only locates a candidate, not the proof. Choose rational center
    z0=(13.83852403, 3.66320231, 7.74298236),   radius R=1/100000
in (d,r,x) infinity norm. Define rational preconditioner matrix M by the exact decimal entries
    [−0.065683791977, 0.000284412290, −0.000295399191]
    [ 0.003200427282,−0.000009082673,  0.000011362337]
    [−0.007209968604,−0.000004916324,−0.000092049075].
These are simply rational constants in the proof, not assumptions about the true inverse. The exact rational interval evaluator in the supplied Lean module encloses sqrt2, sqrt3 and π in 31-decimal-width rational intervals, with √6=√2√3. The square-root intervals are verified by exact squaring; the π interval by the alternating arctangent series with 30 terms and the elementary Machin identity π=16 arctan(1/5)−4 arctan(1/239). The positive first omitted term bounds each alternating series error; the identity follows from tangent addition with the angles in their positive principal ranges. The exact arithmetic bounds are checked in Lean. Interval monomials, analytic polynomial derivatives, and matrix products with the rational M then give
    ||M F(z0)||_∞ < 1/100000000,
    sup_(z∈box) ||I_3 − M DF(z)||_∞ < 1/100.
These are conservative rigorous bounds (the independent exact rational Python evaluator gives about 4.073e−9 and 0.006125 respectively), not floating point tolerance evidence. Lean computes the finite closed rational predicates with native evaluation; the mathematical real interval enclosure follows by elementary interval addition and multiplication and each polynomial's exact monomial derivative. Real existence follows by the usual contraction theorem: g(z)=z−M F(z) is uniformly 1/100-Lipschitz on the closed convex box by the mean value integral and maps it strictly into itself, since 10^-8+R/100<R. It has a unique real fixed point there. Also I−M DF has norm <1 there, so M DF invertible; the square matrix M is invertible. Hence the fixed point has F=0, not just M F=0. This gives rigorous existence of the actual simultaneous energy/selected second-jet tuning, independently of any approximate root search.

Every t_i,T_i is strictly greater than one throughout the certificate box: d>13.83, r>3.66, T1=x/r>7.74/3.67>2, T3=V/r>3.99/3.67>1, and T4=(X−x)r/V>28 by elementary positive bounds. Thus all actual internal macro spins are positive finite ratios a_i=(t_i−1)w_i/2 and similarly parent. Approximate values at the enclosed root are daughter (1.05,1.2375,1.21,13.8385240) and parent (2.11372,3.66320,1.09051,28.74349). These decimals merely describe the genuine positive factors; existence is the exact certificate. Fixed finite positive ratios guarantee all the same actual min-CG tail and regular angle conditions used in the previous original high-spin physical comparison. Real ratios are implemented by true integer sequences with arbitrarily small normalized rounding and regular closure adjustment as established before.

## 4. Actual physical meaning and rigorous scope

Use the genuine product multiple compensated-loop min/max-CG and Haar isometries from the preceding ALM positive refinement packet. On each cell, all genuine grouped geometry and its true positive Hilbert norm are exactly inherited initially; no additional Hamiltonian term is introduced, and all distinct-ray actual pairs giving the force above are retained. Apply the actual simultaneous maximum-spin parallel fine construction and original graph-changing norm/positive band comparisons with fixed finite positive macro ratios. The actual full signed positive-root scalar source then has the genuine macro force stated above on some fixed nonzero regular normalized interval, with true original lapse calibrated proper-time comparison. The actual physical grouped Gram expectations (or bounded regular smooth readouts of them) converge to these classical trajectories; gauge invariance follows because they are pair dot products, not absolute vector measurements at a singled gauge frame.

The parent and all eight actual daughters have B_p=4B_f, so leading original absolute preparation V,E,P and positive bands match as before. For the selected scalar clock the original same initial grouped mesoscopic Gaussian/phase and first drift conditions hold, thus the entire previously controlled finite physical-proper-time grouped mesoscopic Weyl law matches. For the new leading macroscopic comparison (fixed parent normalized τ, daughter normalized 2τ) the two true Gram functions X_g,Y_g now have equal value, first derivative and second derivative at the common material section. Their genuine differences are O(τ³) locally by regular smooth macro ODE, compared with the earlier first-jet O(τ²) statement. Grouped ray magnitudes can vary by internal motion beyond first order; no claim is made that all of those second derivatives match or that these two Gram components alone identify the full later metric. Nor does this define a common two-clock parent, solve the full nonlinear macro refinement trajectory, or establish Einstein evolution. It is a strictly positive repair for two genuine material shape readouts at higher original dynamical order, not a paper-error investigation or an artificial adjustment of source coefficients.

**Verification.** ALMActualScalarSecondMacroRefinement.lean checks the exact finite polynomial interval arithmetic, Machin/square-root rational constant bounds and rigorous contraction inequalities via exact rational native evaluation. The vector-polynomial derivation is reproducible in the accompanying exact SymPy/rational script; the real Banach fixed-point proof, physical Hilbert isometries and actual full source transfer are analytic arguments above.

### Exact reference second-derivative polynomials

Here all t variables are actual positive internal ratio factors. The original common force units have been set to one.

P_x = 36*pi*t1**2*t2**2 - 18*pi*t1**2 - 12*sqrt(3)*pi*t1*t2**2*t3 - 8*sqrt(3)*pi*t1*t2 - 36*t1*t2 + 3*sqrt(6)*pi*t1*t2 - 27*sqrt(2)*pi*t1*t3 - 18*pi*t1*t3 + 4*sqrt(3)*pi*t1*t3 + 3*sqrt(6)*pi*t1*t3 - 54*pi*t1*t4 - 18*sqrt(2)*pi*t1*t4 + 3*pi*t2**2*t3**2 - 12*pi*t2**2 - 24*sqrt(3)*pi*t2*t3 - 18*sqrt(2)*pi*t2*t3 - 6*pi*t2*t3 - 27*sqrt(2)*pi*t2*t4 - 18*pi*t2*t4 - 8*sqrt(3)*pi*t2*t4 + 3*sqrt(6)*pi*t2*t4 - 12*pi*t3**2 - 8*sqrt(3)*pi*t3*t4 - 36*t3*t4 + 3*sqrt(6)*pi*t3*t4 - 24*sqrt(3)*pi - 108 - 3*pi

P_y = 18*pi*t1**2 + 15*sqrt(3)*pi*t1*t2**2*t3 + 36*t1*t2 + 17*sqrt(3)*pi*t1*t2 + 2*sqrt(3)*pi*t1*t3 + 18*pi*t1*t3 + 54*pi*t1*t4 - 3*pi*t2**2*t3**2 - 24*pi*t2**2 + 3*sqrt(3)*pi*t2*t3**2*t4 + 6*pi*t2*t3 + 72*sqrt(3)*t2*t3 + 51*sqrt(3)*pi*t2*t3 + 18*pi*t2*t4 + 14*sqrt(3)*pi*t2*t4 + 12*pi*t3**2 + 36*t3*t4 + 17*sqrt(3)*pi*t3*t4 + 3*pi + 108 + 72*sqrt(3) + 51*sqrt(3)*pi
