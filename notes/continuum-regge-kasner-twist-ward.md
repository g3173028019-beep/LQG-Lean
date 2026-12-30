[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Is the compact twist period exactly conserved by the finite nonlinear Regge evolution?

No for the natural variational charge: its leading drift is strictly positive on the original curved all-edge Kasner tower. There is nevertheless a local, entirely geometric improvement which makes its *variation* fourth-order small on equal refinements without changing the equations. This distinguishes a genuine conserved continuum twist period from a claim of an exact Maxwell gauge charge on a discrete marked reduction. The observation uses multiple nonlinear stationary slabs, not evaluation of a prescribed continuum history.

## An exact geometric Ward law

In the harmonic mixed-circle marking of continuum-regge-kasner-twist-period.md the continuum flux is Q=2Z(Y X'−X Y'). Use the original Lorentzian Regge slab action in the boundary convention of continuum-kasner-action.md: after the explicitly known endpoint area–boost subtraction it is EXACTLY h L_s(qbar,v), q=(X,Y,Z), s=1/n², v=(q₊−q₋)/h. With the original fixed-metric boundary convention the same charge is reconstructed by applying this known endpoint shift; the statement concerns this specified canonical readout. Let p₊=L_v+h L_q/2, p₋=L_v−h L_q/2. Actual internal stationarity identifies the adjoining endpoint momenta on the positive-lapse branch. Set
    C_j=2[X_j p_x^j−Y_j p_y^j],
    D=X∂_X−Y∂_Y+v_x∂_{v_x}−v_y∂_{v_y}.
Then identically on every geometric slab
    C_{j+1}−C_j=2h D L_s(qbar,v).
This is the discrete variational response to an area-preserving transverse marking change, before passing to any limit. It follows by multiplying the two exact momenta by qbar±hv/2. Neither conservation of C nor a spatial Lie algebra of the triangulation was assumed. At s=0, L₀=−Σ_cyc q_i v_j v_k and D L₀=0 identically even at nonzero discrete h; the continuum C is exactly the previously measured period. The leading breaking is genuinely from the finite spatial regulator, not just from temporal quadrature of that period.

The true angular area-plus-boost expression in the causal chamber has
    L_s=−Σ q_i v_j v_k [1+s (v_j²+v_k²)/12]+O(s²),
with uniform differentiated remainder on the regular tube. Put t_x=1,t_y=−1,t_z=0. Each q_i v_j v_k has D-degree zero, hence
    2 D L_s=−(s/3) Σ q_i v_j v_k (t_j v_j²+t_k v_k²)+O(s²).
For the calibrated nonflat unit period branch X=T^(−1/3),Y=Z=T^(2/3), the coefficient becomes
    f(T)=(8/243) T^(−5/3) + (4/243) T^(−11/3) >0 .
Consequently, for n large every actual finite interior slab on a fixed compact positive-time interval has positive C drift, although its continuum twist period is −2. The statement is about a specified canonical estimator; replacing it ad hoc by an endpoint-only geometric secant is not an exact finite Noether derivation.

## A measured fourth-order improved period

Let Φ(t)=(4/81)t^(−2/3)+(1/162)t^(−8/3). It satisfies Φ' = −f. The already proved original-edge phase and midpoint chord-velocity accuracy O(s+h₀²), smooth midpoint quadrature and the exact Ward relation give, uniformly at all actual levels in the interval,
   C_j−C₀ = s[Φ(T₀)−Φ(T_j)]+ O(s²+s h₀²).
The error is not multiplied by the number of slabs: each source error carries its own factor h and the physical duration is fixed. The matched initial constraint must be imposed; frozen incorrect lapse histories need not obey the identity with matched momenta. With T₀=1 and levels ending at T→1.3 the accumulated drift times n² tends to 0.01103068532834545..., independently of the limiting step-to-cell ratio on regular smaller and smaller clocks. On the original computed branch Y_j/X_j=T_j+O(s+h₀²). Thus the endpoint-only combination
    C_j^imp = C_j + s Φ(Y_j/X_j)
has variation O(n⁻⁴+n⁻² h₀²), in particular O(n⁻⁴) for h₀=O(1/n). This corrects relative conservation on its calibrated Kasner family; it does not assert absolute fourth-order equality to −2 unless the initial readout is correspondingly calibrated. It is not an exact charge on general LQG states or a new source in smooth Einstein gravity.

ReggeKasnerTwistWard checks the discrete midpoint identity and the two explicit source and primitive coefficients. The attached algebra script differentiates the original leading geometric L_s correction and finds the positive source independently. Analytic inputs are the original causal-branch action, endpoint matching and regular refined-background estimates.
