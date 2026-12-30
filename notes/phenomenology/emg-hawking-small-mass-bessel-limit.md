[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact small-mass Bessel scaling of the actual minimally coupled EMG s-wave transmission

Continue emg-hawking-uniform-small-mass-flux.md. Same primary [Belfaqih, Bojowald, Brahma, Duque, arXiv:2602.11828v1](https://arxiv.org/html/2602.11828v1), Eq. (60) metric with λ(r)=√Δ/r and χ=1, minimal scalar Eq. (43), §5.1.2 and source approximate Eq. (210), canonical thermal integral Eq. (299)/(300). The previous rigorous transfer bound already excludes the strong suppression extrapolated from the truncated formula. Here determine the **actual leading exact scattering coefficient** on every fixed positive dimensionless thermal frequency. No small-Δ approximation is made; the limiting problem is an analytically derived Bessel evolution on the transition length √(bD), not a Taylor expansion at fixed mass. Here b=2M, D=√Δ, and we send b→0 at fixed D within the specified effective static model, with z=bω>0 fixed. This formal limit is not claimed to be quantitatively applicable to microscopic black holes or to a separately energy-conserving emission cutoff.

## 1. Exact rescaled radial equation

As before f=1−b/r, h=1+D² f/r², g=f√h, dr/ds=g in physical tortoise s. Minimal l=0 scalar u=rφ satisfies u_ss+(ω²−r_ss/r)u=0, and q_s^area=r_s/r gives r_ss/r=(q_s^area)' +(q_s^area)². Normalize the solution by unit amplitude of the horizon ingoing wave u∼exp(−iωs) as s→−∞; asymptotic wave coefficients at infinity are A_in,A_out with |A_in|²−|A_out|²=1 and Γ_0=1/|A_in|².

Define
    ε=b/D, L=√(bD), y=r/L, t=s/b, z=bω .
Then the horizon is y_H=√ε, exact velocity
    G_ε(y)=dy/dt=√ε g=f √(ε+f/y²), f=1−√ε/y .
Let
    F_ε(y)=√ε u/y=bφ,
    P_ε(y)=y² ∂_t F_ε=y² G_ε ∂_y F_ε .
The original covariant radial equation becomes exactly
    (y² G_ε F_ε,y)'=−z² y²/G_ε F_ε,
    F_ε,y = a_ε(y) P_ε, P_ε,y = −z² b_ε(y) F_ε,
    a_ε(y)=1/(y² G_ε), b_ε(y)=y²/G_ε .
(Here a_ε,b_ε are coefficient names, not the mass b.) On each fixed y>0, G_ε→1/y, a_ε→1/y, b_ε→y³. This by itself does not select the solution at the singular end y=0; the horizon normalization and near-horizon matching must be analyzed with uniform bounds.

## 2. Horizon entrance and Volterra limit at fixed transition radius

In dimensionless t the exact first-order factorization is
    v=[u_t−(G_ε/y)u]/(i z),
    u_t=(G_ε/y)u+i z v, v_t=i z u−(G_ε/y)v .
The free evolution is unitary on the (u,v) norm. The integral of the perturbing coefficient G_ε/y in t from the horizon to any y>√ε is ln(y/√ε). Take the moving entrance
    δ=√ε, y0=√ε(1+δ).
Gronwall in the free interaction picture proves the exact incoming vector differs from its free unit plane wave at y0 by O(δ), uniformly for positive z in compact bands (in fact the coefficient integral itself has no z dependence). There exists a harmless unit complex phase, chosen independently for each ε,z, such that
    F_ε(y0)=1+O(δ), P_ε(y0)=O(z ε).
The second relation is exact from P_ε=i z √ε y v, and |v(y0)| bounded. Taking this phase does not affect physical transmission probabilities. Thus the limiting normalized F boundary data are finite, rather than a logarithmic singular mode.

Integrate the two regular first-order equations:
    F_ε(y)=F_ε(y0)+P_ε(y0)∫_(y0)^y a_ε(s) ds
            −z²∫_(y0)^y b_ε(u) [∫_u^y a_ε(s) ds] F_ε(u) du.
Fix any Y>0. We now give explicit uniform controls of the singular lower region and show this Volterra equation converges, rather than assuming one may exchange the horizon and small-mass limits. From G_ε≥f^(3/2)/y, for y≥2√ε, f≥1/2, so
    a_ε(y)≤2^(3/2)/y, b_ε(y)≤2^(3/2)y³ .
In the narrow inner region y∈[y0,2√ε] put x=y/√ε, so f=(x−1)/x. Since x∈[1+δ,2], direct integration bounds
    ∫_(y0)^(2√ε) a_ε≤C δ^(-1/2),
    ∫_(y0)^(2√ε) b_ε≤C ε² δ^(-1/2)
with numeric C independent of ε. Consequently the term P_ε(y0)∫_(y0)^y a_ε is uniformly
    O_z[ε(δ^(-1/2)+ln(Y/√ε))]→0.
The portion of the Volterra kernel integrated over u∈[y0,2√ε] has L¹ norm bounded by
    C_Y ε² δ^(-1/2) [δ^(-1/2)+ln(Y/√ε)]→0
because δ=√ε. For u≥2√ε and y≤Y, its kernel is dominated by C u³ ln(Y/u), integrable down to zero. Extend the kernel by zero for missing entrance data u<y0. It converges at every 0<u≤y≤Y to u³ ln(y/u), and in the operator bound sup_y≤Y∫_0^y |K_ε(y,u)−u³ ln(y/u)| du. Indeed the just-estimated inner part tends to zero, the bound C u³ ln(Y/u) controls the remaining small-u tails uniformly, and for u≥η>0 convergence of a_ε,b_ε is uniform on [η,Y].

The total bounds on m_ε(u)=b_ε(u)∫_u^Y a_ε(s)ds have uniformly finite integrals. Gronwall applied to the Volterra inequality gives sup|F_ε| bounded, uniformly in ε on [y0,Y] and on compact z bands. Apply the same inequality to the difference from the unique continuous solution of the limiting integral equation, using the uniform coefficient convergence just proved. This yields uniform convergence on [y0,Y] to the continuous limiting solution
    F_0(y)=1−z²∫_0^y u³ ln(y/u) F_0(u) du .
The limiting differential equation is (y F_0')'+z² y³ F_0=0 with F_0(0)=1 and no logarithmic term. Substitute X=z y²/2; this is the ordinary Bessel equation X² J''+X J'+X² J=0. Its unique bounded solution with J(0)=1 is J_0(X). Directly differentiating the displayed integral equation yields the same conclusion. Thus
    F_ε(y)→J_0(z y²/2) .
The second integral equation P_ε=P_ε(y0)−z²∫_(y0)^y b_ε F_ε and the same dominated bounds give P convergence, so F_ε,y also converges on every closed interval away from zero. All convergence statements are uniform for z in fixed compact subsets of (0,∞); the estimates above use only a uniform upper bound for z.

## 3. Exact scattering normalization at infinity

It remains to justify that the Bessel asymptotic really determines the true asymptotic scattering coefficient, rather than an extrapolation of the transition-radius limit to a different exterior regime. Let U_ε=√ε u=y F_ε. At any fixed y=Y>0 the preceding result and G_ε→1/y give
    U_ε(Y)→Y J_0(zY²/2),
    U_ε,t(Y)=G_ε(F_ε+y F_ε,y)→Y^-1 J_0(zY²/2)−zY J_1(zY²/2).
The limiting values are real with the chosen phase. We compare the magnitudes of the free ingoing/outgoing coefficients at this point with the true ones at infinity. As in the previous note use the exact ordinary oscillator pair (u,u_s/(iω))=(u,u_t/(iz)). Its free-wave interaction-picture coefficient norm is |V_0|/(2ω). For r≥R=L Y with Y≥1, the global derivative estimate |g_r|≤(b+D)/r²+3Db/(2r³) yields
    (2ω)^-1∫_R^∞ |g_r|/r dr ≤ (1+ε)/(4zY²)+√ε/(4zY³)
                             ≤3/(4zY²)
for ε≤1. The interaction propagator from R to infinity differs from the identity in norm by at most exp[3/(4zY²)]−1 (integral equation and Gronwall). This is uniformly O(Y^-2) as Y→∞, also on any compact positive z band. Unit-modulus free phases and the exact constant unitary change to left/right plane-wave quadratures do not change coefficient magnitudes. In particular the error in comparing either scaled incoming coefficient |√ε A_in| at infinity with the corresponding local scaled coefficient at Y is O(Y^-2) times the norm of the local scaled oscillator vector. This vector stays bounded for fixed Y as ε→0 and its limiting Bessel vector is uniformly bounded for all sufficiently large Y.

The asymptotic Bessel identities [DLMF 10.17](https://dlmf.nist.gov/10.17) give, with θ=zY²/2−π/4,
    Y J_0(zY²/2) = 2/(√(πz)) cosθ+O_z(Y^-2),
    Y^-1 J_0(zY²/2)−zY J_1(zY²/2)
       = −2√(z/π) sinθ+O_z(Y^-2).
Thus the limiting magnitudes of the local free incoming and outgoing amplitudes each approach
    (1/2) √[U_0²+(U_0,t/z)²] → 1/√(π z).
No assumption about a particular oscillation phase is made. First take ε→0 with fixed Y to use the exact finite-radius Volterra convergence, then Y→∞ using the above outer error estimate, which is uniform in ε. It follows that
    √ε |A_in| → 1/√(π z),  √ε |A_out| → 1/√(π z).
The equality of leading moduli is consistent with the exact flux relation |A_in|²−|A_out|²=1; the small difference that determines net transmitted flux is fixed before taking the limit by the normalized horizon mode. Therefore the exact physical absorption probability is
    **Γ_0(ω;b,D) = π (bω) (b/D) [1+o(1)]**
as b/D→0 at fixed bω=z>0 (uniform on compact positive z bands). This is the leading exact coefficient, not only an exponent or lower bound. It connects the horizon-normalized wave to the intermediate radial scale √(bD) and to true scattering at infinity. Note that limits of fixed mass ω→0 and of fixed dimensionless thermal frequency with b→0 need not commute; no contradiction with the source's fixed-mass universal area limit.

## 4. Consequence for the original mathematical thermal extrapolation

The prior note proved divergence of the exact canonical thermal luminosity from a nonperturbative positive bound. The stronger leading result gives a quantitative asymptotic integrated lower coefficient by Fatou's lemma. Use the correct probability formula
    L_0=(2π b²)^(-1) ∫_0^∞ Γ_0(z/b;b,D) z/[exp(4πz)−1] dz .
For every fixed z>0, Γ_0/ε→π z; all terms are nonnegative. Consequently
    liminf_(b→0) b D L_0
       ≥ (1/(2π))∫_0^∞ π z²/[exp(4πz)−1] dz
       = ζ(3)/(64 π³)>0 .
The last integral follows by expansion in exp(−4π n z) and monotone integration. This is a lower coefficient only for the full integrated luminosity; we did not prove uniform integrable domination near z=0 or arbitrarily high z, so we do not claim equality of the total-flux asymptotic. The source's already probabilistic T_0 notation is ambiguous when squared in Eq. (300); if squared literally the corresponding exact integral also satisfies
    liminf_(b→0) D² L_literal ≥ (π/2)∫_0^∞ z³/[exp(4πz)−1] dz
                              = π/7680>0 .
The mathematical extrapolation of source Eq. (210) instead predicts Γ_trunc=O(ε^8) at every fixed z and vanishing integrated luminosity, as explained in the previous note. This new exact asymptotic identifies the actual leading scattering law behind the mismatch. It does not assert a particular quantum-gravitational late-time endpoint. In particular the canonical thermal integral permits energies larger than the mass when extrapolated to tiny b, whereas a separately imposed energy-conserving microcanonical cutoff is a different prescription and not covered by this result.

## Proof status

EMGHawkingSmallMassBessel.lean checks the exact finite scale/chain-rule/polarization algebra and Bessel equation reduction. The phase-adjusted entrance, dominated Volterra convergence, exact far-tail transfer control, Bessel analytic asymptotics and integrated Fatou coefficient are analytical proof components. The original effective static metric and original minimal wave equation are used throughout. No finite numerical fit or large workspace build.
