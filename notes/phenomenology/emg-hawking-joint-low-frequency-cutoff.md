[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact joint low-frequency/small-mass limit of minimal EMG scattering and a conditional energy cutoff

Continue emg-hawking-uniform-small-mass-flux.md and emg-hawking-small-mass-bessel-limit.md, with the original covariant EMG decreasing-holonomy vacuum metric and exact minimally coupled scalar of [Belfaqih et al., arXiv:2602.11828v1](https://arxiv.org/html/2602.11828v1), Eq. (60), (43). The uncut canonical thermal integral Eq. (300) has the previously established exact fixed-z=bω law Γ_0∼π z b/D (D=√Δ,b=2M) and diverging formal luminosity at small mass, in contrast to their truncated greybody extrapolation. The canonical integral does not restrict emitted frequencies by the background mass; a true energy-conserving prescription is a separate physical question. To clarify precisely the role of this difference, derive the exact **joint** low-frequency/small-mass area limit when ωD→0 simultaneously with b/D→0, with no relation between these rates. It is the relevant spectral regime if one were to impose a hard cutoff ω≤M. Compute the effect of that cutoff alone below; do not identify a sharply truncated canonical Bose factor with a derived microcanonical density matrix or the physical quantum endpoint.

## 1. Original exact s-wave radial system on the area-gap scale

Set ε=b/D and x=r/D (horizon x=ε), t=s/D in exact tortoise coordinate s, w=ωD. The radial velocity is
    dx/dt=g_ε(x)=f√(1+f/x²), f=1−ε/x .
Let u=rφ be the exact minimally coupled s-wave variable normalized by unit ingoing horizon plane-wave amplitude. Define the dimensionless scalar and derivative
    F=ε u/x=bφ, P=x² ∂_t F=x² g_ε ∂_x F.
The exact equations are
    F_x=a_ε P, P_x=−w² b_ε F,
    a_ε=1/(x² g_ε), b_ε=x²/g_ε.
The pair v=(u_t−g_ε u/x)/(iw) obeys the inner factorized first-order system of the preceding notes with anti-Hermitian free part and radial coefficient g_ε/x. The exact integral of that coefficient in t from the horizon is ln(x/ε). Set δ=√ε, x0=ε(1+δ). As shown for the Bessel scaling, free interaction-picture evolution to x0 has norm deviation O(δ). With a harmless overall phase,
    F(x0)=1+O(δ), P(x0)=O(w ε²),
since the exact derivative is P=iw ε x v. These estimates are uniform for 0<w≤1. They make no assumption that w is large compared with ε, and are valid arbitrarily close to zero frequency as long as it is positive so the plane-wave pair is defined.

Integrate the equations exactly as
    F(x)=F(x0)+P(x0) ∫_(x0)^x a_ε(s)ds
           −w² ∫_(x0)^x b_ε(u) [∫_u^x a_ε(s)ds] F(u)du .
Choose the moving match radius X=w^(-3/4), rather than taking the small-w limit at finite mass and later exchanging it with b→0. We prove all estimates uniform for ε,w sufficiently small independently.

## 2. Uniform control from the moving horizon to the large match radius

In the inner narrow interval x0≤x≤2ε, use g_ε≥f^(3/2)/x as before, put x=ε X_in and f=(X_in−1)/X_in. Direct integration shows
    ∫_(x0)^(2ε) a_ε≤C δ^(-1/2),
    ∫_(x0)^(2ε) b_ε≤C ε⁴ δ^(-1/2).
For 2ε≤x≤1, f≥1/2 and the same bound gives a_ε≤C/x, b_ε≤C x³. For x≥1, g_ε≥f≥1/2, hence a_ε≤2/x², b_ε≤2x². In particular
    ∫_(x0)^X a_ε≤C [δ^(-1/2)+|ln ε|+1].
The effect of its entrance derivative is uniformly small: P(x0) times the above ≤C w ε² [ε^(-1/4)+|ln ε|+1]→0 jointly.

For the Volterra kernel integrated up to any x≤X, write m_ε(u)=b_ε(u)∫_u^X a_ε(s) ds. The integral of m_ε over x0≤u≤2ε is at most C ε⁴ δ^(-1/2)[δ^(-1/2)+|ln ε|+1]→0. Over 2ε≤u≤1 it is bounded by ∫_0^1 C u³(1+|ln u|)du. Over 1≤u≤X it is bounded by ∫_1^X C u du≤C X². Consequently
    w² sup_(x≤X)∫_(x0)^x b_ε(u)∫_u^x a_ε(s)ds du
      ≤C w²(1+X²+o_ε(1))=O(w^(1/2))→0.
The integral equation now directly gives uniform sup_{x0≤x≤X}|F|≤2 for sufficiently small ε,w (move the small kernel term to the other side), and
    sup |F−1|=O(δ+w^(1/2)+w ε²[δ^(-1/2)+|ln ε|+1])→0.
This is an elementary uniform matching estimate, not an unproved use of the fixed-mass zero-mode solution.

For the derivative at X, integrate P_x:
    |P(X)|≤C(w ε²+w² X³),
using the same exact bounds on b_ε and bounded F. Since g_ε(X)≥1/2,
    |X F_x(X)|≤C(w ε²/X+w² X²)→0,
and g_ε(X)→1 uniformly in the joint limit. For the scaled field U=ε u=xF, the local values at X therefore obey
    w U(X)=w X F(X)→0,
    ∂_t U(X)=g_ε(X)[F(X)+X F_x(X)]→1.

## 3. Match to the actual plane waves at infinity with a uniform tail estimate

The exact ordinary oscillator transfer of the original u beyond r=D X is controlled by the integrated real potential as in the prior notes. In dimensionless variables the derivative bound is
    |g_ε'(x)|≤(1+ε)/x²+3ε/(2x³).
The norm integral for the free-wave interaction picture from x=X to∞ is bounded by
    (2w)^−1∫_X^∞ |g_ε'(x)|/x dx
    ≤(1+ε)/(4w X²)+ε/(4w X³)=O(w^(1/2)).
Thus the actual interaction propagator differs from the identity by O(w^1/2), uniformly in ε≤1. Use normalized wave quadratures (u,u_t/(iw)); in scaled units (ε w u, ε u_t/i) they are locally bounded and converge to (0,−i). The incoming and outgoing plane-wave coefficient magnitudes at X (ignoring arbitrary free phases) are half the absolute value of the corresponding sum/difference of these quadratures. They both approach 1/2 in these scaled units, and the tail bound transfers this limit to infinity. Therefore
    ε w |A_in|→1/2, ε w |A_out|→1/2 ,
uniformly as ε→0 and w→0 jointly. Conservation of the exact wave flux from the unit horizon-mode normalization gives
    **Γ_0 = 4 ε² w² [1+o(1)] = 4 b²ω² [1+o(1)]** .
The error is uniform in the two independent shrinking parameters by the explicit preceding estimates. This is the familiar absorption-area leading law, but here proved in the *noncompact double limit* in which the ratio Δ/M² grows without bound. It does not follow merely by Taylor expanding the original source's low-frequency matched formula at fixed M. Along fixed z=bω>0, w=z/ε→∞, and the separate earlier exact Bessel limit gives Γ_0∼π z ε instead. The two regimes have different leading scattering laws; no contradiction.

## 4. Effect of an explicitly specified hard energy cutoff

For comparison only, define the source's canonical thermal Planck integrand but impose a hard upper emission frequency M=b/2:
    L_cut(b,D)=(2π)^−1 ∫_0^(b/2) Γ_0(ω;b,D) ω/[exp(4πbω)−1] dω.
Hold D fixed. On this shrinking interval w=ωD≤bD/2→0 and ε=b/D→0; the derived area-limit relative error is uniform for every positive ω in the interval. The Planck denominator has uniform leading 4π bω. Hence
    L_cut ∼ (b/(2π²)) ∫_0^(b/2) ω² dω
          = b⁴/(48π²) = M⁴/(3π²).
This formal hard-cutoff thermal luminosity tends to zero at zero mass, not at a finite positive remnant. If one further assumes its quasi-static mass-loss ODE dM/dt=−L_cut, the small-mass law gives M(t)∼(π²/t)^(1/3) asymptotically and the endpoint at zero would take infinite time. For every fixed positive M the integration domain contains a positive frequency band with positive exact transmission, hence no finite nonzero mass equilibrium of this specified ODE. In contrast the source's uncut canonical thermal integral yields the previous exact diverging lower bound in the small-mass extrapolation. The difference is the thermal high-frequency region being disallowed, not the stronger-than-linear exact greybody suppression claimed from truncating Δ/M².

This cutoff calculation is **conditional**: a truly microcanonical treatment must derive occupation statistics, energy conservation and backreaction consistently rather than retaining a canonical Bose distribution with a step cutoff. We do not infer which is physically correct in the Planck regime. The new result specifies the exact scattering regime that any such low-energy prescription can use and clarifies why the source's original uncut canonical Eq. (300) cannot be defended by retroactively appealing to a cutoff that is absent from it.

## Proof status

EMGHawkingJointLowFrequency.lean checks finite scale, amplitude and cutoff coefficient algebra. The moving-radius matching, uniform Volterra and far-tail inequalities, joint scattering limit and conditional luminosity asymptotic are analytical proof components. They use the actual original effective static geometry and minimally coupled wave equation, no parameter sweep or global Lean build.
