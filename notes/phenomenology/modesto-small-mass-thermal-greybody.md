[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact small-mass thermal-frequency s-wave greybody limit of the original self-dual black hole

Analytic CP13 packet. The companion `ModestoSmallMassGreybody.lean` concerns finite algebra/ordered-field identities only. The physical limiting scattering ODE, uniform frequency bounds and luminosity integral below are analytic. They are for the original fixed metric and a massless minimally coupled scalar; no new black-hole dynamics or quantum evaporation law is imposed.

Primary geometry: Modesto–Prémont-Schwarz [arXiv:0905.3170](https://arxiv.org/pdf/0905.3170), Eqs. (3)–(4), temperature from simple outer root. Compare the low-energy motivation in P. Hossenfelder et al., [arXiv:1202.0412](https://arxiv.org/pdf/1202.0412), Sec. 3.2–3.3 and (3.30)–(3.32). Their final quoted greybody formulas are for other spins, not the scalar result below; this packet gives a precise scalar thermal-scaling limit, rather than rewriting those formulas or claiming to refute their full emission spectrum.

## 1. Original exact radial equation and the joint parameter

Fix 0<P<1 and area parameter a0>0, put a=sqrt(a0), eps=m/a. Work temporarily in dimensionless coordinates r/a,t/a,x/a and dimensionless frequency a omega, still denoted r,t,x,omega. Thus a0 is 1 in these coordinates; the horizon radii are 2eps and 2eps P². Write

    Delta=(r-2eps)(r-2eps P²), R²=r²+r^-2,
    D=Delta r²/(r⁴+1), dx/dr=1/D.

For the scalar angular mode ell=0, phi(t,r)=exp(-i omega t) phi(r), the exact wave equation is

    (Delta phi_r)' + omega² R²/D phi=0.

Normalize the future-ingoing horizon scalar amplitude to unity (not its radial u=R phi amplitude). The Hawking temperature in these units is

    T_eps=eps³ theta_eps, theta_eps=2(1-P²)/(pi(1+16eps⁴)),
    theta=2(1-P²)/pi.

The joint thermal variable is Omega=omega/eps³; unlike the limit omega→0 at fixed eps, this retains the actual inner geometry in the scattering equation. Set y=r/eps, d(y)=(y-2)(y-2P²), y>2. The exact transformed equation is

    (d phi_y)' + Omega² (1+eps⁴ y⁴)²/(d y⁴) phi=0.

With the real static coordinate

    s(y)=log((y-2)/(y-2P²))/(2(1-P²)), ds/dy=1/d,

the interval becomes -infinity<s<0 and the equation reduces to an elementary variable-frequency oscillator

    phi_ss + Omega² w_eps(y(s))² phi=0,
    w_eps(y)=y^-2+eps⁴ y².

Physical tortoise z_eps=eps³ x obeys dz_eps/ds=w_eps. Near horizon, w_h=w_eps(2)=1/4+4eps⁴, choose the irrelevant integration constant so that z_eps-w_h s→0. True future-ingoing normalization is phi~exp(-i Omega w_h s). Thus the physical frequency scaling has been derived from the original equation, not from dimensional substitution in a fixed-mass low-frequency approximation.

Define the limiting oscillator at eps=0 with the same horizon normalization phi_0~exp(-i Omega s/4), and let

    A(Omega)=lim_{s↑0} phi_0(s).

Because w_0=s²(1+O(s)) near s=0, the endpoint is ordinary for the oscillator, and both A and phi_0,s(0) are finite. The horizon coefficient differs exponentially from w_h as s→-infinity (for fixed P). Volterra with the free sine kernel establishes existence, uniqueness and continuity on compact Omega intervals, including Omega=0 where phi=1, and also uniform eps→0 convergence on every fixed compact y interval away from the horizon. Additive tortoise phases do not affect |A|.

## 2. Exact positivity and strictly nontrivial limiting response

Let p=phi_s, J=Im(bar phi p)=-Omega w_h, and E=|p|²+Omega² w² |phi|². Then

    E' = Omega² (w²)' |phi|².

For fixed Omega>0, w_0 decreases strictly from 1/4 to 0; E(-infinity)=2 Omega² w_h². More generally w_eps decreases strictly for 2<y<eps^-1. On every such monotone interval both |p|≤sqrt(2) Omega w_h and |phi|≥1/sqrt(2) by the conserved J.

A stronger statement is valid for the limiting solution: |phi_0(s)|>1 for all finite s and also at s=0 when Omega>0. Here is an exact proof, not an assumption of adiabaticity. Start at finite s0 with unit modulus and plane-wave velocity -i Omega w_h phi(s0). Denote k(s)=Omega w_0(s), k_h=Omega/4 and rho=|phi|>0. Then

    |p|²=rho_s²+k_h²/rho²,
    rho_ss+k(s)² rho=k_h²/rho³.

At s0, rho=1, rho_s=0 and rho_ss=k_h²-k(s0)²>0. If rho first returns down to 1, integrate E' up to that return, where rho≥1 throughout. Strict negativity of (k²)' and rho>1 on a nonempty interval imply E<k_h²+k(s)². But rho=1 gives E=rho_s²+k_h²+k(s)², contradiction. Thus rho≥1 as s0→-infinity by the horizon Volterra convergence, with the corresponding initial free-wave phase. For the limit itself, if rho=1 at a finite s or at s=0, the identical integrated energy identity from -infinity gives a strict contradiction: there must be some earlier interval with rho>1, because a constant unit modulus on that whole past would require the constant phase frequency k_h to obey k(s)≡k_h. Hence

    |A(Omega)|>1 for every Omega>0, A(0)=1.

This proves a real difference from the fixed-mass zero-frequency area law on the thermal-frequency scale. It also gives an everywhere nonvanishing limiting denominator. The result is not just a small-frequency expansion or numerical example.

## 3. Uniform matching through the actual minimal-area sphere

We need to control the matching from y~1 to the asymptotically flat end, rather than replacing the intermediate region by an absorbing surface. Use y_0=eps^-1, where w_eps is minimum, and y_b=eps^-2, so r_b=eps^-1 in dimensionless exterior radius. Let K be any fixed positive constant and restrict 0<Omega≤K log(1/eps) when deriving domination.

On 2<y≤y_0, E monotonic and flux give |p|≤C Omega and |phi(y_0)|≥1/sqrt(2), with constants uniform as eps→0. Fix y=3; E bound there gives |phi(3)|≤C. Since dphi/dy=p/d(y) and ∫_3^∞ dy/d(y)<∞, this yields |phi(y)|≤C(1+Omega) for 3≤y≤y_0. For any fixed Y>3 and y_0≥Y,

    |phi(y_0)-phi(Y)|≤C Omega/Y.

Combining with the fixed-Y limiting Volterra convergence and then Y→∞ proves phi_eps(y_0)→A(Omega) at fixed Omega.

For y_0≤y≤y_b let Q_eps=Omega² (1+eps⁴ y⁴)²/(d y⁴). Since d(y) comparable to y² uniformly on this interval,

    Q_eps≤C Omega²(y^-6+eps⁴ y^-2+eps⁸ y²),
    ∫_{y_0}^{y_b} Q_eps dy≤C Omega² eps²,
    ∫_{y_0}^{y_b} d^-1 dy≤C eps.

The exact double-integral form of the ODE gives

    phi(y)=phi(y_0)+p(y_0)∫_{y_0}^y d^-1
            -∫_{y_0}^y Q_eps(v)phi(v)∫_v^y d^-1.

Hence sup|phi| on the interval is at most
C(1+Omega)+C eps³ Omega² sup|phi|. The second term can be absorbed uniformly for Omega≤K log(1/eps). Consequently

    |phi(y_b)-phi(y_0)|≤C[eps Omega+eps³ Omega²(1+Omega)],
    |p(y_b)|≤C[Omega+eps² Omega²(1+Omega)].

In particular phi_eps(y_b)→A(Omega) at fixed Omega, and |phi_eps(y_b)|≥1/(2sqrt(2)) uniformly up to the logarithmic frequency cutoff for sufficiently small eps. This is where the actual large horizon area and the shrinking radial throat are both included in the analysis.

## 4. True asymptotically flat outgoing Jost matching

Let U=R phi, with actual area radius R. Then U_xx+(omega²-V)U=0, V=R_xx/R. For r≥r_b=eps^-1, D=1+O(eps/r+r^-4) and direct differentiation gives

    |V|≤C(eps/r³+r^-6),
    ∫_{x_b}^∞ |V| dx≤C eps³,
    ∫_{x_b}^∞ (x-x_b)|V| dx≤C eps².

The outgoing f_+(x)~exp(i omega x) is obtained by the real-frequency Jost Volterra equation. Uniform bound on the reduced kernel by x'-x, and on its first derivative by a constant, gives

    f_+(x_b)=exp(i omega x_b)(1+O(eps²)),
    f_+'(x_b)=exp(i omega x_b)(i omega+O(eps³+omega eps²)).

This is uniform even as omega→0 because the weighted potential estimate, not 1/omega, was used. At x_b the incoming horizon-normalized solution satisfies

    |U|≤C eps^-1(1+Omega),
    U_x=phi(y_b)+O(eps²(1+Omega)^2).

Indeed R=r(1+O(r^-4)), R_r=1+O(r^-4), D=1+O(eps²), and the second term in U_x=D(R_r phi+R phi_r) has phi_r=p/(eps d), bounded by C eps³ |p|. Therefore the exact Wronskian

    W(U,f_+)=exp(i omega x_b)[-phi(y_b)+O(eps²(1+Omega)^2)].

It follows that |W|→|A(Omega)| for fixed Omega, and |W|≥c>0 uniformly on 0<Omega≤K log(1/eps), for any fixed K and sufficiently small eps. The arbitrary tortoise additive phase drops out.

At infinity U=C_in exp(-i omega x)+C_out exp(i omega x). W=2i omega C_in, while its horizon amplitude is R_h. Conserved flux gives actual absorption probability

    Gamma_0=R_h²/|C_in|²=4 omega² R_h²/|W|², 0<Gamma_0≤1,
    R_h²=4eps²+(4eps²)^-1.

Thus the actual joint limit is

    lim_{eps→0} eps^-4 Gamma_0(eps³ Omega;eps,P)
       = Omega²/|A(Omega)|²,

and there is the uniform domination eps^-4 Gamma_0≤C Omega² up to K log(1/eps). The ratio to the fixed-mass low-energy area approximation Gamma_area=4 omega² R_h² tends to |A(Omega)|^-2, strictly below unity for every positive fixed thermal Omega. At Omega→0 the ratio tends to unity, so there is no discrepancy with the standard fixed-background zero-frequency area law itself. The two-parameter limit is the point.

## 5. Entire canonical thermal s-wave luminosity coefficient, not just a frequency band

Restore physical frequency and length: omega_phys=(m³/a0²) Omega, T_phys=(m³/a0²) theta_eps. For one massless scalar, canonical stationary Hawking s-wave energy flux is

    L_0=(1/(2pi))∫_0^∞ omega_phys Gamma_0 / (exp(omega_phys/T_phys)-1) d omega_phys.

It follows that

    lim_{m/sqrt(a0)→0} (a0^6/m^10) L_0
      = C(P)
      = (1/(2pi))∫_0^∞ Omega³ / [(exp(Omega/theta)-1)|A(Omega)|²] dOmega,
    0<C(P)<pi³ theta⁴/30.

Proof of integral limit: on 0<Omega≤K log(1/eps) use the uniform polynomial bound from the exact matching and theta_eps≤theta, giving a fixed integrable majorant C Omega³/(exp(Omega/theta)-1). On the complement use unitarity Gamma≤1, so the rescaled integral is bounded by C eps^-4(1+log(1/eps)) exp(-K log(1/eps)/theta), tending to zero when K>4theta. The strict inequality follows from |A|>1 at every positive Omega and comparison with the exact positive Planck integral pi⁴ theta⁴/15.

This establishes an actual nonzero leading coefficient and the canonical s-wave power m^10/a0^6, not merely a dimensional argument. Within the static adiabatic test-scalar approximation alone, mass tends to zero only at infinite exterior Killing time under this isolated s-wave loss law; integration of dm/dt=-const*m^10 gives m proportional to t^-1/9. It is not claimed that the total flux has that leading power without a uniform sum over ell≥1 and additional physical species; neither nonlinear evaporation/backreaction nor a physical remnant is settled. In particular the published spin-1/2 and spin-1 approximate formulas in arXiv:1202.0412 are different equations and were not tested by this scalar computation. The physically relevant new feature is the genuine surviving inner oscillator response in a joint thermal small-mass limit even though all physical frequencies tend to zero.
