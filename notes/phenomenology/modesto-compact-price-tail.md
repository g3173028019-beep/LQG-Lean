[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original self-dual metric: compact exterior-data Price coefficient and inner-horizon instability

Analytic packet, CP13. Companion finite Lean algebra `ModestoCompactPriceTail.lean`; infinite-dimensional wave asymptotics, mode estimates, scattering and the geometric continuation use the explicitly referenced analytic theorems, not Lean.

## 1. Actual geometry and exact conformal short-range reduction

Source: Modesto and Prémont-Schwarz, arXiv:0905.3170, Eqs. (3)–(4) [original PDF](https://arxiv.org/pdf/0905.3170). Use r_p=2m, r_m=2m P², q=2mP, S=r_p+r_m, Q=a0>0, 0<P<1; q²=r_p r_m and r_p>q>r_m. Delta=(r-r_p)(r-r_m). In the exterior r>r_p the metric is

    g=-G dt² + F^-1 dr² + R² dΩ²,
    G=Delta (r+q)²/(r⁴+Q²),
    F=Delta r⁴/((r+q)²(r⁴+Q²)),
    R²=(r⁴+Q²)/r²,
    D=sqrt(G F)=Delta r²/(r⁴+Q²).

The genuine tortoise derivative is x'=1/D. In raw outgoing coordinates (t-x,r), g^{tr}=-(r/(r+q))² differs from -1 at order r^-1, so the short-range asymptotic-flatness assumption in Hintz, arXiv:2004.01664, Definition 2.3, cannot simply be asserted for the original metric.

Set u=1+q/r and bar g=u^-2 g. Exact identity:

    bar g=-D dt²+D^-1 dr²+B² dΩ²,
    B²=R²/u²=(r⁴+Q²)/(r+q)².

For Hintz's wave sign Box=-nabla^a nabla_a, conformal covariance calculation in four dimensions gives, with psi=u phi,

    Box_g phi=u^-3(Box_bar psi+V psi),
    V=-u^-1 Box_bar u=(u B²)^-1 d_r(B² D u').

No conformal coupling is being imposed on the physical test scalar! This identity relates its original minimally coupled equation to a convenient auxiliary equation. The potential is exactly

    B² D u'=-q Delta/(r+q)²,
    V=-q(S+2q) r(r-q)/((r+q)²(r⁴+Q²)).

In particular the transformed scalar potential is smooth through the outer horizon and O(r^-4), with a full smooth expansion in 1/r. The sign is negative, but mode stability follows from the original positive exterior energy, not from wrongly imposing V>=0.

Use radial coordinate z=r-q (positive throughout the exterior). Then
B²-z²=(2r² q²-q⁴+Q²)/(r+q)²=O(1), while D=1-S/z+O(z^-2). In the exact retarded coordinate t-x, the dual t-r coefficient is -1, the t-t coefficient zero and the r-r coefficient D. Choose hyperboloidal time t_* that equals t on the compact initial-data support, equals t-x+h(r) near infinity with h'=O(r^-2)>0 small, and equals ingoing v=t+x plus a smooth function of r near the future horizon whose derivative is negative small. At the horizon gbar^-1(dt_*,dt_*)=2h_in'+D h_in'^2<0. Such a choice interpolates through the exterior by |d_r(t_*-t)|<D^-1. For the future problem truncate in the interior at some r_0 in (r_m,r_p), where r is a time coordinate decreasing to the future; the artificial boundary is strict future outflow. This is exactly the horizon-regular, horizon-crossing, null-infinity-transverse setup used in the cited theorem's Sec. 4. Near infinity the dual metric satisfies Def. 2.3(2) with mass m_eff=S/2: t-t is O(z^-2), t-z=-1+O(z^-2), z-z=1-S/z+O(z^-2), and angular term B^-2=z^-2+O(z^-4). V belongs to z^-4 C∞ in compactified z^-1. All corrections have smooth asymptotic expansions.

## 2. Spectral admissibility: no use of vacuum field equations

For the original physical scalar decompose in spherical harmonic degree ell and put y=R phi_ell. The original stationary problem in x is

    -y'' + [R''/R + ell(ell+1) G/R²] y = sigma² y.

Its spatial quadratic form on compact support is
||y'-(R'/R)y||² + ell(ell+1) ∫ G/R² |y|² dx >=0.
At infinity G/R²~r^-2, R'/R~r^-1. At the simple event horizon the potential and R'/R are exponentially decaying. For Im sigma>0, the horizon-regular, outgoing-infinity mode is square-integrable at both ends, hence positivity and real spectrum exclude it (if Re sigma=0, sigma²<0). For real sigma≠0, the conserved radial Wronskian has opposite signs for future-ingoing horizon and outgoing infinity; both amplitudes must vanish, and then the ODE implies the trivial mode. At sigma=0 the exact static equation is

    d_r(Delta d_r phi_ell) = ell(ell+1)(1+q/r)² phi_ell.

Integration by parts for a regular horizon and decaying phi=O(r^-1) makes both nonnegative terms vanish. The outer boundary factor Delta phi' phi tends to zero (regular asymptotic Frobenius solution) and the horizon boundary term vanishes because Delta=0. The only bounded stationary mode with prescribed constant limit 1 at infinity is the exact constant physical scalar. In the transformed equation the real zero-energy state is u(r), and its dual state is 1_{r>r_p}u(r). Multiplication by the horizon step works at zero frequency since the radial divergence coefficient B²D vanishes there, exactly as Hintz Lemma 4.4. Inside the horizon the regular homogeneous radial continuation is unique at the outer simple root. There is no growing or nondecaying mode generated purely behind the future horizon: the horizon-regular solution restricted to the exterior fixes its smooth continuation across the root; the second Frobenius branch at Im sigma>=0 is singular (at zero it is logarithmic). All these properties pass to the transformed scalar under the positive smooth invertible multiplier u.

High frequency: the principal null flow is unchanged by stationary conformal scaling. Its exterior angular optical potential is

    W=G/R²=Delta (r+q)² r²/(r⁴+Q²)².

With L=d log W/d log r,

    L=r/(r-r_p)+r/(r-r_m)+2r/(r+q)+2-8r⁴/(r⁴+Q²),
    dL/d log r=-r r_p/(r-r_p)²-r r_m/(r-r_m)²
                 +2r q/(r+q)²-32 Q²r⁴/(r⁴+Q²)² <0.

The strict sign follows since (r-r_p)²,(r-r_m)²<(r+q)² and S>=2q. L decreases from +infinity to -2, so W has exactly one nondegenerate maximum. There are no further trapped radial sets; at positive normalized energy the complete exterior trapped set is the smooth photon sphere with angular great-circle motion. Linearization in the radial phase plane has two real nonzero opposite exponents from -W''(x_ph)>0. Tangential great-circle dynamics has no exponential derivative growth, so this trapping is normally hyperbolic (indeed at every finite normal-hyperbolicity order), compact at normalized energy, with smooth stable/unstable manifolds. This is not assumed for a generic effective black hole; it has been proved for this actual metric by the strict derivative.

For clarity the microlocal input is precisely the mechanism cited by Hintz Secs. 1.3 and 4.2 in arXiv:2004.01664, not a claim of applicability of Kerr's mode stability to a different metric. Nondegenerate horizon radial point estimates, nontrapping propagation off the trapped set, and AF infinity radial point estimates apply to the above smooth coefficients and future outflow boundary; at the compact codimension-two normally hyperbolic trapped set use the general trapped-set estimate, Wunsch–Zworski arXiv:1003.4640 and Hintz–Vasy arXiv:1311.7197. The real zeroth-order term V enters semiclassically as h²V and does not change the principal/subprincipal trapping hypotheses. The stationary operator has real scalar subprincipal symbol (use physical spatial density), hence the familiar normally hyperbolic logarithmic resolvent loss is at worst the single power allowed in Def. 2.9(3), after propagation to the two ends. The same bounded nonzero-frequency horizon/infinity propagation estimates plus the just proved absence of modes remove the compact error. Thus the exact transformed operator satisfies the mode, zero-resonance and high-energy hypotheses used by the proof of Hintz Sec. 3 and its extension to a simple regular future event horizon in Sec. 4. This is an application/adaptation of the general analytic estimates to the explicitly verified geometry, not a new proof of the microlocal estimates in Lean. The spherical sector alone has no trapped principal rays and also suffices.

## 3. Actual compact data coefficient

Apply Hintz arXiv:2004.01664 [primary text](https://arxiv.org/pdf/2004.01664), Thm. 3.12 for a fourth-order decaying stationary potential, Cor. 3.11 with the regular-horizon extension of Sec. 4, especially Lemma 4.4 and Remark 4.8. These proofs use exactly the preceding admissibility assumptions. The mass in the leading low-energy coefficient is the asymptotic coefficient S/2 of the auxiliary metric; V is fourth-order, not a cubic term that would shift it. For smooth spherical data phi(0,r)=0, ∂_t phi(0,r)=f(r) of compact exterior support, choose t_*=t near support. Then psi_1=u f, psi_0=0, gbar^{tt}=-D^-1 and spatial spacetime density B²dr dΩ. The coefficient in Hintz's normalization is

    C=-(2m_eff/pi) ∫ D^-1 u² B² f dr dΩ
      =-(S/pi) ∫ D^-1 R² f dr dΩ
      =-4 S ∫ R² f dx

for spherical f. For f>=0 not identically zero, C<0. Thus C is nonzero from genuine smooth compact Cauchy data, not an assumed late horizon profile. The codimension-one vanishing condition extends to signed spherical data by this nonzero continuous functional (and to both initial fields by the general data formula).

The actual original scalar on compact exterior regions including the future event horizon is

    phi=C t_*^-3 + O(t_*^-3-alpha), 0<alpha<1,

for all fixed alpha<1, with the same conormal control after any fixed t_*∂_t* derivative, because the transformed leading zero state u cancels exactly in phi=psi/u. On the event horizon t_*=v+constant, hence

    ∂_v phi|H+ = -3 C v^-4 + O(v^-4-alpha).

No vacuum Einsten field equations or transplantation of the Schwarzschild mass parameter have been used. The physical scalar Price coefficient explicitly involves S=2m(1+P²), rather than twice the spatial ADM mass 2m(1+P)², because the auxiliary conformal geometry is what obeys the short-range normal form.

## 4. Transfer to the other horizon for actual compact data

Use the exact original interior result in `modesto-inner-horizon-scalar-transfer.md`. Continue smooth compact data on the usual two-ended initial hypersurface, supported on this right exterior only, and zero on the other end; the independent other-event-horizon incoming radiation vanishes by domain of dependence. With y=R phi, the input derivative on our outer horizon is p(v)=-3 R_o C v^-4+O(v^-4-alpha), smooth vanishing for v sufficiently negative. The true interior transfer multiplier A(omega) is holomorphic in a fixed strip around real omega (exponential potential at both simple horizons and its removable resonance at zero), and A(0)=(R_i/R_o+R_o/R_i)/2>0. This time, a second Fourier IBP error O(v^-2) would not suffice to preserve the Price exponent 4. Instead use the exact multiplication kernel.

In each closed smaller strip, Jost Volterra bounds give A(omega)-1=O(1/|omega|) uniformly for large |Re omega|. E.g. factor out the Jost exponent and bound integral kernels by |omega|^-1 times exp(2|Im omega| |x-y|), with the exponential decay margins of V; in the transfer formula the denominator is 2i omega, and its only real zero is removable. The inverse Fourier transform k of A-1 therefore belongs to exponentially weighted L² by strip contour shift/Plancherel, hence to exponentially weighted L¹ for smaller exponents. Its integral is A(0)-1. On |w|≤v/2, p(v-w)/v^-4 tends to -3R_o C for each fixed w and is uniformly bounded, by the Price estimate; |w|>v/2 is exponentially negligible as p is bounded. Dominated convergence gives

    p_out(v)=p(v)+(k*p)(v) ~ A(0) (-3 R_o C) v^-4.

This proves that the actual long-time polynomial horizon signal cannot be removed by the interior scattering and also covers the symmetric-area case where A(0)=1. The corresponding physical inner-horizon derivative is divided by R_i. At fixed opposite null coordinate, the interior Jost correction is exponentially small (the same weighted Volterra estimate, since R-R_i and U decay exponentially); regular Kruskal coordinate V_K=-exp(-kappa_i v) gives

    |∂_{V_K} phi| ~ 3 |C| R_o A(0)/(R_i kappa_i)
                      exp(kappa_i v) v^-4.

The transverse energy density T_{V_K V_K} and physical freely falling energy diverge. Local nondegenerate H¹ fails since ∫ |∂_{V_K} phi|² dV_K is bounded below by a positive multiple of ∫ exp(kappa_i v) v^-8 dv. This holds for every 0<P<1,Q>0, independent of the relative surface gravities, for the specified nonzero-C compact spherical data. It is a linear test-scalar result, not a claim of nonlinear mass inflation or failure of all alternative self-dual dynamical quantizations. The compact-data Price step is based on the general analytic resolvent theory as scoped above, not on any finite numerical fit.

Comparison source: Brown–Mann–Modesto arXiv:1006.4164, especially Eqs. (24)–(29), obtained their outer exponential profile via a truncated potential approximation/perturbation choice before comparing the two surface gravities. That calculation is not a derivation of the sharp exterior tail for generic compact Cauchy data of the exact asymptotically flat metric. Our independent compact data result supplies this missing low-frequency tail and rules out relying on the surface-gravity inequality alone for generic linear s-wave stability of the exact stationary model. It does not allege an error in the algebra of their stated Born/truncated input or settle nonlinear backreaction.
