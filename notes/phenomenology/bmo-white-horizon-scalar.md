[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual charged improved-dynamics BMO transition removes the original inner-radius horizon but not the low-curvature white-hole Cauchy-horizon test-scalar instability

Source: Benítez, Mato and Olmedo, [arXiv:2312.11450v1 (18 Dec 2023)](https://arxiv.org/html/2312.11450v1), Phys.Rev.D109.064011. Their new improved-dynamics quantization removes access to the classical small-radius Reissner–Nordström Cauchy horizon in the selected semiclassical spin-network family, replacing the would-be high-curvature interior by a transition from trapped to antitrapped geometry. In Section VI they explicitly leave a separate question about radiation reaching the later low-curvature white-hole Cauchy horizon. We address that actual test-wave question on their stated continuum metric, transferring the threshold Jost and causal Sobolev argument established separately for the original KSW metric. No assumption of a classical inner-radius horizon within their allowed domain is made. The output is local linear scalar H¹ loss at the later horizon for a definite compact incoming scattering class; it does not derive nonlinear backreaction, undo the kinematical exclusion of the classical radius, or claim all quantum states share this continuum metric.

## 1. Genuine original effective geometry and strict transition corridor

Use positive constants r_S,r_Q², a=x_0^+>0 and c=Δ/a>0 from the source's selected semiclassical family (Eqs.41,42,47–49). Denote
    R(x)=√(x²+a²), S(x)=√(x²+c²), A(x)=(S(x)+a)/R(x),
    F(x)=1−r_S/R(x)+r_Q²/R(x)².
The source's effective metric component operator in Eq.47 gives cross component g_tx=−A√(1−F) in its orientation, so the ordinary line element has the corresponding cross term 2g_tx dt dx; g_xx=A² and g_tt=−F in Lorentz signature. We use those metric components (including the two symmetric cross entries) consistently. The static diagonal form, obtained on any F≠0 region by the standard time-coordinate adjustment, is
    ds²=−F dT²+(A²/F) dx²+R²dΩ².
Indeed the radial determinant is −A²[F+(1−F)]=−A², and completing the square gives A²/F. The specific cross sign merely fixes which asymptotic side is the chosen black exterior. Reflect x if necessary to use an outward coordinate χ of that black exterior, with future trapped evolution toward decreasing χ. Both F,A,R are even under this reflection.

Assume strictly nonextremal RN roots r_±=(r_S±√(r_S²−4r_Q²))/2 and the actual strict transition regime
    r_- < a < r_+.
This includes the source's small-charge macroscopic family with the original inner horizon inaccessible and outer horizon present. It implies a<r_+, R(χ)≥a>r_- and F(0)<0. There are exactly two allowed horizon coordinate values χ=±χ_H, χ_H=√(r_+²−a²)>0, both at areal radius r_+, enclosing a smooth trapped/antitrapped corridor. The original RN inner radius r_- is never reached. A,R remain strictly positive and smooth everywhere because a,c>0. All statements below apply to this strict family, not to extremal/merged or excluded spectral branches. The metric is treated as the source's continuum expectation approximation with its adopted smooth interpolation, not a claim about UV derivatives on the underlying graph.

Define the true tortoise s by ds/dχ=A/F on the right exterior and separately in the interior, with additive constants arbitrary. In the trapped corridor s increases from −∞ at χ=+χ_H to +∞ at χ=−χ_H. Since A,F are even, the two simple horizons have equal positive magnitude of dimensionless/physical Killing surface gravity (depending on the time unit)
    κ=|F_χ(χ_H)|/(2A(χ_H))>0.
Near the right endpoint χ_H−χ∼const e^(2κs); near the left endpoint χ+χ_H∼const e^(−2κs), with differentiated expansions from the smooth simple roots. The genuine spherical scalar equation in ψ=R φ normalization and stationary frequency k is
    −ψ_ss+V(s)ψ=k²ψ, V=R_ss/R.
This follows from the actual diagonal form and conformal radial 2-metric F(−dT²+ds²), regardless of the sign of F.

## 2. Actual exterior potential hypotheses and nonanalytic outer transmission

On the right exterior χ>χ_H,
    R_s=F R_χ/A = F χ/(S+a)>0.
The factor F is increasing because for R≥r_+,
    F_R=(r_S R−2r_Q²)/R³,
and its numerator at r_+ equals r_+(r_+−r_-)>0 (using r_S=r_++r_-, r_Q²=r_+r_-). The second factor is also strictly increasing:
    (χ/(S+a))_χ = (c²/S+a)/(S+a)²>0.
Since dχ/ds=F/A>0 in the exterior, R_ss>0 and V>0 everywhere there. The horizon tail is exponentially decaying by the simple root. At infinity use R=χ+O(χ^-1), S=χ+O(χ^-1), A=1+a/χ+O(χ^-2). Then
    s=χ+(r_S+a)log χ+O(1), 
    R_s=1−(r_S+a)/χ+O(χ^-2),
    V(s)=(r_S+a)/s³+O(log s/s⁴).
The differentiated estimates follow from differentiating the explicit smooth rational/square-root functions. Thus the true wave potential's inverse-cubic coefficient is C=r_S+a>0, not the uncorrected RN coefficient r_S. To avoid units in logs, one may choose any fixed common length unit; changing it shifts only the analytic order-σ² term, not the coefficient of the logarithmic term after consistently rescaling coordinates.

The zero exterior Jost modes are exactly R(s)/r_+ and R(s)∫_s^∞R(z)^(-2)dz, with W₀=−1/r_+ by the actual radial equation; no exterior threshold resonance. We can apply precisely the analytical Volterra result from ksw-exterior-interior-tail.md, where the coefficient 2 for that specific metric is now replaced by C. Its proof uses only V≥0, left exponential decay, right inverse-cubic asymptotics, and this nonzero Wronskian. To make the coefficient transfer explicit: at k=iσ the normalized right Jost kernel is (1−e^(−2σl))/(2σ); subtract its zero value l and integrate against V(t)m₀(t)∼C t^-3. The middle interval 1≪t≪1/σ gives −C σ log(1/σ); bounded inner and far outer pieces are O(σ) or lower after the fixed splitting limits. The normalized Volterra resolvent multiplies the limiting constant by m₀(s), and the derivative has the same relative limit because the kernel derivative error involves a finite first moment. The left Jost is analytic by its exponential tail. Accordingly the actual original charged transition model has
    W(iσ)=−r_+^(-1)[1−Cσ log(1/σ)+o(σ log(1/σ))],
    T_ext(iσ)=2r_+σ+2r_+ C σ² log(1/σ)+o(σ² log(1/σ)).
This is a nonzero branch at frequency zero, not simply a leading low-frequency greybody coefficient. The causal exterior characteristic problem with smooth compact incoming radiation f(v) at past null infinity and no incident past-horizon radiation is exactly the one constructed by incoming energy limits in ksw-exterior-interior-tail.md: the inverse-cubic exterior tail gives integrable early Duhamel forcing on a traveling compact free packet; the nonnegative potential controls local energy and frequency scattering, and its absolute Volterra derivative bounds identify the Jost real-frequency formula. Thus its event-horizon profile is the inverse Fourier transform of T_ext(k) f̂(k), vanishes before the input's start, and is smooth with weighted Fourier amplitudes integrable to all polynomial order. No specified late Price tail is used.

## 3. Genuine transition-region scattering: regular minimum radius and nonvanishing zero-frequency advance

In the whole actual corridor put L(s)=R_s/R. Both tails of L decay exponentially at rate 2κ. It is negative before the minimum sphere and positive thereafter, but its integral is exactly
    ∫_ℝ L ds = log(R(+∞)/R(−∞))=log(r_+/r_+)=0,
and its total absolute integral is 2log(r_+/a). This is an important difference from the KSW trapped corridor whose radius decreased monotonically all the way to a smaller inner horizon. At the transition χ=0, A>0, F<0, R=a>0 and L=0, so the actual wave equation is smooth through the minimum sphere and no boundary matching or ambiguous excision is needed.

The same exact first-order reduction of −ψ_ss+(L′+L²)ψ=k²ψ is
    A_s=L(s)e^(2iks)B, B_s=L(s)e^(−2iks)A,
    (A,B)(−∞)=(1,0)
in the canonical plane-wave variables; here A,B denote the wave coefficients rather than the earlier radial metric factor. Their limiting advanced coefficient α_int(k) is again a Fourier–Stieltjes transform of a causal delay measure from even ordered scatterings. Because L changes sign, that measure is now signed in general and we do not claim the positivity result of KSW. Nevertheless the total variation series converges absolutely, its delays are nonnegative exactly as before, and it has a finite exponential moment for every 0<σ<κ from ∫|L(s)|exp(2σ|s|)ds<∞. In particular α_int is analytic in a strip at k=0. At k=0 the exact first-order matrices commute and give
    α_int(0)=cosh(∫L ds)=1, β_int(0)=sinh(∫L ds)=0.
This identity follows from the same true areal horizon radius on both sides of the original transition. Hence the transition cannot zero-out the exterior's low-frequency nonanalytic transmitted amplitude despite its regular minimum sphere. It is essential that the scalar is propagated through the actual two-horizon corridor, not approximated as propagating on an RN interval ending at r_-.

For real k the full finite-s coefficients and their derivatives obey the analogous uniform estimates from the exact first-order system. As s→+∞ their differences from limiting coefficients are O(e^(−2κs)), uniformly in k; differentiation in time and s adds at most |k| plus the same decaying coefficient derivatives. The source input f is smooth compact and the external scattering coefficients bounded, so these estimates pass through the exact Fourier integration for the combined exterior/interior solution when no independent incoming signal is added on the other past trapped characteristic branch. For u=T−s and v=T+s the advanced output j(v) has transform
    α_int(k) T_ext(k) f̂(k).
It is causal (the exterior signal is causal and the signed finite delay measure still has nonnegative support). As before the exact scalar near the later outgoing branch v→∞ at fixed u satisfies
    φ(u,v)−φ(u,V=0)=j(v)/r_+ + O(e^(−κv)),
uniformly on compact u intervals, with V=−e^(−κv). Here the other traveling output produces the actual limiting trace and division by R adds only the stated exponential geometric correction. The fields are continuous at that branch by the integrable Fourier amplitudes.

## 4. Nonanalyticity forces local H¹ failure at the low-curvature outgoing white-hole horizon

The source explicitly identifies a later low-curvature white-hole Cauchy horizon in the continuum geometry after the antitrapped region and asks for examination of radiation reaching it (Section VI). We address its outgoing branch with v→+∞ and finite u. This is the regular branch in the opposite Eddington extension; the static-chart limit is not a singularity of the background metric. In fact F∼−const e^(−κ(v−u)) at the second horizon, and replacing v by V=−e^(−κv) makes the radial metric smooth nondegenerate at V=0. This claim only concerns the outgoing extension where that horizon exists as stated in the source.

Choose any compact smooth real incident f with f̂(0)=∫f≠0. Then the exact two-stage transmission has
    α_int(iσ) T_ext(iσ) f̂(iσ)
       = 2r_+ f̂(0)σ + 2r_+ C f̂(0)σ² log(1/σ)
          + o(σ² log(1/σ)).
The log coefficient is nonzero; all analytic factors around zero from the source and interior cannot cancel it. If φ had a local H¹ extension in the regular (u,V) chart on any horizon interval, then on almost every finite-u slice one-dimensional Sobolev Cauchy–Schwarz and its continuous trace would imply
    φ(u,v)−φ(u,0)=o(e^(−κv/2)).
The exact exponentially smaller geometric remainder would force j(v)=o(e^(−κv/2)). Since j vanishes before the initial radiation begins, its Fourier transform would then be holomorphic on a disk around zero. It coincides on the real axis with the displayed product; both are analytic in the upper half portion and continuous to the real segment, so vanishing boundary difference continues by Schwarz reflection and uniqueness. The shown nonzero σ² log term contradicts a holomorphic disk extension. Hence this actual exterior incident scalar cannot have a local H¹ extension across the later outgoing white-hole Cauchy horizon, for every strict transition corridor of the source's assumed continuum model and the specified compact incoming scattering class.

This is complementary to, not a retraction of, the source's elimination of the original high-curvature classical RN inner Cauchy horizon: we propagate through the real transition and find a distinct linear regularity obstruction at the later low-curvature horizon they themselves leave open. The result does not establish nonlinear mass inflation in this modified model, backreacted evolution, behavior for a finite underlying graph instead of the adopted continuum, or generic compact Cauchy data on all possible dynamical collapse realizations. Proof status: BMOWhiteHorizonScalar.lean checks finite original metric and horizon monotonicity algebra. The exact continuum Volterra and causal Fourier/Sobolev arguments are provided analytically here and in the two referenced prior project notes.
