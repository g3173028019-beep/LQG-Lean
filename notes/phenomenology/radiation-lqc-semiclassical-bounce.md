[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual quantum radiation-clock LQC coherent packet evolution through a macroscopic bounce

This establishes a selected state-family, true positive-frequency quantum/effective dynamics theorem, not an extrapolation from the phase asymptotic or from a finite-volume numerical effective trajectory. The original radiation-clock LQC operator is that of Pawłowski, Pierini and Wilson-Ewing [arXiv:1404.4036](https://arxiv.org/html/1404.4036), Phys.Rev.D90.123538, Eqs.36,42–46. The actual unique self-adjoint positive Hamiltonian was established in radiation-lqc-flux-spectrum.md. The source gives numerical agreement of sharply peaked states with effective Eqs.69–71. We now construct an explicit semiclassical family for which the actual Hilbert-space evolution stays within O(√h) of a transported Gaussian wave packet for a finite *macroscopically scaled* radiation clock interval containing the holonomy turning point. The true physical volume probability concentrates on the published effective bounce trajectory throughout that interval.

## 1. Original unweighted Jacobi Hamiltonian in large-volume semiclassical variables

Fix any original positive offset ε∈(0,4]. Put V_*=4/h with h→0⁺, λ=V_*^(2/3), s_n=ν_n/V_* where ν_n=ε+4n. The lattice spacing in s is exactly h. Work in the original gravitational ℓ² physical slice. Let A_h=H_ε/λ², H_ε=Θ/κ₀, with the proven original positive self-adjoint operator. On sites in a compact positive s region, its exact unweighted coefficients are
    (A_hψ)_n = b(s_n,h) ψ_n − a(s_n,h) ψ_(n+1) − a(s_n−h,h) ψ_(n−1),
    a(s,h)=s^(1/3)(s+h)^(1/3)(s+h/2)^(2/3),
    b(s,h)=s^(2/3)[(s−h/2)^(2/3)+(s+h/2)^(2/3)].
The true original endpoint coefficients remain in the full operator, although this high-volume packet construction stays separated from them. By the exact midpoint identity,
    a(s,h)=[(s+h/2)²−h²/4]^(1/3)(s+h/2)^(2/3)
           =(s+h/2)^(4/3)+O(h²),
    b(s,h)=2s^(4/3)+O(h²),
with bounded derivatives of each remainder on any compact positive s interval. The two bond terms are therefore in the Weyl midpoint form at principal and first subleading order. The actual principal real dispersion is
    P(s,p)=2s^(4/3)(1−cos p)=4s^(4/3)sin²(p/2).
There is no term of order h in its Weyl symbol. The effective positive square-root dispersion is g(s,p)=√P=2s^(2/3)sin(p/2) on 0<p<2π. We will not replace the actual square-root evolution by a finite shift operator; its nonlocal functional calculus is handled explicitly below.

Define the scaled physical clock τ by A_γ−A_γ0=τ/(h λ√κ₀)=τ V_*^(1/3)/(4√κ₀). The original positive-frequency physical evolution is **exactly** U_h(τ)=exp(iτ√A_h/h), so its equation is ih∂_τψ=−√A_h ψ. The appropriate classical Hamiltonian is G=−g with equations q'=∂_pG, p'=−∂_qG. Choose any q₀>0, p₀∈(0,π); there is a contracting branch and conserved g₀=g(q₀,p₀)>0. Explicitly
    q'=−q^(2/3)cos(p/2), p'=(4/3)q^(-1/3)sin(p/2).
The momentum increases through p=π, where q reaches the positive minimum q_b=(g₀/2)^(3/2), and reverses from contraction to expansion. For any finite τ interval containing that bounce, the Hamiltonian orbit lies in a fixed compact subset of q>0, 0<p<2π. This follows from energy conservation q=(g₀/[2 sin(p/2)])^(3/2), and p'∝sin(p/2)^(3/2), whose inverse is nonintegrable at 0 and 2π but regular in the interior. Fix such an interval from τ=0 to T.

## 2. Explicit local Gaussian construction and two expansion lemmas

Let y_n=(s_n−q(τ))/√h. Choose a fixed smooth compactly supported cutoff χ(s) which is one in an open neighborhood of the entire compact q orbit and vanishes around zero. Let a_τ(y) be the Schwartz solution of the quadratic one-dimensional Schrödinger equation
    i ∂_τ a_τ=Q_G(τ)a_τ,
    Q_G=(1/2)G_qq y²+(1/2)G_qp(yD_y+D_y y)+(1/2)G_pp D_y²,
    D_y=−i∂_y,
with all Hessian coefficients evaluated on (q(τ),p(τ)), and start with a normalized centered Gaussian a_0. This solution remains a normalized Gaussian (possibly chirped and squeezed) with uniformly bounded Schwartz seminorms on the fixed finite time interval. This follows by solving the finite-dimensional linear Hamiltonian system for the quadratic form: its real symplectic propagator sends the initial complex Gaussian Lagrangian with positive imaginary quadratic part to another positive complex Gaussian Lagrangian. Positivity is preserved by the symplectic identity, and smoothness and compactness of the time interval bound all Gaussian widths and polynomial moments. Equivalently one can solve its width Riccati equation through the nonsingular associated linear system; no physical endpoint domain is involved.

Define
    Ψ_h(n,τ)=h^(1/4) χ(s_n) exp(i[S(τ)+p(τ)(s_n−q(τ))]/h) a_τ(y_n),
    S'=p q'−G(q,p).
At τ=0 normalize the physical state exactly by dividing Ψ_h(0) by its ℓ² norm. The h^(1/4) prefactor is required because y lattice spacing is √h. Riemann-sum convergence for Schwartz functions, uniformly under arbitrary grid translations, gives ||Ψ_h(τ)||=1+O(√h) uniformly. One can obtain faster decay by Poisson summation, but it is not required. Standard Riemann estimates also give a uniformly bounded ℓ² norm for every sampled polynomial times derivative of the Gaussian.

We give the actual coefficient expansion, sufficient for controlling the nonlocal square root. Let T_h act on a Schwartz envelope by the same cutoff, phase and sampling used in Ψ_h. The exact nearest-neighbor shifts change y by ±√h and multiply the envelope by e^(±ip). Taylor expanding the smooth original coefficients and the envelope through second order gives
    A_h T_h a = T_h[(P+√h ℓ_P+h Q_P)a]+O_(ℓ²)(h^(3/2)),
    ℓ_P=P_q y+P_p D_y,
    Q_P=(1/2)P_qq y²+(1/2)P_qp(yD_y+D_y y)+(1/2)P_pp D_y².
The use of the actual bond midpoint is essential: the derivative of its half-shift contributes precisely the symmetrization term for yD_y, and b(s,h) has no h-linear correction. To check the signs, the + and − bond factors are respectively e^(ip),e^(-ip); Taylor of a_τ(y±√h) produces the first derivative −2i s^(4/3)sin p ∂_y = P_pD_y, and expanding bond midpoint gives its first-order coefficient correction combined with the mixed derivative in the stated Weyl form. Pointwise Taylor remainders are bounded by h^(3/2) times finitely many polynomial-weighted Gaussian derivatives on the compact χ region, and so give the displayed ℓ² norm by the sampling estimate. Outside that region nonzero cutoff-derivative terms are exponentially small in h because of the strictly positive distance from q(τ). This also holds for a finite number of iterated shifts.

For precision with the polynomial approximation used next, expanding through three additional powers, or composing these finite Taylor expansions using the same sampled-Schwartz estimates, gives uniformly
    (A_h−P)² T_h a = h T_h ℓ_P² a+O_(ℓ²)(h^(3/2)),
    ||(A_h−P)³ T_h a||=O(h^(3/2)).
These two estimates need not be inferred by applying an unbounded A_h to an uncontrolled ℓ² remainder. Here every remainder is supported in a fixed compact positive s region enlarged by at most three shifts, where the true Jacobi coefficients themselves are bounded uniformly; further Taylor expansion of all finitely many shifted terms supplies the needed cancellation explicitly. More formally use Taylor through degree three to write A_h T_h a as T_h of a polynomial in √h through degree three with Schwartz coefficients plus O(h²) supported on that region. Applying A_h−P to any represented Schwartz coefficient gives O(√h) by its constant cancellation, and to the O(h²) remainder is bounded by a uniform local Jacobi norm on its support. Repeat this three times. In particular the cutoff packet is in the domain of all three true operator powers, being finitely supported at each h. No cutoff of the actual positive-frequency Hamiltonian or its spectrum has been made.

## 3. Control of the actual infinite square-root functional calculus

Along the orbit P(q,p)=g₀²=:E₀ is a fixed positive number. For every λ'≥0 write z=√λ', g₀=√E₀. The following elementary global identity controls the Taylor polynomial even near the original spectrum's zero endpoint:
    √λ'−g₀−(λ'−E₀)/(2g₀)+(λ'−E₀)²/(8g₀³)
      = (z−g₀)³(z+3g₀)/(8g₀³).
Since z+3g₀≤3(z+g₀), this remainder has magnitude ≤3|λ'−E₀|³/(8g₀⁵) over the **entire** nonnegative spectrum. Apply the spectral theorem for the actual nonnegative self-adjoint A_h, and section 2's genuine third-power estimate. It follows that on the proposed packet
    √A_h T_h a
      = T_h[g₀ a + √h ℓ_P a/(2g₀)
          + h(Q_P/(2g₀)−ℓ_P²/(8g₀³))a]+O_(ℓ²)(h^(3/2)).
The quadratic coefficient is precisely the Weyl representation of the Hessian of g=√P; the cross term ℓ_P² is already symmetrized because it is the square of one linear combination of y,D_y. Thus the local packet expansion of **the original unbounded square-root generator** agrees through this order with the classical Hamiltonian g, including at the turning point p=π. No inverse of the vanishing classical group velocity was needed; only E₀>0 enters the remainder bound.

Directly differentiating the packet in τ yields
    ih∂_τ Ψ_h=T_h[(p q'−S')a+√h(−p' y+q'D_y)a+ih∂_τ a]+O(h^∞).
By the action equation, Hamilton equations for G=−g, and the quadratic envelope equation, this equals −√A_h Ψ_h+O_(ℓ²)(h^(3/2)), uniformly on [0,T]. The cutoff has no τ dependence and derivative terms from the envelope's moving center are included above. Duhamel with the actual unitary U_h and division by h now gives
    sup_(0≤τ≤T)|| U_h(τ) [Ψ_h(0)/||Ψ_h(0)||]−Ψ_h(τ)|| ≤ C_T√h.
Indeed the initial normalization error is O(√h), and the integrated residual over fixed T gives O(T√h). This proves the claimed **norm approximation to the true original physical slice quantum dynamics**. It uses local coefficient Taylor expansions, but the evolution being approximated remains the true infinite operator, including its original endpoint and all its spectral values. In particular no artificial finite propagation of the square root is assumed.

## 4. Actual relational volume and effective bounce

The true physical volume operator on any such clock slice is diagonal V=α_V ν; therefore V/(α_V V_*)=s_n. For the packet, its probability is concentrated at q(τ): for any δ>0 the norm of its component on |s_n−q(τ)|≥δ tends uniformly to zero by its Gaussian tails. Norm closeness transfers this to the exact evolved quantum state, with outside norm O(√h) and hence outside probability O(h) for fixed δ (plus the exponentially small packet tail). Thus at each fixed scaled clock time the distribution of the actual normalized relational volume converges to δ_(q(τ)), uniformly on the whole fixed trajectory segment in the stated concentration sense. Likewise the normalized positive clock momentum (3Π_γ)/(ħ√κ₀ λ)=√A_h has spectral concentration at g₀; the true initial first-power estimate and the global inequality |√λ'−g₀|≤|λ'−E₀|/g₀ give variance bound O(h) about g₀, and this persists by exact energy conservation. This is a concrete physical quantum state family with both the true macroscopic clock momentum and true relational volume sharply concentrated, including at and across the bounce. The result does not state convergence of arbitrary unbounded volume moments from mere norm closeness.

To compare to the source's effective Eqs.69–71, use Planck units G=ħ=c=1, as in the earlier high-frequency phase note. The true effective constraint at Π_γ=(√κ₀ λ/3)g₀ gives sin²b=g₀²/(4q^(4/3)); precisely the same relation as the lattice dispersion at p=2π−2b. Let x=q^(1/3) be the normalized volume radius. Our classical equations imply
    x'=−cos(p/2)/3=cos b/3.
From the source effective equations dν/dη=(6π/α^(2/3))ν^(4/3)sin b cos b, dA_γ/dη=Π_γ, and its constraint, d(ν^(1/3))/dA_γ=v cos b with v=ω'(k)=(4/3)√κ₀. Using the original scaled clock A_γ−A_γ0=τ V_*^(1/3)/(4√κ₀) gives exactly x'=cos b/3. It is the same effective trajectory in the same physical clock and volume normalization, not just a similar hyperbolic turning shape. At the actual holonomy turning point q_b the Gaussian evolves with a regular quadratic Hessian and stays concentrated; the semiclassical error estimate does not deteriorate by dividing by cos b.

## Scope and remaining gap

This result supplies a true-state-family analytical nonperturbative-to-effective bridge for the original radiation-clock LQC, through a macroscopic bounce in the large-volume/large-clock-momentum scaling. It holds on each fixed finite scaled interval, in particular one including contracting, bouncing and expanding epochs. The interval may be chosen arbitrarily long but the constants are not uniform as its length tends to infinity. It does not cover arbitrary wave packets or all sharply peaked states, nor finite-volume or low-frequency deep-quantum evolution. It is complementary to the exact soft-site dynamics and high-frequency integrated scattering phase proved earlier. The finite algebra in RadiationLQGSemiclassicalBounce checks exact midpoint and global square-root remainder identities; the Hilbert norm argument, Gaussian propagation and physical convergence are analytical, not an assertion of full Lean kernel mechanization.
