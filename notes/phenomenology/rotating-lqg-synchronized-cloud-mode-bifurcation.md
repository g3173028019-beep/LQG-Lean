[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual superradiant massive-scalar mode bifurcation from the synchronous cloud tower

## Scope and physical result

The preceding rotating-lqg-synchronized-massive-scalar-clouds.md establishes an infinite sequence of actual regular synchronous bound scalar masses \mu_j>\omega_0=m\Omega_H on the published strict nonextremal symmetric rotating LQG effective black-hole metric of Brahma–Chen–Yeom [arXiv:2012.08785v3](https://arxiv.org/abs/2012.08785v3), based on its original separated equations in App.D Eqs.53–54. Here we go beyond stationary clouds: around **every** such cloud at fixed spin/background and fixed angular labels, its actual ingoing and exponentially decaying massive-wave eigenvalue continues analytically as a function of spectator mass squared. Reducing mass squared sufficiently slightly below that cloud value yields a genuine upper-half-plane growing bound mode, whose real frequency is also strictly below mΩ_H. The exact first derivative is given by positive absorption and norm integrals, no WKB or numerically chosen roots. Above the cloud mass the local branch decays. This is a concrete physically unstable massive spectator sector of the exact given rotating effective geometry, not a conclusion about massless scalar stability, generic all-mass perturbations, nonlinear endpoint, or loop quantization of Kerr. It is not an allegation of error in a prior paper's sample of modes.

## 1. Physical mode equations and true analytic boundary conditions

Keep the actual dimensionful background fixed, M>0, 0<a<M, c=8A_λ M²>0, q=6A_λ M², h(y)=√(y²+c), b²=h²−q, P=b²+a² and Δ=(h−h_+)(h−h_-), h_±=M±√(M²−a²). The exterior starts at y_H=√(h_+²−c)>0, so d_H=Δ'(y_H)>0 (strict nondegenerate outer horizon). Use the same actual Killing generator and angular potential Ω_H=a/P_H. Take m≥1, l≥m, fixed. At a cloud let \omega_0=mΩ_H>0, \sigma_0=\mu_j²>\omega_0², and let R_0 be its real, nontrivial radial solution, regular at the horizon and decaying at infinity. It is analytic at the nondegenerate horizon with R_H≠0: if the free regular Frobenius coefficient were zero, every Taylor coefficient would vanish and the solution would be zero by uniqueness.

For complex frequency ω near ω0 and real or complex mass-squared σ near σ0, the angular operator is the actual separated smooth bounded polynomial perturbation of the fixed regular spherical Sturm–Liouville problem for that m:
\[
 \mathcal A(\omega,\sigma)=-\partial_z[(1-z²)\partial_z]+m²/(1-z²)
             +a²(\sigma-\omega²)z² .
\]
The simple angular eigenvalue A_l extends holomorphically in both parameters in a neighborhood of the real point: use the resolvent Riesz projection around the isolated simple eigenvalue and its analytic bounded perturbation there. The separation constant is C=A_l+a²ω²−2amω. Define the radial differential operator for the actual physical equation
\[
 \mathcal L_{\omega,\sigma}R=
       -(\Delta R')'+\left[\sigma b²+C(\omega,\sigma)-
                         \frac{K(y;\omega)^2}{\Delta}\right]R,\quad
 K=\omega P-am.
\]
For these complex parameters the future-ingoing horizon solution is
\[
 R_{\rm in}=s^{r(\omega)}F(s;\omega,\sigma),\quad
 s=y-y_H>0,\quad r(\omega)=-i(\omega P_H-am)/d_H,\quad F(0)\ne0.
\]
It follows directly by the original regular singular radial equation, whose two horizon indicial roots are ±i(\omega P_H-am)/d_H. Select future ingoing sign by the actual coordinates v=t+∫P/Δdy, \tildeφ=φ+∫a/Δdy: the separated phase includes exp(i∫K/Δdy), whose s exponent cancels the indicated r. The Frobenius recurrence denominators for the analytic F coefficients are n(n+2r) times nonzero fixed factors. At r=0 none vanish for n≥1, hence F can be chosen holomorphic in parameters and analytic in s uniformly near this point, with fixed nonzero F(0). Although the second horizon solution has a logarithm at synchrony, this selected first branch is regular in parameters. At real ω0 it is the regular cloud boundary condition, and for Imω>0 the physically ingoing full field remains smooth in the future horizon coordinates for any finite v.

At infinity, \sigma_0>\omega_0² implies a genuinely positive spectral-gap exponent \chi_\infty=\sqrt{\sigma-\omega²} with a holomorphic choice Re\chi_\infty>0 near the cloud. The exact Liouville mode U=√Δ R has equation U''=[\chi_\infty²+v_1(\omega,\sigma)/y+O(y^-2)]U at infinity, with coefficients analytic uniformly in parameters. Its decaying solution is analytic nearby; one way to construct this is to factor e^{-\chi_\infty y} y^\zeta with \zeta=-v_1/(2\chi_\infty), reducing to an integrable O(y^-2) remainder and the decaying Volterra integral equation. Explicitly, if U=e^{-\chi_\infty y}y^\zeta f, then f''+2(-\chi_\infty+\zeta/y)f'=O(y^-2)f; integrating the derivative via its integrating factor from +∞ gives a nested kernel exponentially decaying in differences, with outer integral O(1/Y) on [Y,∞). On a sufficiently large fixed Y this is a uniform contraction, with f→1 and analytic parameter dependence by its Neumann series. This constructs R_out, extends it inward by the nonsingular ODE, and verifies physical decay. Parameter derivatives at infinity can at most introduce powers and logarithms multiplying the same exponential decay.

Choose a fixed exterior matching point y_* where R_0≠0, e.g. sufficiently close to horizon before its first node, and normalize R_0(y_*)=1. Normalize both analytic ingoing and decaying parameter solutions to value 1 at y_*; this is possible nearby by nonvanishing. Define actual analytic matching function
\[
 \mathcal D(\omega,\sigma)=\Delta(y_*)[
        R_{\rm in}'(y_*;\omega,\sigma)-R_{\rm out}'(y_*;\omega,\sigma)] .
\]
At the cloud \mathcal D=0 and the two sides equal R_0. Its nearby zeros are exactly smoothly matched solutions with both original physical boundary conditions. No artificial throat, mirror or cosmological horizon condition appears.

## 2. Calculate the matching derivatives from the exact radial Green identity

At the real synchronous point, denote partial derivatives of the radial potential by
\[
 V_\sigma=b²+C_\sigma,\qquad V_\omega=C_\omega-2K P/\Delta.
\]
They are integrable against R_0² on the full exterior; in particular K(\omega_0) vanishes linearly at the horizon so K/Δ is bounded there, and R_0 decays exponentially at infinity. Write
\[
 I_\sigma=\int_{y_H}^\infty V_\sigma R_0²\,dy,\qquad
 I_\omega=\int_{y_H}^\infty V_\omega R_0²\,dy,\qquad
 H=P_H R_H²>0 .
\]
All these are real finite quantities. Differentiate the actual ODE in parameter p∈{σ,ω}, f_p=∂_p R, at the cloud:
\mathcal L_0 f_p=−V_p R_0.
The exact Lagrange identity on an interval is
\[
 \int R_0\mathcal L_0 f_p\,dy
 =[-R_0\Delta f_p'+f_p\Delta R_0']_{\rm endpoints}.
\]
The normalized derivatives vanish at y_* in both pieces. At infinity the boundary term is zero by exponential bound and parameter differentiation. At the horizon, for p=σ the exponent derivative vanishes and there is no logarithm, hence boundary term zero. For p=ω,
\[
 f_\omega(s)= -i(P_H/d_H)R_H\log s+O(1)+O(s\log s),\quad
 \Delta f_\omega'\longrightarrow -iP_H R_H .
\]
The finite normalization changes only the regular part, not this logarithmic derivative. Thus the horizon endpoint contribution to the bracket equals +iH. This is the actual absorption boundary contribution, and would be lost by differentiating a regular Dirichlet horizon eigenvalue problem at non-synchronous frequency.

Apply the identity on (y_H,y_*) and (y_*,∞). Inner at y_* gives −Δ f'_{\rm in}, at horizon +iH for ω. Outer at infinity zero minus the y_* term −Δ f'_{\rm out}. It follows, with exactly the matching sign defined above, that
\[
 \mathcal D_\sigma=I_\sigma,\qquad
 \mathcal D_\omega=I_\omega-i H .
\]
The sign of the imaginary boundary term is fixed by physical future ingoing, not a convention about which mode grows. H>0 because P_H>0 and the horizon value cannot vanish for a nontrivial regular solution. In particular \mathcal D_\omega\neq0; the simple complex-frequency root is established even without a sign assumption on its real part.

We can also establish the actual real signs. By Hellmann–Feynman in the simple normalized real angular eigenfunction Z_0,
\[
 C_\sigma=a²\langle z²\rangle\ge0,\qquad
 C_\omega=2a²\omega_0\langle1-z²\rangle-2am
         =2\omega_0(a²\langle\sin²\theta\rangle-P_H)<0 .
\]
The last inequality uses P_H=b_H²+a²>a², positive ω0 and the expectation ≤1. Therefore I_\sigma>0. Also K(\omega_0)=\omega_0(P−P_H)>0 everywhere strictly outside the horizon and Δ>0, P>0, so V_\omega<0 and I_\omega<0. These inequalities are exact, independent of the radial node number or the size of the polymer correction in its allowed nondegenerate domain.

## 3. Actual upper-half-plane bound-mode bifurcation

Analytic implicit function theorem now gives a unique analytic frequency ω(σ) near the cloud, satisfying the actual matching equation \mathcal D=0 with \omega(\sigma_0)=\omega_0. Its exact derivative is
\[
 \left.\frac{d\omega}{d\sigma}\right|_{\sigma_0}
 =-\frac{I_\sigma}{I_\omega-iH}
 =-\frac{I_\sigma I_\omega}{I_\omega^2+H^2}
   -i\,\frac{I_\sigma H}{I_\omega^2+H^2}.
\]
The real derivative is strictly positive (I_\omega<0) and the imaginary derivative strictly negative. Let \epsilon>0 be sufficiently small with σ=σ0−ε still positive and in the analytic decaying-end neighborhood. Then the actual original bound mode obeys
\[
 \operatorname{Re}\omega(\sigma_0-\epsilon)
 =m\Omega_H-\epsilon\frac{-I_\sigma I_\omega}{I_\omega²+H²}
  +O(\epsilon²)<m\Omega_H,\qquad
 \operatorname{Im}\omega(\sigma_0-\epsilon)
 =\epsilon\frac{I_\sigma H}{I_\omega²+H²}+O(\epsilon²)>0 .
\]
The opposite change σ=σ0+ε yields a local decaying mode. The imaginary upper-plane mode grows as e^{Imω t} in asymptotically normalized proper stationary time t, and this is also genuine growth of a future-horizon-regular field in v. Its infinity exponent keeps positive real part; hence this is a massive bound mode, not a radiative incoming solution or an artefact of a complex outgoing boundary at infinity. Because the coefficients are real for real parameters, a real scalar perturbation is obtained by taking its real part with the corresponding negative-frequency conjugate. On smooth future horizon-penetrating time slices the field is regular and decaying at infinity; its amplitude grows until test-field backreaction would become important. Its real frequency satisfies the strict usual superradiant inequality relative to the actual metric horizon generator computed from its true Ω_H.

The construction holds near every genuine cloud mass and fixed l,m, therefore the preceding infinite discrete sequence yields infinitely many local one-sided intervals of massive fields with actual growing bound modes, accumulating toward the synchronous mass scale. It does not establish their possible overlap, growth rates away from the local intervals, the sign of massless QNMs, nonlinear saturation or possible hairy endpoints. In particular no discrepancy with a massless scalar stability study follows. The expression for the local coefficient is controlled entirely by the genuine radial/ angular eigenfunctions and the physical horizon flux.

## Verification boundary

RotatingLQGCloudModeBifurcation.lean certifies finite rational angular sign and complex-pair matching algebra, and the strict real-frequency detuning and imaginary growth signs. The actual singular ordinary differential analytic continuation, Wronskian Green differentiation, Hellmann–Feynman integrals and implicit-function root are reasoned analytically here and not claimed already kernel-checked. This is an original extension of the prior physical spectrum packet, not a parameter-only scan; no full build, no claim of priority or entire theory refutation.