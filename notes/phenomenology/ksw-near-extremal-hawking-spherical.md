[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Uniform near-extremal Hawking s-wave luminosity of the actual KSW effective vacuum

## Physical scope

Use the exact static outer exterior metric of Kelly–Santacruz–Wilson-Ewing [arXiv:2006.09302](https://arxiv.org/abs/2006.09302), Eq.4.16–17, with fixed polymer area scale γ²Δ. Consider ordinary minimally coupled massless scalar test fields and standard stationary Hawking thermal factor using the actual outer Killing-horizon temperature. We prove the exact joint low-frequency / near-extremality transmission coefficient in the spherical mode and its resulting thermal luminosity asymptotic. It is important that the alleged Schwarzschild low-frequency expansion at a fixed mass is not simply extrapolated through the degenerating near-extremal throat: we prove uniformity on the actual family. The result yields infinite limiting approach to extremal mass in the **specified spherical-mode-only adiabatic evaporation ODE**; it does not by itself bound all angular Hawking modes, prescribe a microcanonical spectrum, establish an actual stable remnant state of full LQG, or justify stationary semiclassical evaporation for Planckian masses. This is not a literature correction.

## 1. Actual metric and temperature

Use geometrized mass M>0 and x=r/M, α=4γ²Δ/M², F_α=1−2/x+α/x⁴. As before α_e=27/16, outer horizon H=x_H>3/2, δ=H−3/2, α=H³(2−H). At the true extremal M*=2γ√Δ/√α_e, H*=3/2. The exact horizon relation gives
\[
 \alpha_e-\alpha=(9/2)\delta²+4\delta³+\delta^4 .
\]
At fixed γ²Δ the parameter at M=M*+m satisfies α_e−α∼2α_e m/M*, hence δ²∼(3/4)m/M*. With p=x²F one has p'(H)=4δ. The actual Hawking surface gravity and temperature are
\[
 \kappa_H=\frac{F'(H)}{2M}=\frac{2\delta}{MH²},\quad
 T_H=\frac{\kappa_H}{2π}.
\]
This uses the actual static Killing field with unit asymptotic normalization. Thus \kappa_H²∼16m/(27 M*³), while the actual areal horizon radius r_H=M H tends to r_e=3M*/2. With G=c=\hbar=k_B=1 these are radiation units; restoring physical mass conversions changes constant units but not the power.

## 2. True spherical wave equation and uniform joint limit

Let s be dimensionless true tortoise coordinate ds/dx=1/F, normalized s=0 at fixed x=R>2 outside the horizons. The physical radial mode of the ordinary minimal scalar, with u=x\phi, frequency k=M\omega, satisfies
\[
 \left[-d²/ds²+V_\alpha(s)\right]u=k²u,\quad
 V_\alpha=F_\alpha F_{\alpha,x}/x .
\]
For all strict nonextremal outer exteriors F'>0: F_x=2/x²−4\alpha/x⁵, and H³>2\alpha follows from H>3/2 and α=H³(2−H). It also holds on x>3/2 at the extremal limit. Thus V≥0. The physical two asymptotic radial channels for the exterior scattering problem are ingoing at the true future horizon s→−∞ and outgoing/incident at infinity s→+∞. There is a positive-frequency conserved radial flux and |T|²=Γ≤1.

We establish \|V_\alpha-V_{\alpha_e}\|_{L¹((1+|s|)ds)}→0 as α→α_e from below. Smooth convergence on compact s intervals follows from the normalized coordinate ODE dx/ds=F_\alpha(x) on the actual exterior and smooth parameter dependence there. At positive infinity the usual F→1 and F'=O(x^-2) are uniform near α_e; s=O(x+\log x) and V ds=F'/x\,dx=O(x^-3)dx. Thus the weighted far-tail integral is uniformly small as the matching point increases.

At the degenerating horizon, the weighted estimate uses the actual monotonicity of F rather than a bound on a tortoise interval length. Let x_S=x_\alpha(−S), which tends to the extremal counterpart for fixed S and tends down to H as S→∞. Then
\[
 \begin{split}
 \int_{-\infty}^{-S}(1+|s|)V_\alpha(s)ds
 &=\int_H^{x_S}(1+|s(x)|)F'(x)/x\,dx\\
 &\le \frac{(1+S)F(x_S)}{H}
          +\frac1H\int_H^{x_S}\frac1{F(y)}
                       \int_H^y F'(x)dx\,dy\\
 &=\frac{(1+S)F(x_S)+x_S-H}{H}.
 \end{split}
\]
The interchange is justified by nonnegative quantities. This captures a whole long throat and also works at the double horizon. To see its RHS is uniformly small in the **joint near-extremal** limit, choose x_0 slightly above H*=3/2. At fixed sufficiently large S_0 and α sufficiently close to α_e, x_\alpha(−S_0)<x_0; for all S≥S_0 the same inequality holds by monotonicity. Since F increasing,
\[
 S F(x_S)=F(x_S)\int_{x_S}^R\frac{dy}{F(y)}
 \le x_0-x_S+F(x_S)\int_{x_0}^R\frac{dy}{F(y)} .
\]
The last integral is bounded uniformly for α close to α_e at the fixed x_0>H*. First choose x_0-H* arbitrarily small and then S_0 large enough and α close enough that F(x_\alpha(-S_0)) is arbitrarily small. This proves joint tail tightness, hence the claimed weighted L¹ convergence by compact convergence. In particular there is no hidden divergence in the first moment of the s-wave scattering potential as the extremal throat opens.

For real k≥0 define true Jost solutions \(f_-(s,k)\sim e^{-iks}\) at −∞ and \(f_+(s,k)\sim e^{iks}\) at +∞. The exact Volterra equation on the negative half-line for f_- has free term e^{-iks} and kernel \sin[k(s-u)]/k multiplied by V_\alpha(u), with |kernel|≤s-u≤|u| for u≤s≤0 and the k=0 value s-u. The positive half-line equation for f_+ is analogous. The weighted L¹ convergence just proved supplies uniform integrable kernel bounds; Volterra iteration gives factorial majorants. Therefore f_-(0,k),f_+(0,k), and their first derivatives (cosine kernel's bound ≤1) are jointly continuous as (α,k)→(α_e,0). This proves joint continuity of their actual Wronskian at zero, despite nonuniform coordinate throat length.

The exact zero-frequency solutions can be found on the geometry itself:
\[
 f_-(s,0)=x(s)/H,\qquad
 f_+(s,0)=x(s)\int_s^\infty \frac{du}{x(u)^2}.
\]
They solve \(-f''+Vf=0\) because x_{ss}=F F_x=Vx. The first tends to 1 at the horizon with derivative 0 (also on the extremal double horizon); the second tends to 1 with derivative 0 at infinity. Their Wronskian is exactly W(f_-,f_+)=-1/H, with no hidden zero-energy resonance; in particular its limiting extremal value is nonzero. The physical transmission amplitude at k>0 has modulus |2ik/W| by standard Jost flux normalization. Consequently
\[
 \frac{\Gamma_0(\alpha,k)}{4H_*² k²}\longrightarrow1
       \quad\text{as }(\alpha,k)\to(\alpha_e,0)
\]
jointly, without a restriction on their relative rates. Rewriting in physical frequency,
\(\Gamma_0(M,\omega)\sim4r_e²\omega²\) uniformly in the joint M→M*+,ω→0 limit. This is the actual KSW geometry's spherical greybody coefficient; neither a zero-frequency expansion at fixed nonextremal mass alone nor a numerical fit has been used.

## 3. True spherical Hawking luminosity asymptotic

In standard stationary Hawking radiation for one ordinary massless scalar, the l=0 contribution to the radiated energy per unit asymptotically-normalized time is
\[
 \mathscr P_0(M)=\frac1{2π}\int_0^\infty
        \frac{\omega\,\Gamma_0(M,\omega)}{e^{\omega/T_H}-1}\,d\omega .
\]
The spherical degeneracy is one. By the exact joint limit, at each fixed positive z as M→M*, Γ_0(M,T_H z)/T_H²→4r_e² z². For sufficiently small M−M* and ω below a fixed small cutoff, Γ_0≤C ω² uniformly by the same nonzero Wronskian bound. Thus the rescaled integrand is dominated by a constant times z³/(e^z−1). Beyond the fixed physical-frequency cutoff, use Γ_0≤1 and exponential suppression; after division by T_H⁴ its entire contribution tends to zero. Dominated convergence proves
\[
 \mathscr P_0\sim (2π³/15)r_e² T_H^4
         = r_e²\kappa_H^4/(120π).
\]
Using r_e²=(9/4)M*² and the actual temperature relation from §1 gives the exact mass-excess asymptotic
\[
 \boxed{\displaystyle
    \mathscr P_0(M)\sim \frac{8}{1215π}\,\frac{(M-M*)²}{M*^4}
 }\qquad(M\downarrow M*).
\]
All constants here use the source's metric normalization and units G=\hbar=c=k_B=1. This is a physical thermal spherical flux computed by exact joint scattering asymptotics, not the Stefan–Boltzmann replacement of the whole angular spectrum.

If one considers the specified mass-loss equation dM/dT=−\mathscr P_0(M) **with this spherical sector as the only evaporation channel**, the result gives \(m(T)\sim(1215π/8)M*^4/T\) as T→∞, with m=M−M*. Indeed d(1/m)/dT→8/(1215π M*^4); the time integral ∫ dm/\mathscr P_0 diverges quadratically near zero. Thus this controlled model never reaches its extremal mass at finite asymptotically normalized time. We do not infer the same statement for an unrestricted sum over angular modes or for a genuinely coupled quantum evaporation history. The calculation establishes a definite positive partial radiated power and its vanishing rate; a total flux upper estimate, dynamical backreaction, and physical validity of a quasi-static Planck-scale extremal state remain separate questions.

## Verification boundary

KSWNearExtremalHawkingSpherical.lean checks finite exact polynomial horizon split, temperature-slope arithmetic, zero-energy Wronskian normalization and thermal coefficient algebra. The actual weighted tortoise potential convergence, joint Jost/Wronskian continuity, dominated thermal integral and spherical-only evaporation conclusion are analytical proofs on the given effective geometry, not claimed fully formalized by the finite leaf. No full build, no paper correction.