[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact s-wave transmission bound exposes a nonuniform low-frequency extrapolation in covariant EMG Hawking evaporation

Primary source [Belfaqih, Bojowald, Brahma, Duque, arXiv:2602.11828v1](https://arxiv.org/html/2602.11828v1), 12 Feb 2026, especially its actual vacuum metric Eq. (60) from covariant EMG Eq. (30)/(32), its minimally coupled scalar Eq. (43), decreasing holonomy parameter λ(r)=√Δ/r in §5.1.2, truncated greybody Eq. (210), energy loss Eq. (299)–(300), Fig. 4 and §6.4, and conclusion §7. The 2025 PRL article doi:10.1103/t6q4-4l77 uses the same basic evaporation mechanism. Their source identifies a static-thermal flux minimum around M≈0.15√Δ as suggesting a remnant, and explicitly cautions that the Planck-scale effective description breaks down. We test the *mathematical extrapolation of their same static metric, minimally coupled test scalar and canonical thermal flux integral*, not full quantum evaporation or another black-hole model. On the exact radial scattering problem, prove that the formal thermal luminosity is strictly positive at every finite M and **diverges at least as 1/(M√Δ) as M→0**. The truncated formula instead tends to zero. The exact result does not assert a physically reliable small-mass endpoint, and it is not applicable to an independently imposed energy-conserving cutoff ω≤M or to microscopic quantum corrections to the metric or emission scheme.

## 1. Exact minimal radial operator and physical probability

Set b=2M>0, D=√Δ>0, hold D fixed as in the source's choice of decreasing λ, and use x=r areal radius. The source chooses its constant-χ branch with χ0=1 for λ∞=0, so actual exterior metric is
    ds²=−f dt²+dr²/(f h)+r² dΩ²,
    f=1−b/r, h=1+D² f/r², r>b.
This is their Eq. (60) and agrees with their generic metric Eq. (41). Introduce the exact tortoise s, dr/ds=g(r)=f√h. Then s covers R with horizon s→−∞ and infinity s→+∞. The physical minimal massless Klein–Gordon radial equation for l=0 and mode u=r φ is exactly
    u_ss + (ω²−V_0)u=0, V_0=r_ss/r=g g_r/r.
This follows either by direct separation of the covariant wave equation (their Eq. (43)) or by the standard radial area conjugation; no approximate potential is used. With q=r_s/r=g/r ≥0, V_0=q_s+q². The potential is real and, for fixed M>0, integrable in s; near horizon g∼(r-b)/b and g_r finite, while the outer bound below proves integrability at infinity. Hence unit-flux scattering at nonzero ω is well defined by convergent plane-wave interaction-picture ODEs and conserved Wronskian current. Let Γ_0(ω;b,D) be the **probability** of absorption, the physical flux ratio |t|² (where t is the transmission amplitude). For any real potential of this kind, the transfer matrix in an orthonormal incoming/outgoing plane wave basis has SU(1,1) form with |α|²−|β|²=1 and Γ_0=1/|α|². This follows by matching a solution with one-sided purely incoming horizon behavior to the two exterior waves; the cross-normalization of the Wronskian is identical at both asymptotic ends. In particular Γ_0≥||T||^-2 when T is the exact transfer matrix, and 0<Γ_0≤1.

## 2. Exact inner transfer bound independent of the strong potential

Instead of estimating ∫ |V_0| over the whole exterior (a very large number for small M), use the exact factorization on the inner radial interval b<r≤R. Introduce the complex two-component canonical system
    v=(u_s−q u)/(iω),
    u_s=q u+iω v,
    v_s=iω u−q v.
Both equations follow from V_0=q_s+q², not a WKB approximation. The matrix A=[[q,iω],[iω,−q]] has Hermitian part diag(q,−q). Thus for the Euclidean norm of (u,v),
    d||Y||²/ds ≤ 2q ||Y||².
The propagator and its inverse between two s slices are bounded by exp(∫q ds), since the Hermitian part has both eigenvalues bounded by q. In a plane-wave interaction picture the infinite horizon endpoint is legitimate: q(r)=g/r, q→0 at r=b, and its integral is finite on the inner interval. The unitary free transformations to asymptotic plane-wave basis therefore leave the same bound. Exactly
    ∫_(horizon)^R q ds = ∫_b^R dr/r=ln(R/b),
    ||T_inner||≤R/b.
No assumptions about the smallness of ω or Δ/r² were made.

## 3. Outer transfer bound and optimized intermediate radius

On the outer interval r≥R use ordinary oscillator variables Y_out=(u,p), p=u_s/(iω). Its exact generator is [[0,iω],[iω−iV_0/ω,0]], with Hermitian part of norm |V_0|/(2ω). Thus
    ||T_outer||≤ exp[(2ω)^−1∫_{s(R)}^∞ |V_0| ds]
              = exp[(2ω)^−1∫_R^∞ |g_r|/r dr] .
All estimates use physical tortoise s; asymptotic free phases are unitary. The change of variables at R is
    p=v+q u/(iω), ||T_match||≤1+q(R)/ω.

For r>b, 0<f<1, f_r=b/r², and √h≤1+D/r, √h≥D√f/r. Since g=f√h,
    |g_r|≤ f_r √h + f D²/(2√h) (f_r/r² +2f/r³)
          ≤ (b+D)/r² +3Db/(2r³).
Integrating gives
    ∫_R^∞ |g_r|/r dr ≤(b+D)/(2R²)+Db/(2R³).
Choose R=√(bD)>b for 0<b<D. For any fixed positive frequency band z0≤z=bω≤z1, the dimensionless estimates are
    ∫_R^∞ |g_r|/r dr ≤3/(2b),
    (2ω)^−1∫_R^∞ |g_r|/r dr ≤3/(4 z0),
    q(R)/ω=g(R)/(Rω)≤ b/(R z0)+bD/(R² z0)≤2/z0.
Thus the exact entire transfer is uniformly bounded from above by
    ||T||≤ (R/b)(1+2/z0) exp[3/(4z0)]
           = √(D/b) (1+2/z0) exp[3/(4z0)].
Using its flux normalization we obtain the explicit **nonperturbative** lower bound
    Γ_0(ω;b,D) ≥ c(z0) b/D,
    c(z0)=(1+2/z0)^(-2) exp[−3/(2z0)]>0,
for every 0<b<D, z0≤bω≤z1. The bound also holds at b=D by taking R→b from above (not needed for the limit). It is not claimed to be the optimal leading coefficient or even exact leading asymptotic; it is sufficient to exclude stronger-than-linear suppression in b/D on every such thermal band. It uses no Taylor expansion in D/b and no numerical integration of a narrow potential barrier. One may choose z0,z1 as small as desired but fixed, including the low dimensionless thermal-energy region; c is then small but strictly positive. The stronger bound needed for the conclusion is uniform in shrinking b at fixed z, not the familiar fixed-mass ω→0 absorption-area theorem.

## 4. Consequence for the original formal thermal luminosity

The source's surface gravity κ=1/(4M)=1/(2b) gives Hawking temperature T_H=1/(4πb). The physically normalized s-wave scalar luminosity associated with its Eq. (299)/(300) is
    L_0(b,D) = (2π)^−1 ∫_0^∞ Γ_0(ω;b,D) ω/(exp(4πbω)−1) dω .
Here Γ_0 is probability; the source writes |T_0|² in the thermal formula while defining T_0 as flux ratio in Eq. (210), so it appears to mix probability and amplitude notation. If T_0 is interpreted as amplitude, the above formula is the correct one. Restrict only to the fixed band z∈[z0,z1] (no factor from higher multipoles is needed). Exact positivity yields
    L_0(b,D) ≥ [c(z0)/(2π b D)] ∫_(z0)^(z1) z/(exp(4πz)−1) dz.
The integral is a positive finite number independent of b,D. Hence **L_0≥C/(bD)→+∞ as b→0 at fixed D** within this formal static thermal integral, with C>0. The usual upper bound Γ_0≤1 gives L_0≤C'/b²; exact asymptotic coefficient and power are not determined. If instead the source literally squares its already probabilistic flux-ratio expression in the integrand, the exact analogue with Γ_0² has the lower bound
    L_literal≥ [c(z0)²/(2π D²)] ∫_(z0)^(z1) z/(exp(4πz)−1) dz >0,
also excluding the claimed vanishing luminosity. The physical formula uses Γ_0, not Γ_0². The printed thermal density matrix Eq. (296) has a negative denominator for positive frequency, a likely normalization typo; its subsequent Planck integral has the usual positive denominator and is the one used here.

For any finite b,D>0, the exact real potential is short-range in s and the transfer finite on all ω>0 (above inner/outer estimates with an arbitrary R>b), so Γ_0>0. On compact mass and positive frequency intervals the same estimates give uniformly positive lower bound: choose R e.g. 2 times the maximum horizon radius and use the finite constants b,D,ω bounded away from zero. Consequently the same quasi-static thermal mass-loss ODE dM/dt=−L_0 cannot have a finite positive-mass equilibrium, and cannot asymptote to a positive remnant mass in infinite time. In the small-mass extrapolation L_0≥C/(2M D) even gives (M²)'≤−C/D, so it reaches the boundary M=0 in finite *formal* evolution time if no other physics intervenes. This is a statement about the mathematical ODE derived from the prescribed thermal approximation, not about an actual fully back-reacting solution or the endpoint of LQG.

## 5. Where the source extrapolation fails and scope of disagreement

The source Eq. (201)–(210) uses a binomial expansion in Δ/r² times f and keeps terms through Δ²/M⁴ in the matched low-frequency coefficient. The expansion parameter D² f/r² achieves its exterior maximum at r=3M, equal to Δ/(27M²), by elementary differentiation. At its proposed mass scale M_r≈0.15 D=3D/20 this maximum is exactly 400/243>1. The ordinary Taylor series of (1+x)^(-1/2) about x=0 therefore does not even converge pointwise near r=3M at that mass, and the truncation is uncontrolled. Its near-horizon local small parameter is small arbitrarily close to r=b, but the matching integral samples the exterior too. The source §5.1.2 gives approximate coefficients via these expansions; §6.4 then uses them to predict the Planck-scale flux profile. The source's fixed-M, leading low-frequency absorption area statement is not challenged.

Explicitly its Eq. (210) in our b,z,D variables is
    Γ_trunc = 4 z²/[(1−z²)²+z² a(b)²],
    a(b)=1+Δ/(12M²)−3Δ²/(2560M⁴), M=b/2.
As b→0 with D fixed, |a(b)| grows like a positive constant (D/b)^4. For every nonzero z,
    Γ_trunc≤4/a(b)²=O((b/D)^8).
Thus its extrapolated integral indeed tends to zero like O(b^6/D^8) or faster if squared literally. But this conflicts with the exact proven Γ_0≥c b/D on any positive fixed z band, and with the exact lower bound on thermal luminosity. It is not merely a question of small numerical errors near a narrow local minimum. The mathematical small-mass prediction of suppressed-to-zero evaporation from the truncated formula is invalid for the original exact static radial model. A local positive minimum of the exact luminosity at some intermediate mass has neither been ruled out nor established; such a minimum alone could not imply a stable finite-mass endpoint under the same thermal ODE.

The source explicitly notes in §7 the limitations of semiclassical effective geometry when horizon fluctuations become comparable to the mean. We respect that limitation. In particular a physical energy-conserving microcanonical or tunneling treatment at tiny M could prohibit emission energies ω>M (our fixed thermal band has ω~1/M); then the source's canonical integral 0→∞ would no longer apply and the lower bound on its full integral would not decide such a different theory. No statement is made here about nonminimal coupling, full gravitational perturbations, a full back-reacted solution, a black-to-white transition, or the physical Planck-scale end of evaporation in LQG. The result is an exact mathematical correction to the minimal-scalar thermal remnant extrapolation using its own metric, exact radial wave equation and thermal integral.

## Proof status

EMGHawkingUniformFlux.lean checks finite rational identities behind the factorized mode pair, split radius and Taylor-size criterion. The operator transfer bound, conserved scattering normalization, positive luminosity and formal small-mass asymptotic lower bound are analytic. They do not assume any unverified high-frequency numerical data. No full Lean PDE or scattering theorem is claimed, and no global project build used.
