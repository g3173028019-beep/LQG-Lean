[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual coupled scheme-B continuum clock: transverse quantum geometry response and the universal leading log-volume drift of the full outgoing inhomogeneous state

The genuine original full noncompact scheme-B continuum channel has exact constraint C_log=−d[p_r(p_u+p_w)+p_u p_w]+A_*e^(2r)H0+B_*e^(−2r)(p_u+p_w)²Hint, retaining all original inhomogeneous Fock modes and the actual source constants. Its regular zero-shell log-θ-triad clock already has exact all-mode Bessel propagation, positive outgoing state and true quantum energy concentration. Here use the transverse canonical degrees of freedom rather than treating them as frozen background parameters: derive their actual quantum relational response to the Fock clock Hamiltonian, including a uniform conditional geometry law at the small-triad endpoint. This is a result on the established genuine continuum physical channel and its actual prepared asymptotics. The full fixed discrete state's θ transfer is not inferred.

## 1. Exact source transverse canonical coordinates and physical generator

In the actual continuum log variables r=log λθ, u and w the shifted log angular triads, set
```
S=s+t, D=s−t, U=(u+w)/2, V=(u−w)/2.
```
The canonical momentum term is s u+t w=S U+D V, so U,V are the true transverse log geometry coordinates conjugate respectively to S,D. Work on a compact physical transverse support in the negative S branch, away from zero. The previously established physical coarea norm is proportional to ds dt/(d|S|) times the Fock norm. With its exact positive square-root weighting absorbed into the wave section, use the unitarily equivalent physical representation L²(dS dD;F_bal). Constants in the measure are immaterial. In this representation the affine observable
```
Λ=i(S∂_S+1/2)
```
is self-adjoint on the standard dilation domain of the S<0 half line (after the unitary change to log|S| it is i∂_log|S|). It is the symmetrized S times its true conjugate U in the physical normalization. V=i∂_D is self-adjoint, and commutes with Λ. We may also use U=i∂_S on the full Lebesgue S-line as the ordinary Fourier-coordinate PVM; its compression to the selected sign sector is a positive joint coordinate POVM with V. On the compact support away from S=0 all actual states considered below lie in both derivative domains, avoiding any implication that U has a self-adjoint realization preserving a single half line. These are explicitly chosen canonical relational readouts in the established physical normalized representation, not the unweighted later discrete slice coordinates.

The exact sign S<0 physical generator from the original source is
```
H_r(S,D)= a(S) τ H0 + b(S)/τ Hint + S/4 − D²/(4S),
τ=e^(2r), a=−A_*/(d S)>0, b=−B_* S/d>0, ab=1/2.
```
The last scalar term is st/S from the true source −d st part of C_log. In particular the geometry parameters S,D are conserved momenta, but their conjugate spatial log coordinates have nontrivial quantum dynamics because H depends on these momenta. The derivatives on the actual common Fock D(H0) graph domain are
```
∂_D H_r = −D/(2S),
S∂_S H_r = −aτ H0+b/τ Hint+S/4+D²/(4S),
∂_S H_r = (−aτ H0+b/τ Hint)/S + 1/4 + D²/(4S²).
```
All exact source couplings retained. In particular the sign of the free term reverses in the S response and must not be replaced by the total clock energy.

## 2. Actual quantum relational derivative identity on outgoing states

Let ψ(r0,S,D)=F(S,D) Ω_out(τ0;S), with smooth compact F supported in S<0 away from zero, normalized, and the genuine outgoing state constructed from the critical Bessel modes. Choose its initial smooth phase by positive real overlap of each squeezed pair with the free vacuum. This initial Hilbert section is differentiable in the transverse parameters: at fixed τ0, high-m pair squeezing parameters are O(m^-2) and their first S derivative O(m^-1), by the differentiable large-x Hankel expansion and x=k_m(S)τ0. For all modes on a compact S support the local squeeze parameter has modulus uniformly less than one (for the finitely many low modes by continuity, and for high modes by decay). The normalized geometric pair vacuum depends differentiably on its squeeze parameter with bounded norm derivative there. Across infinitely many pairs the derivative norms are square-summable, and the scalar phase inner product contributions are summable by Cauchy–Schwarz of the squeeze and its derivative. Thus the product state is norm differentiable with respect to S on this compact support. D dependence is solely F. The true initial outgoing section is locally bounded in D(H0) by its previous actual finite-τ energy graph estimate. In particular ψ(r0) is in the domains of Λ,U,V.

The true finite-r clock propagator U_(S,D)(r,r0) is the established common-domain unitary; parameter derivatives of H_r are graph-bounded and continuous on every compact physical parameter/clock interval. Differentiating the actual propagator by Duhamel on D(H0) gives, for our states,
```
U(r,r0)^* Λ U(r,r0)ψ_0
  = Λψ_0 + ∫_(r0)^r U(t,r0)^* S∂_S H_t U(t,r0)ψ_0 dt ,
```
and likewise U and V with ∂_S H_t and ∂_D H_t. This identity follows from the strong parameter difference quotient of the propagator: at fixed compact times apply the exact parameter-dependent Duhamel formula to the preserved D(H0) vector section, where ∂H is graph-bounded; graph-continuity and local uniform graph propagation yield its strong integral limit. Initial section derivatives are as above, so the resulting identities hold on the actual vector domains. There is no need to form H0 Hint or Hint H0. In particular the relative log geometry response is **exact**:
```
V_Heis(r)ψ_0 = [V−(r−r0)D/(2S)] ψ_0 .
```
It is independent of the Fock state (a scalar st coefficient), not an imposed classical approximation. The affine and sum responses, by contrast, involve the actual evolving Fock operators.

## 3. Sharp small-triad geometry law from true all-mode energy fluctuations

Write δ=a(S)τ/2 and the true constant C_H from scheme-b-gowdy-critical-clock-energy-law.md:
```
〈H0〉=(1+o(1))/(16δ²),
〈Hint〉=−log(1/δ)+C_H+o(1),
Var(H0)=O(δ^-3), Var(Hint)=O(δ).
```
These actual outgoing-state results are uniform when S is in the chosen compact support, since a,b are bounded above and below and the functions depend only on δ. Let G_r=S∂_S H_r. Its actual expectation conditional on S,D is
```
τ 〈G_r〉 = b[log τ+log(a/2)+C_H−1/2]+o(1).
```
Indeed the free sign is negative, and a τ²〈H0〉→b/2. The scalar transverse terms times τ vanish. Integrating in the real physical r clock, dr=dτ/(2τ), its deterministic response I_Λ(r,S,D)=∫_(r0)^r〈G_t〉dt satisfies uniformly
```
τ I_Λ = (b/2) log(1/τ) − (b/2)[log(a/2)+C_H+1/2]+o(1).
```
This uses the exact antiderivative ∫(log τ+c)/τ² dτ=−(log τ+c+1)/τ and the uniform o(1) term; after multiplying by τ the integrated error tends to zero by splitting at a sufficiently small fixed cutoff. The analogous U response is I_U=I_Λ/S.

This is not merely a mean law. By the exact state second moments, the norm of centered G_r on the actual outgoing state is at most
```
aτ √Var(H0)+(b/τ)√Var(Hint) ≤ C τ^−1/2 ,
```
uniformly on the compact support (no product moment assumed). In the true Duhamel derivative identity subtract the conditional deterministic response and apply Minkowski using unitarity and preserved S,D packet. The integral of this estimate between r0 and r is O(τ^-1/2), because dr=dτ/(2τ). Initial derivative norms are finite. Consequently in the **actual evolved physical state**,
```
|| [τ Λ − (b(S)/2)log(1/τ)
      +(b(S)/2)(log(a(S)/2)+C_H+1/2)] ψ(r) || →0 .
```
The centered stochastic error after τ scaling is O(√τ), plus deterministic o(1). Division by S yields the corresponding U statement with b(S)/S in place of b; all inverse factors are bounded on the support. Since b(S)/S=−B_*/d on the negative branch, the canonical log sum has an especially strong universal leading law:
```
||(τ/ log(1/τ) U + B_*/(2d)) ψ(r)|| →0.
```
For the true centered log volume x=r+u+w=r+2U this gives
```
(τ/log(1/τ)) x → −B_*/d
```
in measurement L²/probability (under the explicitly normalized physical-coordinate readout; r is deterministic). Both shifted angular log-triad coordinates have the same leading value −B_*/(2d) after this scaling, since the difference V grows only linearly in r. This separates a genuine strong common angular/log-volume drift induced by the actual inhomogeneous Hamiltonian from the bare external r clock geometry. It does not prove a statement about absolute unshifted volume of one fixed original discrete vector, because the proven underlying continuum channel shifts log volume to large original labels before any fixed-r limit.

## 4. Actual joint spectrum of the invariant affine and relative readouts

The bounded-support multiplication B(S,D)=b(S)/2 and R(S,D)=−D/(2S) are functions of the original conserved transverse momenta. The previous identities yield state-vector deviations
```
||[(τ/log(1/τ))Λ−B] ψ(r)||→0,
||[V/r−R] ψ(r)||→0.
```
Norm convergence on one vector alone would not automatically compare spectral distributions of noncommuting observables. Here one can check the requisite stronger statement directly. For any real bounded interval of ξ and any fixed linear combination L=q B+p R, multiplying the initial smooth compact F by exp(iξ L) remains an admissible packet of the same type, with uniformly bounded initial derivative graph norms on compact ξ intervals. The same two estimates therefore hold uniformly on exp(iξ L)ψ(r) (multiplications commute with the fibrewise evolution). The commuting self-adjoint pair (τΛ/log(1/τ),V/r) has a self-adjoint linear combination for each q,p by their independent dilation/translation representations. Apply the exact Duhamel comparison of its unitary exponential against that of multiplication L, using the norm estimates on exp(iξ L)ψ(r). Their joint characteristic functions converge to
```
∫ |F(S,D)|² exp{i[q b(S)/2−p D/(2S)]} dS dD .
```
Thus the genuine joint physical affine-log and relative-log scaled spectral law converges weakly to the pushforward of the original conserved transverse packet by (b(S)/2,−D/(2S)). The related common log U leading law is the universal constant above. This is a full quantum wavepacket statement, not a product of assumed independent Fock averages or a trajectory fitted to a scalar geometric ensemble.

## 5. Original prepared geometry detector, not merely the abstract affine coordinate

The unweighted local reference zero wave from the genuine fixed-r spectral filters is proportional to U_(S,D)(r,r0) f(S,D)/|S| in the original dS dD dr measure, as established by the exact Fourier zero-root change of variables. In terms of our unitary physical-normalized amplitude F this has the section F(S,D)/√|S| (an overall constant independent of the transverse momenta is irrelevant). Thus the ordinary **conditional local-coordinate distribution** recovered by the actual discrete spectral preparations in a finite r window corresponds to the smooth compact physical packet with amplitude
```
F_loc(S,D)=[F(S,D)/√|S|] / ||F/√|S||.
```
This explicitly distinguishes the raw conditional geometry readout from the physical coarea-normalized affine representation, instead of silently identifying their momentum weights. The local conditional section has the same exact outgoing propagation. Our universal leading common-log-volume law is independent of F and therefore unchanged for F_loc. The relative-coordinate law retains the explicitly weighted |F_loc|² distribution of −D/(2S), not a presumed equality of the two normalization conventions.

To connect to the genuine original discrete detector, at any fixed finite negative reference clock window [R−Δ,R+Δ] (R<−Δ), use the bounded multiplication test of
```
Z_j(r,m)=exp(2r)/(−2r) · (log m−X_j),
W_j(r,λσ,λδ)=[log λσ−log λδ]/(2r).
```
These are actual functions of the original geometric labels in the source preparation I_j, with r=log λθ fixed without a shift and X_j exactly its prescribed large-volume center. Indeed Z_j samples x τ/log(1/τ), and W_j samples V/r. The prior actual source sampling estimates transfer any bounded continuous test of these variables on that fixed clock window, using compactly supported coordinate approximation and the proven uniform norm bound. The genuine positive spectral filters give its local physical wave and conditional normalized probabilities (select a preparation sequence at each fixed window as in the previous full-source theorem). The continuum conditional norm per r is constant by fibrewise unitarity, and the above norm/characteristic-function estimates are uniform as r tends to minus infinity on this escaping fixed-width family of windows (all bounds depend on r only through τ→0 and r→−∞). Therefore taking the original source/spectral/local limits at each fixed window first, and subsequently R→−∞, gives for these original bounded geometric detectors the limiting joint law
```
(Z_j,W_j) ⇒ (−B_*/d, −D/(2S)),   (S,D) distributed with |F_loc|² .
```
For Z_j the deterministic value follows by the exact centered volume identity x=r+2U and the L² concentration already proved. The joint with W_j follows by the same bounded Fourier-Cauchy/characteristic argument, or the deterministic first-component concentration and the relative-coordinate law. This is an actual ordered-limit prepared source geometry probability statement in the genuine noncompact counting Hilbert space, with explicit centering X_j; it is not a new fixed-discrete-state endpoint claim or a uniform exchange of source scaling with r→−∞.

## Scope

The exact geometry response, norm concentration and limiting joint spectral distribution concern the true coupled all-mode continuum physical zero channel of the original scheme B. They incorporate the original inhomogeneous matter interaction in the **geometry** response and respect the physical coarea normalization. At fixed finite clocks the previous genuine original discrete preparations give the continuum physical waveform and bounded geometric and Fock readouts; no claim is made about uniform simultaneous source scaling at the endpoint or direct implementation of the affine derivative as a bounded original discrete observable without its own proof. The logarithmic triad clock is not assumed proper time. Neither a nonlinear 4D spacetime backreaction nor a continuation of the full discrete constraint beyond the endpoint is asserted. Lean checks exact canonical change, source coefficient signs and universal log drift algebra; parameter differentiation, actual variance-based Duhamel estimates and limiting spectral law are analytical.
