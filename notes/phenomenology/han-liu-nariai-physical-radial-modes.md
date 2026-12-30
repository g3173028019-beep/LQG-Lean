[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact constrained all-radial-mode stability of the covariant Han–Liu Nariai core, with the published oscillation recovered and one third-mode correction

Continue the original 4d spherical Han–Liu effective Hamiltonian (20), full local PDE (130)–(133), and diffeomorphism constraint (102), [arXiv:2212.04605v1](https://arxiv.org/html/2212.04605) 08 Dec 2022, published [PRD 109,084033 (2024)](https://doi.org/10.1103/PhysRevD.109.084033). The prior han-liu-covariant-physical-radial-characteristics.md established exact physical radial characteristic and found the expanding Nariai stationary root. Here derive the **actual gauge-invariant radial area perturbation** of that exact core for arbitrary radial Fourier modes. It is a massive scalar on an expanding dS₂ factor with positive mass, stable all-mode energy evolution and damped oscillatory late time. The exact derived oscillation frequency and damping match the source's numerical Killing-ansatz fits. One extra real mode in the source's unconstrained Killing-ansatz linearization is not a physical constraint-satisfying mode on that ansatz. These results are local linear perturbations of an exact stationary model sector; they do not settle nonlinear stability, full exterior-to-core evolution, or stability of the distinct negative-characteristic-speed sectors.

## 1. Actual full PDE reduced on the exact stationary expanding core

Let d=√Δ (β=1 as in source §7); U=d ζ₂/2, V=d ζ₁/4, ξ,ψ as previously. Write W=U+V, s=sin U, c_u=cos U, c_v=cos V, C_s=c_v−c_u. The branch is the unique exact stationary root with U∈(2.3,2.4), V=−arcsin(s/2), satisfying
    s+2 sin V=0,   W s=4c_v−c_u−3=2d²/r₀²,    h=1/a₀=s/(2d)>0.
Take the homogeneous flat-slicing dS₂×S² representative ξ₀=h t+ξ_*, ψ₀=log r₀, U,V constant. A time-independent radial-coordinate term in ξ₀ is allowed and does not change the local solution; in the stationary Killing chart it is −h x+constant. The full background solves original PDEs, not just the reduced z-ODE.

Denote physical variation q=δψ, f=δU, g=δV, and k_r=δξ (not a Fourier wave number). Because ψ₀ has no spatial dependence, q is invariant under radial coordinate gauge in the physical mimetic time gauge. The exact linear diffeomorphism constraint on an inhomogeneous mode is
    ∂x D₀=0,        D₀=g+f/2+W q .
The overall nonzero factor in the actual δC_x is −e^(ξ₀+2ψ₀)/(Gd). Thus for every nonzero spatial Fourier mode the required constraint is D₀=0. Spatially constant D₀ may be allowed by the spatial constraint on a globally homogeneous perturbation; this special case is considered separately below.

The full linearized physical evolution around homogeneous ξ₀ is exactly
    q̇=−c_u f/(2d)−c_v g/d,
    ḟ=2d e^(−2ξ₀) q''−2d q/r₀²−h f+2W c_v g/d,
    ġ=−d e^(−2ξ₀) q''+W c_u f/(2d)−h g,
    k̇_r=c_u f/(2d).
These follow directly from differentiating the original PDE; the background relation s+2sin V=0 is used. In a radial reparametrization where ξ₀ has x-dependence only, replace q'' by q''−ξ₀' q' in the ḟ,ġ gradient terms and keep the same coefficient; the scalar radial wave operator below then transforms covariantly under that spatial change. In particular all gradient terms cancel in
    Ḋ₀ = −h D₀,
by using d/r₀²=W h. This also reproduces time independence of the actual linear local diffeomorphism constraint after including its e^ξ₀ density factor.

For D₀=0 set g=−f/2−W q. Define B=W c_v/d and a=C_s/(2d)>0, so
    q̇=a f+Bq,
    ḟ=2d e^(−2ξ₀) q''−(h+B)f−(2d/r₀²+2W² c_v/d)q .
Eliminating f yields the exact closed gauge-invariant **physical areal perturbation equation**
    q̈+h q̇−C_s e^(−2ξ₀) q''+M² q=0,
    M²=−c_u[1/r₀²+W² c_v/d²] .
For coefficient verification, before using the stationary identity h W c_v/d=c_v/r₀² one obtains mass C_s/r₀²−W² c_u c_v/d²−h W c_v/d, which reduces to the displayed expression. All constants are exact functions of the stationary root from the original Hamiltonian. This is not a phenomenological fluid guess or the metric's tensor GW mode; it is the physical propagating radial scalar of this spherical mimetic model, observed through a perturbation of the physical sphere area 4πe^(2ψ). The elementary light-cone speed √C_s>1 was proved in the earlier note; it is compatible with positivity of M² and stable evolution on this branch.

On the proved stationary bracket c_u<−0.665, c_v>0.926, W>1.9. Thus M²d²>0.665·1.9²·0.926>2, whereas h²d²/4≤1/16. Consequently M²>h²/4 strictly without any numerical eigenvalue inference or numerical long-time black-hole integration.

## 2. Exact all-Fourier-mode solution and uniform future linear energy decay on this core

Put ξ_*=0 for a convenient radial coordinate (constant scale can instead be absorbed into the Fourier momentum). For each physical radial Fourier mode of wave number k,
    q̈_k+h q̇_k+[M²+C_s k² e^(−2h t)] q_k=0.
In conformal time η=−e^(−h t)/h, this becomes
    d²q_k/dη²+[C_s k²+M²/(h²η²)] q_k=0.
This is the exact inverse-square Bessel equation. For k≠0 its independent solutions are √(-η) times Hankel functions H^(1,2)_(iσ)(√C_s |k| (-η)), where σ=√(M²/h²−1/4)>0. These span the complex solutions (real perturbations can be formed from appropriate real combinations). The homogeneous constrained k=0 equation has exact solutions e^(−h t/2)cos(ωt), e^(−h t/2)sin(ωt), with ω=√(M²−h²/4); for each fixed nonzero k the same late-time damping and oscillation follow from the small-argument imaginary-order Bessel powers. The oscillation frequency is a proper mimetic-time physical frequency at fixed comoving radius, not an arbitrary z reparametrization.

There is a particularly simple exact stability estimate uniform in all spatial frequencies, including the very high continuum modes on this positive-speed branch. For regular reference time t_i define w=e^[h(t−t_i)/2] q and Ω²=M²−h²/4>0. Then every mode solves
    ẅ_k+[Ω²+C_s k² e^(−2h t)] w_k=0 .
Its positive oscillator energy
    E_w(t,k)=1/2 (|ẇ_k|²+[Ω²+C_s k² e^(−2h t)]|w_k|²)
satisfies
    ∂t E_w(t,k)=−h C_s k² e^(−2h t)|w_k|² ≤0 .
The physical area-mode energy E_q=1/2(|q̇_k|²+[M²+C_s k² e^(−2h t)]|q_k|²) is uniformly equivalent to e^[−h(t−t_i)] E_w(t,k) with constants depending only on positive h,M,Ω and not on k or t. This follows from ẇ=e^[h(t−t_i)/2](q̇+hq/2) and fixed positive ratio Ω²/M². Hence
    E_q(t,k) ≤ C_* e^[−h(t−t_i)] E_q(t_i,k)
uniformly for t≥t_i. Fourier integration (or the periodic quotient Fourier sum) gives the same exponential energy decay estimate on the entire finite-energy perturbation space in the physical D₀=0 sector. Higher Sobolev weights independent of time may be included in that estimate. This is more than the fixed-frequency damped oscillation of the source's Killing ansatz. It is still a linear estimate, not nonlinear attractor control.

The other original metric perturbation satisfies δξ̇=c_u f/(2d) and f=(q̇−Bq)/a, so its time derivative decays in the same controlled physical norm. Its possible time-independent limiting profile is the residual spatial radial coordinate shift locally (since the background ψ,U,V are homogeneous); a spatially constant global radial length modulus on a periodic quotient is not claimed gauge-removable. Thus a convergence statement about area/momentum physical perturbations does not silently turn an arbitrary residual radial-coordinate function into a propagating instability.

For the special homogeneous zero spatial wave-number case, the radial derivative constraint permits nonzero spatially uniform D₀(t)=D_i e^[−h(t−t_i)]. Substituting g=D₀−f/2−Wq into the full equations gives
    q̈+h q̇−C_s e^(−2ξ₀)q''+M²q
      = − W c_v c_u D₀/d² .
With a spatially uniform D₀ this merely adds the homogeneous decaying particular solution
    q_part = [−W c_v c_u/(d² M²)] D₀(t).
The above stable constrained pair remains. This is why it matters to distinguish genuinely homogeneous perturbations allowed by the derivative constraint from a nonconstant Killing-ansatz mode.

## 3. Reproduction of the source's damped oscillation and exact correction of the third Killing-mode count

Bisection of the rigorously bracketed exact stationary branch, used only to compare to the published numbers, gives
    U≈2.333046875231042, V≈−0.370028349321111,
    h d≈0.361641862666947, M² d²≈2.97112270141362,
    M²/h²≈22.7176389355, ω d≈1.71418391434680,
    h d/2≈0.180820931333474 .
The source's §7.2 (154)–(157) for Δ=10^-2, so d=0.1, gives oscillatory decay coefficient 1.80821 and frequency 17.1418. They are recovered to displayed precision by the exact physical scalar perturbation equation, but now apply to the actual full radial field, not merely inference by fitting one numerically evolved stationary trajectory. The exponent in the Killing variable z=x−t indeed has leading behavior e^[h z/2] cos(ω z),sin(ω z) near z→−∞: in the stationary chart the spatial redshift gradient term in the q PDE carries e^(2h z), subleading relative to the constant coefficient time oscillator as z→−∞. The source's numerical real exponents h/2 and ω are correct. In the same paragraph after (157), its displayed symbolic identification e^(1.80821 z)=e^(z/a₀) should instead be e^(z/(2a₀)), since h=1/a₀≈3.61642 in that sample.

A more substantive constrained-mode point concerns the third real exponential e^(3.61642 z) in (154),(156), absent in (157), which arises from solving their linearized ordinary equations without separately imposing D=0. In the physical stationary core chart ξ₀=−h z+constant, the exact linear combination Ḋ₀=−hD₀ continues to hold (the gradient cancellation also removes the ξ₀' q' terms). In a Killing-ansatz perturbation of z alone this reads D₀'=h D₀, so D₀=C_D e^(h z). The actual radial linear constraint requires D₀'=0, not just D₀→0 towards the core. In fact its density factor e^ξ₀ cancels the e^(h z): for nonzero C_D, δC_x is a nonzero constant, so such a mode **violates the paper's original radial diffeomorphism constraint**, even though every relative metric variation may decay. This is not the spatially homogeneous physical perturbation D_i e^(−h t) of §2, which lacks x-dependence and has no nonzero constraint derivative.

The real-eigenmode sector with δU=0 is explicitly the nonzero D₀ mode. With D₀=0, the two physical decaying roots for q are h/2±iω in the asymptotic z equation; there is no third pure h exponent. The source's real e^(h z) coefficient in p₁ is 0.0738514 c₁−0.232818 c₂+0.835002 c₃ (Eq154); the corresponding f₁ expression (156) is proportional to it and f₂ (157) has no such real component. Here q=log(r₀)p₁, g=V f₁, f=U f₂. In their sample d=.1 gives r₀≈.1187 and log r₀<0, while V<0 and the f₁/p₁ real-mode proportionality is positive (~2.234); hence its contribution to D₀=V f₁+W log(r₀)p₁ has a nonzero coefficient unless that real-mode amplitude is zero. The physical constraint imposes its vanishing, leaving the two oscillatory decaying integration directions (as well as a possible static radial-coordinate integration constant distinguished separately). Equivalently this follows exactly from the reduced equation and no reliance on rounded printed coefficients is needed. The correction is confined to the physical constrained asymptotic mode count; it preserves the two numerical damped oscillatory rates and does not refute the actual regular stationary geometry or establish that their original constrained black-hole solution contains the unphysical mode.

Proof status: stock HanLiuNariaiPhysicalModes checks finite mass, damping and forcing algebra plus strict rational underdamping bounds; all PDE constraint reduction, physical scalar mode solution, Fourier energy estimate and constraint-mode removal above are analytical. The original derivative formulas were independently differentiated and constants reproduced by a one-dimensional stationary root computation, not via a full PDE or Lean build.
