[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exactly one simple negative physical density eigenvalue for every vertical γ>0

For every γ>0, at β=π/2 in the positive original 4n model of [Assanioussi et al., v1 PDF §IV.B(ii), p.16, Eq.(67)](https://arxiv.org/pdf/1906.05315v1#page=16), the actual externally projected **literal signed** matter-density operator on the physical scalar-frequency Hilbert space has
```
          dim 1_(-∞,0)(ρ_phys) = 1 .
```
Thus there is exactly one negative eigenvalue, simple, independently of whether the projected first site exhibits it. For γ=19/80 the explicit [complete measured expectation](tr-vertical-complete-density.md) gives an upper bound on this eigenvalue; the eigenvalue itself has **not** been set equal to that expectation. For small γ it still exists, but lies within [−γ²ρc,0) and must approach zero as γ↓0. For a nonvertical self-adjoint extension the all-γ count in this note is not claimed. This classification is of the exact selected density ordering, not an instability of all physical states or the whole paper.

## A one-trace defect

Use [the normalized analytic disk representation](tr-vertical-complete-density.md) h(z)=Σ_(n≥1) f_n z^n/√n and θ=2π−2b. First take real input coefficients. On the inner arc x=cosθ<ξ=(g−1)/(g+1) its real part equals one common constant η; subtracting it gives the source physical trace zero there. This holds for all projected finite preparations, dense in the physical Hilbert space. The functional η is bounded: h has zero initial constant and ‖h‖²_(boundary L²)=Σ|h_n|²≤Σn|h_n|²; on a positive-length inner arc Re h is exactly η. For complex coefficients extend η linearly from the two sets of real coefficients; the actual D is real symmetric.

Write A=1+g, g=γ², D=4ρ/ρc, Λ=−i∂θ, and the kinetic Dirichlet norm ∑n|h_n|². The true symbol d=A(1−x)(x−ξ). Introduce the meromorphic multiplier
```
        T(z)=(1−z)√(1−2ξz+z²)/(2z),     T(z)²=−d(θ)/A on the circle,
        F=T(h−η),                         F_(−1)=−η/2 .
```
T is purely imaginary on the allowed outer arc and real on the inner arc. On each open arc its own real angle current Re(conj(T)ΛT) vanishes. On the inside h−η is also purely imaginary and has zero such current. Consequently the **entire**, signed current of h−η with weight d equals A times the unweighted current of F. This uses true phase lines, not d≥0 throughout the circle. Adding back the removed constant gives exactly
```
   E(h) := ⟨f,Df⟩
     = A [Σ_(n≥1) n|F_n|² − |η|²/4]
           + Re[conj(η)(g h₁− A h₂/2)] .
```
It holds on the dense projected finite real tapes by the previous full-current proof; the term n=−1 from the simple pole **must** be included. The only relevant nonconstant positive Fourier modes in the last term are the two genuine d coefficients, d₁=g and d₂=−A/4. Put p=1+ξ, p₂=(1+2ξ+3ξ²)/2, the first two coefficients of [(1−z)√(1−2ξz+z²)]⁻¹. Then h₁=2F₀−ηp, h₂=2F₁+2pF₀−ηp₂. In the exact completion of the square the F₀ term cancels since Ap=2g:
```
 E(h)=A [|F₁−η/2|²+Σ_(n≥2) n|F_n|²] − [g(g+2)/A] |η|².       (1)
```
For arbitrary complex h this formula follows by taking real/imaginary coefficient parts and the realness of all the maps. In particular E is nonnegative on ker η. To pass that statement to the full closed codimension-one space, approximate there by finite projected preparations and remove their small trace using any one fixed such state with nonzero trace (the first has η=(ξ−1)/2). Continuity of the actual bounded density then suffices. A two-dimensional strictly negative spectral subspace would contain a nonzero element of ker η. Hence the negative spectral projection has rank at most one.

## Actual negative states at arbitrarily small positive γ: both wall singularities must be removed

The algebraic ideal F_id=(z−z⁻¹)/2 would set the positive bracket in (1) to zero for η=1. But h=1+F_id/T=1−(1+z)/√(1−2ξz+z²) has nonintegrable inverse-square-root singularities at the two glancing points and is **not** a physical preparation. A valid trial requires new analytic corrections with small energy, not a formal division by this radical.

Let θ*=arccos ξ∈(0,π). Choose smooth nonnegative bumps u_j on small, disjoint outer intervals θ*−2r_j<θ<θ*−r_j and their even mirrors, with r_(j+1)=r_j/4 and r₁ small relative to the separation from 0 and π. Use identical nonzero shapes after dilation. For U_m=Σ_(j≤m)u_j, its Hilbert transform at θ* satisfies (H U_m)(θ*)≥cγ m for a suitable initial r₁. Indeed each nearby contribution of the periodic cot((θ*−θ)/2) kernel is bounded below by a positive constant under rescaling, whereas its mirror contribution is O(r_j); the harmless normalization is absorbed into cγ. On the other hand ‖U_m‖²_(dot H^(1/2))≤Cγ m: each fixed-scale bump has bounded homogeneous energy by rescaling, while cross terms of two nonnegative disjoint bumps are nonpositive in the circle's difference-quotient Dirichlet form. Thus the *actual ratio* of squared energy to the square of that Hilbert trace tends to zero.

Scale U_m by −sin(θ*)/(H U_m)(θ*) and take its analytic Hardy completion V_m with that real boundary part, imaginary harmonic conjugate and real constant coefficient. Then V_m(e^(iθ*))=−i sin θ*, V_m(e^(−iθ*))=+i sin θ*, while V_m(1)=0 by evenness and the support gap. Its positive Fourier Dirichlet energy is O_γ(1/m). The boundary traces are C∞, and the analytic function extends across arcs near the special points by Schwarz reflection (the real bump vanishes in a neighbourhood of each for every finite m). Set
```
          F_m=F_id+V_m,       h_m=1+F_m/T .
```
At z=0 the pole ratio is −1 and h_m(0)=0. At z=1 both numerator and T vanish, so no GR endpoint pole is created. At the two wall points F_m vanishes at least linearly, so F_m/T=O(√|θ−θ*|), not its reciprocal. All h_m therefore have finite original Dirichlet norm. On the inner arc F_m is purely imaginary and T real, so the cosine trace of h_m−1 vanishes there. On the allowed side its trace is smooth in the outer chart, starts with an odd smooth expansion in the glancing coordinate Z (F_m and T have the Schwarz phase on this local arc and the true √ edge), and is bounded with exponentially decaying derivatives at the GR endpoint. To check the odd expansion directly, near θ* the analytically continued F_m is pure imaginary along the circle on both sides; division by the outer purely imaginary T gives a real sqrt(θ*−θ) times a smooth function of θ. The direct sine inversion with the normalized ζ described in [the original projection proof](tr-vertical-complete-density.md) consequently places h_m in the genuine positive spectral Hilbert space with η=1. This is not the unconstrained gravitational negative tower.

The same elementary boundary-current derivation of (1) applies to these h_m (their four possible one-sided inverse-square-root derivatives are locally integrable, with no boundary jump). The positive bracket of (1) here is exactly the positive Fourier energy of V_m, O_γ(1/m). Since g(g+2)/A>0, some finite m gives a strictly negative E(h_m). Normalize that one finite-norm state. Its norm is not required to stay uniformly bounded as m→∞, and no universal eigenvalue size at small γ follows from this construction. The strictly negative spectral projection consequently has rank at least one; the preceding upper bound yields exactly one.

**Verification scope.** The original vertical source representation, boundary regularity/Hardy construction and Hilbert-space classification are analytic. Stock Lean 4.37.1 ThiemannVerticalNegativeIndex 435df3c81022 checks the full complex amplitude product current, the complete actual g-dependent low-row square and its coefficient, the one-trace negative-index obstruction, and the normalized finite-bump energy/strict-sign comparison. It does not purport to kernel-check the full spectral or capacity proof.
