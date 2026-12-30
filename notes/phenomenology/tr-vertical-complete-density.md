[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The entire signed expectation, from a finite vertical preparation

Scope: the original positive 4n densitized semilattice, vertical β=π/2, γ>0. Keep the **literal** full Θβ between inverse volumes, with only the outer physical projections, in [Assanioussi et al., arXiv:1906.05315v1, original PDF p.16 §IV.B(ii), Eq.(67), generated HTML Eq.(69)](https://arxiv.org/pdf/1906.05315v1#page=16). D=4ρ/ρc. Put g=γ², ξ=(g−1)/(g+1). For any real finite input Σ q_n√n |4n⟩, its true postselected infinite positive-gravity state has an algebraic angular generator. Its **full signed density** (not a truncated negative upper bound) is a finite rational expression in ξ, g and the q_n. For complex inputs use real/imaginary parts and polarization.

* For the projected first original label alone the normalized exact expectation is
  `(1−2γ⁴)/[8(1+γ²)(1+2γ²)]` in units ρc. It changes sign at γ=2^(−1/4), reproduces −1/48 at γ=1, and is **positive** at γ=19/80.
* For γ=19/80 the [earlier 27-site source] (archive reference: tr_signed_density_certificate.py), not the one-site state, has true full normalized mean **−0.0018615395168099067…**. Its earlier −0.0006212… retained only 70 positive losses and remains merely an upper bound. The full amount is strictly between −0.001861539517 and −0.001861539516. The exact 209-digit numerator and 212-digit denominator are in ThiemannVerticalCompleteData; their ratio uses no numerical quadrature.
* Independently, at this same γ the shorter integer tape `[−64,41,−60,39,−41,22,−17,6]` produces full mean −0.00020974233409170245… . Exact rational unpivoted symmetric elimination on the first projected Gram blocks finds positive pivots through size seven, and a strictly negative eighth pivot. Thus among preparations restricted to a prefix of original sites the first dimension allowing a negative mean really is **eight** for these parameters, not a statement limiting all possible nonconsecutive sites. This last dimension certificate is reproducible exact Python, distinguished from the stock-kernel 27-site calculation.

## Mixed boundary problem in the actual physical angular Hilbert space

Use θ=2π−2b∈(0,π); cos(2nb)=cos(nθ). The real bare angular tape of a physical ket has cosine coefficients h_n=f_n/√n up to its common factor 1/√2, and norm Σ n|h_n|². Write h(z)=Σ h_n z^n on the analytic disk, z=e^(iθ), input Q(z)=Σ q_n z^n. All boundary averages below are normalized over the full circle. The positive angular waves of the source vertical extension are **zero on the inner arc** cos θ<ξ and proportional to sin(k Z) on the allowed arc, Z=acosh(−cot b/γ). Constants in the bare angular space are immaterial. Define
```
 W(z)=(1+z)√(1−2ξz+z²)/(2z),     s(z)=(Q(z)−Q(1/z))/2 .
```
Use the branch √1=1 at z=0. For x=cos θ, W is real positive √[(1+x)(x−ξ)] on x>ξ; on x<ξ it is purely imaginary, with opposite imaginary signs on the reflected arcs. For real q_n of degree n₀ choose a unique real symmetric Laurent polynomial P(z)=b₀+Σ_{j=1}^{n₀−1} b_j(z^j+z^(−j)) such that s+PW has zero negative powers, then choose the real constant η so that
```
              h(z) = a(z)+P(z)W(z),      a(z)=s(z)+η,   h(0)=0 .     (1)
```
The system is triangular because W starts with (1/2)z^(−1). Explicitly b_(k−1)=q_k−2Σ_{j=k}^{n₀−1} b_j W_(j−k) for k=n₀,…,1, and η=−[z⁰](PW). Its only singular boundary derivatives are of inverse-square-root type; the h_n decay as O(n^(−3/2)), so (1) is in the true Dirichlet tape norm.

Why is (1) the **actual orthogonal spectral projection**? The real part of h−η vanishes inside and for outer Z>0 is a polynomial in x times √[(1+x)(x−ξ)], with an odd smooth expansion at Z=0, and constant plus exponentially decaying derivatives at infinity. Any such exterior sine profile B(Z) is produced by the genuine positive spectral isometry. Indeed, from the actual wave normalization ζ=(2k tanh(πk/2))^(−1/2), choose its amplitude proportional to [kζ]⁻¹ ∫B′(Z)cos(kZ)dZ with the appropriate sine inversion sign. At k=0 it stays bounded since 1/(kζ)=O(1); at infinity the cosine transform of the smooth even extension of B′ decays faster than any inverse power. Thus the chosen positive spectral coefficient belongs to L²(dk). Cosine inversion of B′ followed by integration from the common wall value B(0)=0 gives B on the whole outer chart, including a nonzero possible asymptotic constant. This argument uses the established calibration, not a postulated mixed-boundary Bergman space.

Conversely Im(Q−h)=0 on the allowed arc by (1), since P,W are real there and Im s=Im Q. The Dirichlet normal derivative of Re(Q−h) on the circle is |D_θ|Re(Q−h)=∂θ Im(Q−h). It vanishes on this arc, has no delta at the interface (the trace is continuous with integrable derivative), and annihilates constants under integration. Pairing against every smooth compact positive-spectral test, whose bare trace vanishes on the interior, gives zero. This proves orthogonality to the positive space by density. Both membership and orthogonality are needed; merely observing a zero on one arc would not have justified identifying the candidate h.

## Why the infinite tail of this *signed* form is computable from finitely many coefficients

Let Λ=−i∂θ, d(θ)=sin²θ−g(1−cosθ)², d₀=(1−3g)/2, d_±1=g, d_±2=−(1+g)/4. The genuine original five-band operator has quadratic form
```
  E=Re ∫ d(θ) conj(h) Λh dθ/(2π)  = Σ d_(i−j)(i+j) conj(h_i)h_j/2 ,
  physical norm B=Σ_{j=1}^{n₀} j q_j h_j .
```
The weighted tape h=f/√n and **Hardy disk** boundary average here are important: there is no extra cosine-image term and no omitted n=0 row, because h is analytic with h₀=0. The calibrated midpoint coefficient on the true 4n tape is exactly the one above, not just its large-n limit. The norm identity is the orthogonal projector pairing ⟨Q,PQ⟩. Absolute summability in the weighted quadratic form follows from the half-order norm and finite angular bandwidth. Equivalently pass to smooth radial regularizations r↗1; boundary derivatives of (1) are dominated locally by const·|θ−θ*|^(−1/2) and remain bounded away from the walls.

Pointwise on each open arc, PW and its angular derivative both lie on the same real or imaginary line. Therefore **Re(conj(PW)Λ(PW))=0** a.e.; the matching zero of W prevents any contact term at the interface. This removes its *whole* self-current, not a positive tail approximated by a cutoff. For Laurent/analytic jets with real coefficients define the symmetric mixed current
```
 mix(a,h)= Σ_(i,j) d_(i−j)(i+j) a_i h_j/2 .
```
Expanding the previous cancellation and integrating the two cross terms (or taking the symmetric part of dΛ) gives exactly
```
      E=2 mix(a,h)−mix(a,a),       ⟨ρ⟩/ρc=E/(4B).
```
The Laurent a has support [−n₀,n₀], d has width two, so h jets only through n₀+2 suffice. For a real superposition use its real Q; the full real symmetric block matrix comes from polarization and likewise covers arbitrary complex superpositions. At n₀=1, P=1, η=(ξ−1)/2 and the first h coefficients are (1−ξ)(ξ+3)/4, (1−ξ)(1+ξ)²/4, (1−ξ)(1+ξ)²(5ξ−1)/16. The contraction gives B=(1+2g)/(1+g)² and E=(1−2g²)/[2(1+g)³], yielding the claimed first-site result. This is a model-specific signed current identity, not a general rule for positive observables whose tails must still be controlled.

## Independent checking and scope

`python notes/phenomenology/tr_vertical_full_density.py` performs exact rational source evaluation, first-site cross-checks, all 27 inputs and the 8-dimensional pivot test. For 72 entries n=1,…,12 and i=1,…,6 we also compared n h_n for each source e_i√i to the previous independently all-tower-summed Bessel projector K_ni at γ=19/80, with exact agreement. This extra comparison is not required to deduce (1). For the stock certificate choose S=27044, Sξ=−24156, T=2 S^(2n₀+2); the scaled radical jets are R_j=S^j[z^j]√(1−2ξz+z²). With b_j scaled by S^(n₀−1−j), both triangular and Laurent recurrences involve only integers. The computed reduced fraction clears the current by 2·25600 T², the norm by T, and the density by its required factor 1/4. Every source radical jet, cancellation polynomial coefficient, used positive h jet, finite band contraction and final strict enclosing interval was checked in Lean 4.37.1: data d9e2959a46d2, ThiemannVerticalCompleteCertificate 2956d9ad2e29. The physical identification and analytic boundary-current reduction are analytic rather than a complete kernel replay. The preceding e418957b700c still certifies only its stated upper bound.

The conclusion is specific to this selected extension and signed middle ordering on the indicated prepared state. The signed expectation is not a negative scalar classical energy or a refutation of the whole model/paper; positive middle Θ₊ defines a different operator.
