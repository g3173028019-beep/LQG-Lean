[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Sharp geometric volume domains of finitely prepared positive cosmologies

**Setup.** The original, specified densitized 4n mLQC-I operator, its positive physical subspace, γ>0, and a fixed real separated extension β modulo π. The preparation is a finite geometric tape g projected on that entire physical subspace and normalized. No spectral bandwidth truncation. Let d=√(1+γ²), p=1/γ, ℓ=asinh(p), x=e^(−2ℓ)∈(0,1), κ₀∈(0,2] the representative of 1+2β/π modulo 2, κⱼ=κ₀+2j, α=κ₀/2. Real g is sufficient below; for complex tapes use the real/imaginary decomposition in the real standing-wave basis. The relevant variance and moment powers are for the original |ν|=4n, not the radial constraint operator.

**Two physical conclusions.**
1. Whatever γ, β and a finite requested list of positive powers, there is an actual finite-site preparation whose physical projection has every one of those moments finite at one chosen clock. None has any positive moment at any other clock. Conversely **no nonzero finite-site preparation projects to a state with all positive moments at its prepared clock**, either. The quantifiers differ.
2. The positive projection of the single symmetric |ν|=4 site has finite mean volume **if and only if** γ>√3 and β≡−π/(2√(1+γ²)) modulo π; then only at the preparation clock, and never finite variance. This is a statement about how a positive-frequency projection spreads a localized preparation, not a restriction on physical parameters or an assertion about all cosmological histories.

## (A) The full negative projection has exactly three possible power-law origins
By the [site transform](tr-laguerre-liouville.md), a real nonzero finite geometric g has raw overlap b_g(κ)=−2e^(−κℓ)P(κ)/d with P a nonzero real polynomial. Every polynomial of degree ≤N−1 is attained with the first N genuine sites, since the row polynomials have successive degrees with nonzero leading coefficients. Selection of Π⁺ cannot annihilate such g (see the [strict finite compression proof](tr-finite-site-localization.md)). Define
```
 D(z)=(1−z)²+p²(1+z)², w(z)=√D(z)/[p(1+z)],
 E(z)=(1−z)/[√D(z)+p(1+z)],   u=x E(z)²=x(w−1)/(w+1),
 A(u)=Σ_{j≥0} κⱼ P(κⱼ) u^j.
```
Inside |z|<1 take the right-half-plane branches fixed at z=0; E(0)=e^(−ℓ)>0. A is rational, analytic away from a single genuine pole at u=1 (the coefficients form a nonzero polynomial in j). Summing **all** normalized negative bound modes √(2κⱼ)Jκⱼ using the true fixed-order row generator yields
```
 Σ_{n≥1}√n ⟨eₙ,Π⁻g⟩ z^(n−1)
   = [8 e^(−κ₀ℓ)/d] E(z)^κ₀ A(u)/[(1−z²)w(z)] .
```
The sum is absolutely convergent near z=0. In the disk |E|<1 because E=exp(−arsinh(Pz)) with Pz=p(1+z)/(1−z) in the right half-plane and Re arsinh(Pz)>0 on the chosen branch. At the boundary |E|≤1, so |u|≤x<1 excludes extraneous poles. At z=−1 the original nonsingular representation with denominator (1−z)√D extends through the point. The two square-root walls are z±=e^(±iθ), θ=2 atan(p)∈(0,π). The only other possible singularity is z=1 (the GR end), where E∼(1−z)/(4p), w→1. Since a finite tape has no sufficiently high sites, beyond its support the *positive* projection is minus this negative projection. Dividing the extracted Taylor coefficient by √n is essential.

**GR end.** Let J be the first j with P(κⱼ)≠0, κ*=κ₀+2J. The local GR factor is an analytic nonzero factor times (1−z)^(κ*−1). When κ₀ is an integer (1 or 2), it is analytic, with no power tail. Otherwise the Gamma transfer coefficient 1/Γ(1−κ*) is nonzero, giving n^(−1/2−κ*) times a nonzero real constant in the true normalized site amplitude.

**de Sitter walls.** Set h=(1−w)/(1+w) and B(w)=h^α A(−xh), with the local h^α branch equal to 1 at w=0. At the two walls E→∓i, so E^κ₀ A(u)=exp(∓iπκ₀/2)B(w). The remaining local factor is 1/w times an analytic nonzero function of z; w is a square root times a nonzero analytic factor. The part of B odd in w, divided by w, is analytic in z. Let 2r be the first nonzero Taylor degree of its **even** part; r is always finite. Indeed an identically odd B would give, as germs at u=−x,
```
 A(u)=−(−u/x)^(−2α) A(x²/u).
```
Continue along a path in the upper half-plane from −x towards 1, avoiding 0 and x². The right-hand side admits a bounded analytic continuation near 1 (the continued local power is finite there, and x²≠1). The left side has a genuine pole. Contradiction. Hence at z± there is a nonzero first fractional term of order r−1/2 in 1−z/z±. Its high-label contributions are
```
 n^(−r−1) (C e^(−i(n−1)θ)+conj(C)e^(i(n−1)θ)), C≠0 .
```
No irrationality of θ/π is needed.

For clarity, the transfer used here is the ordinary coefficient rule [z^m](1−z/ζ)^λ=ζ^(−m)Γ(m−λ)/[Γ(−λ)Γ(m+1)] for nonintegral λ, on the single-valued slit branch. The displayed generating function continues across the unit circle away from the three identified points; in small slit disks it has convergent analytic/Puiseux expansions (near z=1 the only possible noninteger factor is E^κ*). After keeping any finite required number of terms, the remainder may be bounded by deforming the coefficient contour a fixed distance outside the disk except for local radial-slit keyholes. For a remainder O(|1−z/ζ|^b) with b>0, radius 1/n at the tip gives O(n^(-b−1)); each outward slit side gives the same bound by ∫₀^ε t^b(1+t)^(-n−1)dt. Subtract sufficiently many terms before this step. Regular local Taylor terms continue across that point and do not supply a boundary discontinuity. This justifies using the first fractional term at each wall even for r>1; it does not assume a large-order Bessel expansion at fixed n.

## (B) Exact cutoff and the critical case
For any nonzero real finite tape define
```
 a*(g) = 2r+1                              if κ₀∈{1,2},
          min(2r+1, 2κ*)                   otherwise.
```
At the preparation clock ⟨|ν|^a⟩ is finite iff 0<a<a*(g). When the two candidate limits coincide, keep all three distinct phases 0, ±θ. For the slowest coefficient tail, the squared modulus of the finite sum of these phases has positive mean equal to the sum of the squared nonzero coefficients. Every off-diagonal phase is e^(inω) with e^(iω)≠1, so its harmonic sum is bounded by geometric summation and summation by parts. The threshold sum therefore grows as a strictly positive constant times log N; all discarded coefficient terms are relatively O(n^(−ε)) in the absolute envelope for some fixed ε>0. At larger powers divergence is immediate by monotonicity. For complex g, the critical cutoff is the minimum of the corresponding cutoffs of its nonzero real/imaginary parts: the projection kernel is real before summing the squared norm. This proof does not rely on dividing by a leading cosine which can vanish on a subsequence.

In particular *every* such finite preparation has some finite positive moment at its chosen clock. The [independent two-clock theorem](tr-volume-domain-escape.md) now proves that none has **any** finite positive power at **any** other clock. This covers smooth tails of projected finite preparations rather than only hard energy cuts.

**Making a desired detector moment finite at that clock.** Given a>0 choose integers r,J with 2r+1>a and, if κ₀ is nonintegral, 2(κ₀+2J)>a (take J=0 at integral κ₀). Require P(κⱼ)=0 for j<J and B^(2h)(0)=0 for h<r. These are at most J+r real homogeneous linear scalar conditions on the coefficients of P. In degree ≤J+r there is a nonzero solution. The triangular geometric-site basis realizes it on ≤J+r+1 actual sites and its positive projection is nonzero. Thus moments can be made as strong as any **prescribed finite** power. This is not a construction of an all-powers state, nor proof that these restricted domains are dense.

## (C) Explicit exact hierarchy on the vertical extension
For β=π/2 and j=1,2,… the negative orders are 2j. Choose the finite-tape polynomial P with
```
 Σ_{j≥1} 2j P(2j) v^j = A_r(v)=v(v+x)^(2r)/(1−v)^(2r+2),   r≥0.
```
To obtain P explicitly, the coefficient on the right is
Σ_{s=0}^{2r} binom(2r,s) x^(2r−s) binom(j+2r−s,2r+1).
Using the binomial *polynomial* in j, the coefficient vanishes at j=0 and has degree 2r+1, so division by 2j gives the required polynomial of degree 2r. The shift in tower indexing here means the full numerator at the walls is this A_r itself (the factor E² from κ₀=2 is absorbed). Writing v=x(w−1)/(w+1),
```
 A_r(v)/w = x(2x)^(2r)(w²−1)w^(2r−1)/[(1−x)w+1+x]^(2r+2).
```
Its actual wall exponent is **exactly** r−1/2 and the integer GR end is regular. Hence the nonzero physical projection of an explicit tape on ≤2r+1 genuine sites has precisely 0<a<2r+1 finite at the preparation clock. The [two-site ψ+](tr-two-site-power-tails.md) at γ=1 achieves r=1 with even fewer sites than this sufficient bound.

## (D) Single-site consequence, all parameters and both exceptional extensions
For g=e₁, P=1, J=0, A(u)=[κ₀+(2−κ₀)u]/(1−u)². The wall leading coefficient is nonzero except at
```
 κ₀=2x/(1+x) = 1−tanh ℓ = 1−1/√(1+γ²),
 β≡−π/(2√(1+γ²))  (mod π).
```
Without tuning, r=0 and no finite mean is possible; if desired the exact cutoff is min(1,2κ₀). On this tuning 0<κ₀<1, the wall has r≥1 but the unabated GR end has cutoff 2κ₀<2: that value, not the now-subleading wall, controls *all* positive moments. Thus finite mean requires 2κ₀>1, equivalently γ>√3, with logarithmic divergence at equality. Even on the tuned branch no variance exists. Horizontal and vertical β never solve the tuning at any finite γ>0. For all cases the singled-out physical state is the proper positive-frequency projection and retains unit norm at all clocks.

**Verification level.** The spectral, analytic-continuation, Darboux and moment results here are analytic derivations. Stock Lean 4.37.1 separately checked the all-order explicit wall transform, disjoint-pole algebra and geometric interference sum in ThiemannArbitraryMomentPreparation (bc1ea7294f0c15d4e4d81295e0346e08abdb9f3ccdc18849c7f99b6a908ea3c9; three standard axioms). The all-index site-polynomial leading-coefficient and original low-volume stencil checks are separate archived receipts. Full original positive spectral transform is not a newly kernel-replayed theorem.

**Absolute leading coefficient on the tuning.** With σ=κ₀ and R=x², the first-site positive preparation has norm-square
```
 P=1−(8e^(−2σℓ)/d²)[σ/(1−R)+2R/(1−R)²] >0.
```
This is the explicit complement of the independently normalized full negative tower. Its normalized high-site amplitude is asymptotic, with the original real eₙ convention, to
```
 −[4e^(−σℓ)σ (4p)^(−σ)/(d √P Γ(1−σ))] n^(−σ−1/2).
```
The minus is from projecting the finite geometric tape to positive frequencies. The GR transfer is leading here because 0<σ<1 and the tuned walls are subleading. As a targeted numerical audit, extraction from the closed unsimplified full-tower generator on an interior Cauchy circle gives actual/predicted amplitude at n=4096 of 0.99943 (γ=2), 0.99982 (γ=√3), and 1.00007 (γ=1). The estimate and transition rely on the proof and strict inequalities above, not this sampling. The separate stock leaf ThiemannSingleSiteDomainTuning (45b41fad06e833807b7b0757cc2f393a3845625bf8ed66d86e785e71a450c69b) verifies the original pole coefficient, cancellation, strict threshold and boundary equality, only the three standard axioms.
