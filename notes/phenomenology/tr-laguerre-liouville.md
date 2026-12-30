[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A unitary lattice-to-radial transform for the analytic mLQC-I ordering

**Scope.** Even ε=0, ν=4n tape with its ordinary ℓ² norm (both orientations), the simplified large-|ν| TR operator continued as a trigonometric differential expression, dimensionless Θ/(12πG), k>0. This is the transform of the actual selected gravitational operator: neither the measure in Appendix D nor a mere assumption of volume-basis completeness is used. The later all-index small-volume comparison and graph-core argument in this note identify it with the original densitized 4n operator, including the first two sites. No extension to other tapes/orderings or full LQG. The analytic steps below invoke classical Laguerre orthogonality, Bessel properties, Weyl endpoint and Stone spectral theory; do not label them kernel-checked. Basic references: [source model](https://arxiv.org/html/1906.05315v1), [Laguerre weight](https://dlmf.nist.gov/18.3), [Bessel small argument](https://dlmf.nist.gov/10.7), [Bessel large argument](https://dlmf.nist.gov/10.17), [Wronskians](https://dlmf.nist.gov/10.5), [Bessel integrals](https://dlmf.nist.gov/10.22).

## 1. Actual volume Hilbert norm, not a conjectured mode normalization

Let y=−cot(b)/γ and use the unitary Fourier transform in y (exp(−isy)/√(2π)); on the positive half-line set q(s)=(2/√π)s F̂(s). The value of a constant mode at s=0 is removed. For the normalized physical parity basis eₙ=(|4n⟩+|−4n⟩)/√2 (n≥1), the old b transform gives Fₙ(y)=cos(2nb(y))/√(2n). For s>0, evaluate the Fourier transform of the Cayley powers. One exponential power is ((y−i/γ)/(y+i/γ))ⁿ; the conjugate has no lower-half-plane pole. Subtracting the common constant, the finite binomial expansion gives

    U eₙ(s)=−X exp(−X/2) L¹ₙ₋₁(X)/√n,    X=2s/γ.

Indeed the j-th partial fraction (y+i/γ)^(-j) has Fourier integral −2πi (−is)^(j−1)exp(−s/γ)/(j−1)!; summing the terms is exactly the associated Laguerre coefficient formula. For n=1 this also follows from cos(2b)=1−2/(1+γ²y²). Orthogonality ∫₀∞ X e^(-X) L¹ₙ₋₁ L¹ₘ₋₁ dX=n δₙₘ proves exact norm equality into L²(ds/s). The map is *onto*: the Laguerre polynomials span all finite polynomials, dense in L²(Xe^(-X)dX). One density proof: if h annihilates all monomials, its Laplace pairing against Xe^(-X) is holomorphic on Re(z)<1/2, vanishes near 0 by Taylor expansion then everywhere there. Fourier uniqueness on a vertical line gives h=0. This argument uses finite-tape density and no continuum gravitational eigenstates.

Under this map the true differential operator (1−y²)F''−yF' becomes −s²q''−s q'−s²q. In Fourier variable h=F̂ this follows from −s²h−(s²h)''+(s h)' and q∝sh. The distributional constant in the initial finite tape does not contribute at s>0. With x=log s the radial Hamiltonian is exactly

    H=−∂ₓ²−e^(2x)  on L²(dx),   NOT the repulsive exp(+2x) potential.

Finite Laguerre tapes and their derivatives decay rapidly at +∞ and lie in each of the following extensions. We construct these extensions of the selected finite-tape operator; no classification of arbitrary unapproximated gravitational domains is needed.

## 2. Physical extension and its Stone spectral density

The left x→−∞ end is limit point, right +∞ is limit circle (radial modes fall as s^(-1/2), measure ds/s). For Θ>0 the solutions are J_{±ik}(s). How does the *same* old β appear? At the two sides of y=1 the matched b-wave has common value ζ c/D and first square-root coefficients −√2 ζ k t c/D (inside) and −√2 ζ k t sinβ/D (outside), where t=tanh(πk/2), D²=c²+sin²β t². The even cosine transform of a local left/right power of order 1/2 gives cos(s∓3π/4)Γ(3/2)s^(−3/2). Setting θ=s−π/4, the two leading terms therefore combine, up to an overall constant, into

    q(s) ∝ s^(−1/2) sin(θ−β) at +∞.

The remainder is O(s^-1) in q with O(1) remainder in ∂ₓq: subtract smooth cutoffs times the two half powers and the one-sided linear terms of the convergent local square-root expansions. The latter have O(s^-2) transform; terms of order ≥3/2 are smaller. Away from ±1 use repeated integration by parts in the tempered Fourier transform; the j-th nonconstant derivative of the tail is O(|y|^-j) for j≥1. The corresponding derivative estimates follow the same argument for yF. These errors vanish against the standard Lagrange boundary bracket. Thus β imposes the k-independent real separated condition at the limit-circle end. The mode at −1 is already included by evenness. This identifies the extension, not just the shape of one solution.

For real k>0, put T=−sinβ/cosh(πk/2)−i cosβ/sinh(πk/2), Vₖ=Re(T J_{ik}). Standard Bessel asymptotics give this same right boundary phase. For Im(k)>0 the left Weyl solution is J_{−ik}; choose the analytic continuation of Vₖ by continuing both its coefficients (do not take complex real parts off the real axis). With W computed in x, W(J_{−ik},Vₖ)=i T sinh(πk)/π. The kernel of (H−k²−i0)^(-1) is therefore iπ J_{−ik}(s_<)Vₖ(s_>)/[T sinh(πk)]. Its imaginary part is π Vₖ(s)Vₖ(s')/[|T|² sinh(πk)]. Multiplying by 2k/π for Stone in dk yields the *absolute* positive density

    q_{βk}(s) q_{βk}(s'),  q_{βk}=√[2k/sinh(πk)] Vₖ/|T|.

Compactly supported s-tests justify taking this limit on compact k-intervals away from zero; the Bessel kernels and denominators are uniformly regular there. Increasing such k intervals exhausts (0,∞). This derivation rules out an additional singular positive component and fixes the continuum scale from the actual lattice unitary. A common k-dependent phase convention is immaterial.

## 3. Independent first-site amplitude and bound-state closure

Take the genuine unit symmetric e₁. Its transformed wave is −(2s/γ)e^(−s/γ). The elementary Bessel Laplace integral ∫₀∞e^(−p s)J_ν(s)ds=(√(1+p²)+p)^(-ν)/√(1+p²) for p>0, Reν>−1, is sufficient. For instance this identity follows by Laplace-transforming the Bessel ODE into (1+p²)F''+3pF'+(1−ν²)F=0, and using the small-s Bessel expansion at large p. For ν=0 take continuity in ν. The transform for p=1/γ is γ e^(−νℓ)/d. Thus the new initial-site overlap against q_{βk}, for **one oriented** coordinate, agrees up to a sign with

    R^iso₄ = −(√2/d) √[k/t] sech(πk/2)
                  [cosβ sin(kℓ)+sinβ t cos(kℓ)]/D,    ℓ=arsinh(1/γ), d²=1+γ².

The symmetric e₁ amplitude is √2 times this. For every β its ratio to the earlier analytic (D19) Fourier row is 1/[4√2 tanh(πk/2)]. Repeated log-γ transfer of the finite Laguerre basis gives the same adjacent rows, so this is not a first-site-specific normalization fit. In particular the required b-wave scale for the literal symmetric lattice and bare dk is |ζ_iso|=1/√(2k tanh(πk/2)); it can be obtained independently at the left scattering end by Abel-transforming the oscillatory b-mode asymptotic y^{±ik}. Absolute *low-pass* first-site probabilities of a unit flat dk packet now have powers K (vertical), K³ (generic) and K⁷ at tanβ=−ℓ/w. The earlier K³/K⁵/K⁹ are literal D19 Fourier weights only. The nodes and projective readout from ν=4,8 do not change.

There is a stringent second way to test these constants. At energy −κ²<0 the only solution square integrable at the left is J_κ(s). Its large-s phase meets the fixed right condition precisely for κ=κ₀+2j, j≥0, where κ₀ is the unique representative of 1+2β/π modulo 2 in (0,2]. The unit eigenfunctions are √(2κ)J_κ, by ∫J_κ² ds/s=1/(2κ). Away from these roots, the Green kernel is analytic through the negative real axis; at 0 neither J₀ nor its logarithmic companion is normalizable at x→−∞. Hence the positive and discrete negative subspaces exhaust the SA operator. These negative eigenmodes are a spectral bookkeeping complement, **not** extra positive-frequency physical histories of the original constraint.

For the same normalized symmetric e₁ the discrete squared overlaps are **8κ e^(−2κℓ)/d²** by the independent Laplace calculation. Summing gives the exact positive *projection weight* for any boundary extension:
```
<Q⁺>_{e₁}=1−(8/d²)e^(−2κ₀ℓ){ κ₀/(1−r) + 2r/(1−r)² },
r=e^(−4ℓ).
```
The directly integrated continuum density is 8k [c sin(kℓ)+sinβ t cos(kℓ)]² / [d² sinh(πk) D²]. At the two endpoints its integral can also be evaluated *without* negative completeness, using ∫₀∞ k cos(a k)/sinh(π k) dk=sech²(a/2)/4 (differentiate the elementary sine transform). One gets **1/d⁴ for β=0 and (1+2γ²)/d⁴ for β=π/2**. At γ=1 these are exactly **1/4 and 3/4**, with the independently summed negative towers giving **3/4 and 1/4** instead. These are weights of projecting a unit geometric *kinematic* state into the positive gravitational sector, not a probability of measuring ν=4 given an unspecified cosmological state. The script check-tr-liouville.py compares both independent expressions for six parameters without fitting constants (agreement <3×10⁻¹⁰). The earlier D19 coordinate sum exceeding 1 is not a paradox for this recalibrated transform. These statements concern the selected densitized 4n sector; the later small-volume and graph-core checks identify the chosen unapproximated sector, not the entire theory.

## 4. Actual finite detector projector and the zero-resonance transition

No special Laguerre integrals are needed for further volume sites. If F_ν(p)=exp(−ν arsinh p)/√(1+p²), their undressed Bessel overlaps bₙ(ν)=∫(Ueₙ)J_ν ds/s are
```
 bₙ(ν)=−2p/√n Σ_{j=0}^{n−1} binom(n,j+1) (2p)^j F_ν^(j)(p)/j!,   p=1/γ.
 Σ_{n≥1} √n bₙ(ν) z^(n−1)=−2p F_ν(p(1+z)/(1−z))/(1−z)².
```
The integral is absolutely controlled by the exponential volume window for finite n. Each bₙ(κ) is a degree-(n−1) polynomial in κ times exp(−κℓ), with coefficients depending on γ. Hence the *actual* positive projector between any finite pair of symmetric geometric labels is δₙₘ−Σ_{j≥0}2κⱼ bₙ(κⱼ)bₘ(κⱼ), a finite number of derivatives of a geometric series, not a formal prescription requiring an infinite numerical branch search.

At the vertical extension β=π/2 the order-zero Bessel solution is bounded at s→0 but not L²(ds/s). A genuine new negative bound state is born on its right. Write δ=2(β−π/2)/π. At δ=0 the tower is 2,4,…; for δ<0 near zero it is 2+δ,4+δ,…; for δ>0 it is δ,2+δ,4+δ,… . All fixed-site matrix elements of the deep sequence vary analytically across δ=0 by their geometric majorants. The newborn term in the *negative* projector is 2δ bₙ(δ)bₘ(δ) for δ>0. Thus the **right-minus-left slope in β of the positive projector on any finite detector is rank one**, equal to −(4/π)bₙ(0)bₘ(0). In particular at the unit symmetric ν=4 site the slope jump is −16/[π(1+γ²)]. All matrix elements themselves are continuous. A normalized physical zero-energy eigenvector is not being added at the critical point.

This continuity is strong on the complete volume Hilbert space but not uniform on its unit sphere. The exact finite-site matrix formula gives weak continuity on finite tapes, then on all states by the uniform norm bound 1 of the projections. Weak convergence to a projection of a sequence of orthogonal projections implies strong convergence by expanding its squared difference on a fixed state. To see failure of operator-norm convergence, test the β=π/2+ side on its *actual normalized newborn radial eigenstate* √(2δ)J_δ, 0<δ≤1. In the old vertical negative subspace one has
```
  |⟨√(2δ)J_δ, √(2ν)J_ν⟩|² =
      16δν sin²[π(ν−δ)/2] / [π²(ν²−δ²)²],    ν=2,4,…
```
This is the Bessel integration-by-parts Wronskian at 0 and infinity in measure ds/s; it does not assume asymptotic orthogonality of different boundary domains. With ν=2m each summand ≤8δ³/(9m³) because |sin(πδ/2)|≤πδ/2 and 4m²−δ²≥3m². The total is ≤4δ³/3. The new negative projector is one on that state. Therefore ‖Π⁺_β−Π⁺_vertical‖²≥1−4δ³/3. The norm of a difference of two orthogonal projections is ≤1, so it tends to one from this side, although for *every fixed physical tape* the norm of its change tends to zero. No claim of observed cosmology. This original estimate did not decide the other side; the subsequent [two-sided sharp gap](tr-sign-projection-gap.md) and [all-extension exact separating states](tr-exact-sign-separator.md) resolve it without changing the absolute calibration here.

## 5. Does the "large-|ν|" reduction change the two small sites that matter here?

For **this chosen positive 4ℕ semilattice**, we checked the coefficients of the *original* symmetric densitized ordering, rather than dropping absolute values by fiat. Appendix A of [the v1 paper](https://arxiv.org/html/1906.05315v1) gives F(z)=−|z|(|z+1|−|z−1|), g(z)=F(z)(|z−2|−|z+2|), G(z)=−F(z)(g(z−3)−g(z−1))(g(z+1)−g(z+3)), and its separate diagonal G₀. For z≥0 integer, F(z)=−2z; g(z)=8z for z≥2, but **g(1)=4, not 8**. Thus G(z)=512z for z≥5, whereas **G(4)=2560, not 2048**. This bare defect *only* affects the ν=8↔0 link, which is killed exactly by the exterior √|ν| factors of the original densitized Θ. At ν=4, the genuinely exceptional diagonal difference is multiplied by F(0)=0; G₀(4)=4096=1024·4 exactly. The 4→−4 entry has G(0)=0 independently. For every positive ν=4n the remaining upward and downward links, including the diagonal ones, equal the bulk expression, not just asymptotically. The all-n integer proof and the exact exceptional values were kernel-checked without any analytic library: ThiemannOriginalSmallVolume 79917ee4ee62. This lifts the above chosen-extension results to the **original densitized stencil on its chosen positive 4n domain**; it makes no extension claim for different superselection offsets, bare C before the lapse sandwich, a negative oriented copy without fixing conventions, or other LQG orderings. Analytic domain/spectral arguments remain distinct from that Lean coefficient receipt.

## 6. Actual threshold test with a geometric preparation

Let c₀=√(12πG), let a finite symmetric tape f=Σ fₙeₙ prepare the gravitational part, and let h(p) be a smooth compactly supported scalar momentum test. The preceding unitary now makes its on-shell spectrum Fβ(k) the actual radial overlap, rather than an arbitrary spectral test. With the raw quadratic positive-shell prescription, a cutoff k>ε gives
```
  ∫_{ε}^∞ |h(c₀k)|² |Fβ(k)|² dk/(2c₀ k).
```
This is the spectral lower-frequency cutoff ε, not the previous box width in the *constraint*. With the printed positive-frequency linearization the weight is dk (up to the scalar convention) instead and has no such divergence. At the vertical extension the threshold resonance wave is ±√(2/π)J₀(s) and Fβ(k)=±√(2/π)∑ fₙ bₙ(0)+O_f(k). At any fixed cosβ≠0 it is O_f(k) because T/|T| tends to a purely imaginary phase and J_{ik} is locally analytic in the order. These statements also follow directly by the exponentially integrable first-site Laplace formula and its finite derivatives. Thus the raw norm has leading term
```
 |h(0)|² |∑ fₙ bₙ(0)|² /(π c₀) log(1/ε)
```
at the vertical extension, with bounded remainder, and is finite at the nonvertical extensions or on the codimension-one threshold-orthogonal finite probes. The *same* geometric resonance functional controls (a) this physical group-averaging divergence and (b) the finite-probe slope jump of the positive spectral projector. In particular b₁(0)=−2/d, so for unit symmetric |ν|=4 this log coefficient is 4|h(0)|²/[π c₀(1+γ²)]. This does not say a finite physical state of either already completed representation has infinite norm after the correct dressing; it tests a common **kinematic volume/clock preparation** using the two actual rigging recipes.

## 7. True positive-state clock and an explicit preparation that removes the divergence

Prepare fβ=Π⁺e₁/√Pβ with Pβ=⟨e₁,Π⁺e₁⟩ (nonzero). In the dimensionless scalar clock τ=√(12πG)φ, the survival amplitude is the Fourier transform of the *normalized* positive spectral density. At β=0 or π/2 its real part is exactly
```
  [sech²(τ/2) ∓ (sech²((τ+2ℓ)/2)+sech²((τ−2ℓ)/2))/2] / (d² Pβ)
```
(minus horizontal, plus vertical). This follows from the two shifted cosine integrals in §3. At γ=1, τ=2ℓ, cosh²ℓ=2, cosh²(2ℓ)=9, and the two numbers are **−1/9 and 19/27**, respectively, not survival probabilities. In a balanced two-path test of a coherent reference versus actual clock evolution, the plus-port probability (1+Re⟨fβ,U(τ)fβ⟩)/2 is therefore **4/9 versus 23/27**. This is an exactly specified state, preparation and observable; it requires no unnormalizable monochromatic mode and is not a measurement of today's universe.

At *all* β the positive spectral density of e₁ has an even threshold expansion ρ(k)=a k^(2m)+O(k^(2m+2)), with m=0 (vertical), 1 (generic nonvertical), or 3 (tanβ=−ℓ/w). The constant a is 8/(πd²) times 1, (ℓ+w tanβ)², or [ℓ(ℓ²+w²)/3]², respectively. The densities and derivatives decay exponentially at large k. Integrating by parts gives ⟨fβ,U(τ)fβ⟩∼i^(2m+1)(2m)! a / [Pβ τ^(2m+1)] as τ→+∞. Its **true survival probability** consequently decays as τ^(-2), τ^(-6) or τ^(-14); the sign-sensitive real-part experiment above is different.

The resonance functional of §6 is calculable on every finite tape without numerical quadrature. In the generating function for bₙ(0) write ξ=(γ²−1)/(γ²+1). It becomes −2/[d(1−z)√(1−2ξz+z²)], hence bₙ(0)=−2/(d√n)∑_{j=0}^{n−1}Pⱼ(ξ) in ordinary Legendre polynomials. In particular b₂(κ)=√2(γ²/d²−κ/d)b₁(κ). At γ=1, the normalized *geometric* preparation g=(e₁−√2 e₂)/√3 therefore has exactly zero resonance overlap at κ=0, even though either component by itself is singular under vertical raw group averaging. Its newborn negative projection is exactly (8/3)κ³ exp(−2κℓ), not of first order. Its vertical positive spectral amplitude behaves as k², so the undressed raw near-zero quadratic-shell integrand is O(k³) for smooth nonvanishing scalar h. The finite positive projector on (e₁,e₂) at γ=1 is [[1/4,√2/4],[√2/4,9/16]] horizontally and [[3/4,√2/4],[√2/4,7/16]] vertically (sum the first three weighted geometric moments in §4). Thus ⟨g,Π⁺g⟩ is 1/8 or 5/24, and canceling the raw log does **not** make the preparation unphysical or spectrally empty.

A constructive finite-site preparation is possible at *any* order, not only the two-site example. For Pⱼ=pʲ(∂ₚʲFν)/Fν and y=1/d=tanhℓ,
```
 P₀=1,  Pⱼ₊₁=y(1−y²)∂ᵧPⱼ−(j+y²+νy)Pⱼ.
```
Its leading ν coefficient is (−y)ʲ. The generating/Laguerre formula for bₙ/b₁ gives a polynomial of exact degree n−1 in ν, with leading coefficient (−2y)^(n−1)/[√n (n−1)!]. Finite-site superpositions thus realize every polynomial of degree ≤N−1 times e^(−νℓ). In particular an actual normalized tape supported on 4,…,4N can suppress the emerging negative bound-state weight to order precisely κ^(2N−1), rather than κ, by retaining only the highest monomial. This is an algebraic preparation, not cancellation by adding zero-norm states. Stock kernel 0fb51c708d67 verifies the all-order integer coefficient recurrence's degree and unique nonzero leading monomial; the executable finite rational siteCoeff also reproduces the first three labels. The derivative/integral link is analytic.

## 8. Domain closure on the actual positive 4n semilattice

One can remove the potential ambiguity about whether the finite-tape closure equals the minimal radial domain. With X=2s/γ and D=X d/dX, put aₙ=√[n(n+1)], bₙ=√[n(n−1)], uₙ=Ueₙ. The two associated-Laguerre differentiation/recurrence identities give
```
  Xuₙ=2n uₙ−aₙuₙ₊₁−bₙuₙ₋₁,    2Duₙ=aₙuₙ₊₁−bₙuₙ₋₁,
  (−X d²/dX² + X/4) uₙ = n uₙ .
```
The last equality follows directly from X L''+(2−X)L'+(n−1)L=0. Consequently H=−D²−γ²X²/4 has bandwidth two and |Hₘₙ|≤Cγ n². For a finite tape f=∑cₙuₙ, the five-term square inequality in each output row then gives ‖Hf‖²≤C'γ∑n⁴|cₙ|². Explicit off-diagonal entries of 4H are −(1+γ²)aₙaₙ₊₁ at +2, γ²(4n+2)aₙ at +1, and their symmetric companions; diagonal 2(1−3γ²)n². These coincide with the separately checked Appendix-A operator after the √V factors, including the zero links. This independent sparse-matrix route also checks the sign of the inverted exponential potential.

Each uₙ and its x=log(s) derivatives vanish exponentially at x→−∞ and superexponentially at +∞. Smooth truncations therefore approximate it in the minimal graph norm. Conversely for f∈C_c^∞(0,∞), integrate by parts j times using the symmetric auxiliary Laguerre number operator N=−X d²/dX²+X/4 in measure dX/X. Then |⟨uₙ,f⟩|≤n^(−j)‖Nʲ f‖ for every j. Finite Laguerre truncations of f converge to f in L² by unitary completeness and are graph-Cauchy by the preceding sparse estimate. Against compactly supported smooth test functions, distribution differentiation identifies the limit of Hf_N with Hf. Thus both candidate graph closures coincide. Since the radial left end is limit point and the right limit circle, the original densitized positive 4n finite-domain operator has deficiency indices (1,1), and these real right boundary phases exhaust its self-adjoint extensions. This applies **only** to this specific 4n operator and domain, not an assertion about the full LQG constraint.
