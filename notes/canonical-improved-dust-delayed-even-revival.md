[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Long dust-clock dephasing of the parity-even recollapsing universe from the actual spectrum

The finite macroscopic clock theorem does not answer what happens after a growing number of recollapse cycles. For the original confining [Husain–Pawłowski shift and cosmological-volume term](https://arxiv.org/html/1108.1147v1), now fix the reflection-symmetric half-offset s=1/2. On the logarithmic time scale the two orientations exchange on every fixed bulk level (if orientation is marked). More importantly, with **physical even parity only**, no slipped-in zero-volume state and no orientation measurement, there is an order-one delayed change of an ordinary absolute-volume measurement. At integer times when the continuum would have revived exactly, the two-lowest-bulk-level state switches its near-volume probability by 4√2/e² ≈ 0.7656. This follows from the *second* term in the true spectral splitting, not a fitted finite grid.

## Exact parity rank-one problem and its control near isolated poles

Retain A,B>0, η=√(B/A), γ=2 asinh(ηδ/2), C_δ=δ/(2A sinh γ), C=1/(2√(AB)), ω=1/C (energy), T_B=2πħ/ω from the confining packet. Fold to x_k=δ(k+1/2)>0 with the normalized parity isometries. On ℓ²(k≥0) let D denote the TRUE odd inverse K_(δ,−)^−1 in this paragraph. The true even inverse and the common scale Z are

    K_(δ,+)^−1 = D + 2 C_δ |v><v|,
    v_k=exp(−γ(k+1/2))/√(k+1/2),
    Z=||v||²=log coth(γ/2).

Indeed the exact parity kernels are C_δ [exp(−γ|j−k|) ± exp(−γ(j+k+1))]/√[(j+1/2)(k+1/2)]; the norm sum is twice the odd-power series for artanh(exp(−γ)). Let D₀=K_B^−1 on the single continuum half-line; its simple poles as an inverse-operator spectral problem are ν_m=C/m, m=1,2,…. Bulk-level indexing m=1,2 below excludes the extra true even soft ground.

We need better error control than pointwise spectral convergence. In cell embedding J the explicit odd image kernel gives ||J D J*−D₀||_HS=O(δ^(1/3)). Here and below small powers of δ are understood in fixed units. For completeness: on min(x,y)<ε both kernels are bounded by C' exp(−c|x−y|), so the Hilbert–Schmidt contribution is O(√ε). On min(x,y)≥ε, ε≫δ, approximate centers x_j,x_k by x,y with errors ≤δ, γ/δ=η+O(δ²), C_δ=C+O(δ²). The mean-value bound on the free exponential is O[δ+δ²|x−y|]exp(−c|x−y|), and that on its image factor 1−exp(−2η min(x,y)) is O[δ+δ²min(x,y)]exp(−c min(x,y)). Changes of reciprocal square roots are relative O(δ/ε). These give the same square-integrable dominating envelope as in the full-line note times O(δ/ε), after harmless shrinking of the exponential rate. Take ε=δ^(2/3). Thus the m-th odd inverse level ν_(m,δ)=C/m+O_m(δ^(1/3)), with the same rate for its one-dimensional projection.

Write w(x)=e^(−ηx)/√x; w is integrable but not square integrable. The embedded Jv converges to w in L¹ with error O(√δ): the first cell costs O(√δ), and away from it integrate the elementary derivative bound O(x^(−3/2)e^(−c x)+x^(−1/2)e^(−c x)) against the cell width. The replacement γ/δ→η is smaller. The normalized continuum eigenfunction f_(m−1) in the previous note gives

    b_m=∫ w f_(m−1) dx = m^(−1/2) ∫₀∞ e^(−y)L_(m−1)^(1)(y)dy = 1/√m.

The last integral is the alternating sum of the nonconstant part of Pascal row m after the factorial moments cancel. Therefore b_(m,δ)=<v,odd_(m,δ)>=1/√m+O_m(δ^(1/3)√Z+√δ), with phases chosen consistently. Furthermore D₀^(1/2)Jv→D₀^(1/2)w in L²: this is well defined by approximation in L¹, since the odd inverse integral kernel is bounded and hence ||D₀^(1/2)u||²≤const ||u||₁². These estimates allow isolating the m-th pole with an absolute o(1) ERROR in the scalar secular equation, even at distance of order 1/Z.

For an even eigenvalue E=e/C just above the m-th odd energy, put ν=1/E=C/e. The exact rank-one eigencondition away from the odd spectrum is

    Z = ν/(2 C_δ) + <v, D(D−ν)^−1 v> .

The tail excluding the distinguished m-th odd projection has a finite limit at ν→ν_m:
    Σ_(k≠m) m/[k(m−k)] = H_(m−1)−1/m ,
where H₀=0 and H_j is the j-th harmonic number. To see convergence at the near pole, the function D(D−ν)^−1 times the complementary spectral projection is uniformly analytic on fixed disjoint spectral contours off the selected cluster (give the selected contour value zero). Replacing JDJ* by D₀ in this regular functional calculus costs O_m(δ^(1/3) Z)=o(1) in the preceding scalar expression. On D₀ its remaining factor is D₀^(1/2) times a uniformly bounded reduced resolvent times D₀^(1/2), so the singular source limit just justified applies. For the finite sum evaluation, below k=m the two partial fractions each sum to H_(m−1); above m the difference 1/(m+j)−1/j telescopes to −H_m.

The distinguished pole is ν_(m,δ)|b_(m,δ)|²/(ν_(m,δ)−ν). The rank-one secular function is monotone between poles, and comparison on either side of a fixed multiple of 1/Z pins the unique near-pole root; equivalently use multiples 1/2 and 2 of ν_m/(mZ) for the inverse-level distance. Thus e−m is of order 1/Z and positive. In this region replacing its odd pole and residue by ν_m,1/m costs O_m(δ^(1/3) Z²+δ^(1/3)Z^(3/2)+√δ Z)=o(1). The pole term now equals e/[m(e−m)]=1/(e−m)+1/m. The remaining term ν/(2C_δ) tends to 1/(2m). As a result the actual even and odd energies satisfy at every fixed m

    E_(m,−)/ω = m+O_m(δ^(1/3)),
    E_(m,+)/ω = m + 1/Z + [H_(m−1)+1/(2m)]/Z² + o_m(1/Z²).

In particular the *leading splitting of every fixed bulk doublet is the same* ω/Z, twice the leading soft-ground energy; the subleading splitting depends explicitly on the mode. These asymptotics do not assume any exact spectral degeneracy or periodicity at nonzero δ.

## Two measured long-clock effects

1. Start in the sum of the suitably aligned true even and odd states for any fixed m, divided by √2. Its wave function tends to a single orientation. At the integer number of continuum cycles k_δ=floor(Z/2), the relative parity phase tends to π, the odd phase returns to one, and the state tends in the sense of its volume distribution to the opposite orientation. The same cycles do this simultaneously for any fixed finite collection of bulk doublets. If triad sign is gauged, neither the initial orientation preparation nor the resulting sign change alone is proposed as a physical absolute-volume experiment.

2. **No orientation marker, no odd states, no soft ground.** Prepare equally the true first and second even bulk eigenstates, with their positive-half profiles chosen to converge to f₀,f₁. Norm convergence of the corresponding one-dimensional even projections follows from the previous bulk-cluster result restricted by parity. In the true even subspace the two energies have C₁=1/2 and C₂=5/4 as the coefficients of 1/Z², so their difference is 3/4. Take the actual instant t_δ=k_δ T_B, k_δ=floor(2Z²/3). Integer continuum phases are exactly one, the common 1/Z shift cancels, and the measured relative phase tends to π. The prepared sum has become the difference, up to an irrelevant phase, to vanishing norm error in the corresponding two true modes.

   Measure the invariant ordinary event |x|≤1/η. On the folded continuum half-line, for Y=2η x_cut,
       ∫₀^(x_cut) f₀ f₁ dx = (1/√2)∫₀^Y y(2−y)e^(−y)dy
                               = Y² e^(−Y)/√2.
   At Y=2 the cross term changes sign. Hence the initial bin probability MINUS the final bin probability tends to 4√2 e^(−2) ≈0.7656. All probes here are bounded and parity even; norm convergence of the actual two preparations makes the sharp bin admissible, since the threshold has zero continuum measure. This is a specific positive macroscopic measurement that separates the true delayed dynamics from the naive extension of the finite-time uniform revival. Fixed numbers of cycles still revive in the limit; only their growth with δ has changed.

**Reproducible scale check, not proof.** A single short tridiagonal calculation at A=B=1 truncated at |x|=20 gave at δ=0.002 the first two even bulk energies 2.29644521, 4.32662322, their odd partners 1.99999700, 3.99998600, and soft ground 0.14222280. The logarithmic convergence is slow; no coefficient above is extracted by fitting these values. The stock Lean leaf proves the finite Pascal/termwise Laplace cancellation for all rows, the telescoping regular-tail identity, two-mode phase arithmetic and bin contrast. The moving-pole estimates, spectral and proper clock limits remain analytic. This is a result for the parity half-offset, confining reduced sector, not all polymer offsets and not unrestricted LQG.
