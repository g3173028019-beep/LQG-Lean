[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The genuine finite-spin HLL clock has a macroscopic Gaussian fluctuation law with separately measurable volume and intrinsic mass contributions

Fix the microscopic ħ; do not scale any spin, coupling, holonomy or local Hamiltonian word. A periodic three-dimensional array of initially separable geometric Wilson qubits has an extensive positive mass and a **strictly nondegenerate normal spectral law** in the true proper-time central-limit scaling. An additional true AL-volume phase separates fluctuations due simply to the number of occupied contacts from the intrinsic quantum mass width of one active contact. This does not take independent-copy dynamics for granted: all contacts evolve under one original local, unbounded HLL Hamiltonian on the FULL connected cubic lattice.

## Input, exact means and covariances

Let R bound the original local root's edge support diameter on a large cubic lattice, uniformly in the period. This follows directly from locality of the K commutators (disjoint local factors cancel) and the spectral root of a local closed operator tensored with spectator identity. In a material cube use two rectangular Wilson loops, one in the +x,+y plane, the other in the −x,+z plane, meeting only at a corner. These are the two-square construction with both x sides made long. Make the x spans >10R+10 on both loops. In particular each loop has three links pairwise farther than one root-patch diameter. Choose the fixed cubic cell side ℓ large enough that the rectangular molecule lies in its interior with a blank buffer >4R. Tile an isotropic periodic (ℓk)³ graph by K=k³ such cells. Each pair of extended loops still has exactly one active four-valent center, with the same exterior plaquette and old singlet; all other stars miss an axis and are annihilated identically. Its finite fully occupied state χ has total AL volume v>0, true mean mass m>0 and variance d≥0. These three constants are INDEPENDENT of k. Gaussian clock holds at all β>0 and real Λ; Brown clock holds at parameters satisfying the established local activation witness. No strict value of d is assumed.

In every cell prepare |+⟩_A |+⟩_B with the 0 / normalized fundamental loop-character basis, all other links empty. Φ_K is a pure product over 2K Wilson qubits, and over material-cell edge blocks. Each of its 4^K logical words has weight 4^(−K). An on-site contact is active only for 11. For one root or the inner product of two root images, off-diagonal words make zero contributions: on a loop on which they differ, at least one of the three separated links lies outside the union of the two patches. Its old spin zero versus half is preserved on the corresponding spectator edge. This argument for quadratic forms does not suppose the state is in the domain of every product h_v h_w.

On a word with b active contacts, HΦ_word is the sum of the b actual local-root images. Distinct centers have disjoint material-cell supports. Consequently its conditional mass mean and variance are bm and bd, and its total volume is exactly bv. The first two moments of the pure superposition therefore agree with those of these conditionals and a binomial b~Bin(K,p), p=1/4. Directly, for symmetric covariances or the unsymmetrized covariance with V on either end,

    EH_K=pKm,                          EV_K=pKv,
    Var H_K=K[pd+p(1−p)m²],           Var V_K=Kp(1−p)v²,
    Cov(H_K,V_K)=Kp(1−p)mv (real).

The conditional spread d belongs to the genuine single active quantum state. The strictly positive lower bound Var H_K/K≥3m²/16 is not mistaken for evidence that d itself must be positive. Mass and volume per material cell converge in probability to positive constants; a noncollapsed three-dimensional center exists in each occupied contact, not at every site.

## Removing the spin cap without a many-body unbounded-propagation assumption

Write H=Σh_w for the original positive form-sum Hamiltonian. For J≥1/2 use a temporary local spin cap P_{w,J} on the finitely many edges in the actual support of h_w and let h_{w,J}=P_{w,J}h_wP_{w,J}. This is a bounded local operator because that fixed cap has finite rank on those edges and every finite Peter–Weyl vector is in the domain. H_J=Σh_{w,J} preserves the GLOBAL product cap; Φ_K is inside it. Neither H_J nor its dynamics is used in the final result. In particular simply replacing h by a polynomial in T would be unjustified for a growing graph.

For every globally capped vector ξ, (h_w−h_{w,J})ξ=D_wξ where D_w=(1−P_{w,J})h_wP_{w,J}. All resulting out-of-cap edges are in that patch and at least one is there. Two disjoint patches therefore have orthogonal leakage outputs on ANY such vector, including an entangled one. If each patch overlaps at most D−1 others, the norm bound follows by the elementary two-term Cauchy inequality on overlapping pairs:

    ||(H−H_J)ξ||² ≤ D Σ_w ⟨ξ,B_w ξ⟩,       B_w=D_w†D_w bounded and local.

The actual domain suffices: the globally capped space is finite-dimensional for each finite graph, every one of its vectors lies in Dom(H), and the original H acts there as the sum of the actual local h_w. Initially put e_J²=K^(−1) Σ_w||D_wΦ_K||²; this is independent of large k. Only finitely many material-cell types and finite-dimensional initial magnetic supports enter; for each, (1−P_{w,J})h_w tends strongly to zero on the fixed initial vectors. Thus e_J→0. We need not suppose that h_w maps every initially finite-spin vector to a finite-spin vector.

For fixed J the commutator [H_J,B_w] has norm bounded by C_J independent of k: only a bounded number of bounded local terms meet B_w. Hence for |t|≤|u|/sqrt(K), in the capped evolution the sum of expectations of B_w divided by K is at most e_J²+ℓ³ C_J |u|/sqrt(K). Duhamel on the finite capped domain, and the orthogonality bound above, yield

    ||(exp(−iuH/sqrt(K))−exp(−iuH_J/sqrt(K))) Φ_K||
      ≤ |u| sqrt(D) sqrt(e_J²+ℓ³C_J |u|/sqrt(K)).

Here the time variable multiplying mass is the physical proper time divided by ħ. First take k→∞ at FIXED J, then J→∞. This is a norm bound for the actual characteristic vector, not a moment-series argument for products of unbounded true roots. Both means are exactly equal in Φ_K; the difference between square roots of the true and capped variances divided by K is ≤sqrt(D) e_J. More precisely this is |sqrt(Var(H)/K)−sqrt(Var(H_J)/K)|. Off-order high moments on the unbounded system have not been assumed.

## Gaussian law and the true volume compensation

For completeness, consider first fixed J. Initially the state is an exact product over material-cell blocks. Each capped term meets only boundedly many neighboring blocks. The ordered joint cumulant of any fixed tuple of local terms vanishes if its block-overlap graph disconnects: the parts commute and their subword expectations factor for this product input. This follows from the set-partition moment–cumulant identity, keeping each block's internal order as in the given word. For each fixed length j there are only O_j(K) connected tuples, and every one has bounded expectation at fixed J. All cumulants of normalized centered sums of order j≥3 thus vanish as K^(1−j/2). The same argument applies jointly to the capped energy and the sum of bounded on-cell observables V_bit=v Σ_i |11⟩⟨11|_i. On the initially occupied logical subspace exp(irV_bit) and the TRUE exp(irV_tot) act identically for every real r. This replacement is used only at the outside of an ordered two-readout amplitude; no assertion that V_bit is the evolved microscopic volume operator is involved.

The limiting Wick pair coefficients for the two variables are real: the mixed coefficient is exactly p(1−p)mv for every cap, because the initial VΦ is still in the global cap; the energy coefficient is the finite-range covariance of H_J. Thus the limiting fixed-J mixed moments are those of a *classical* centered bivariate Gaussian. Passing to the ordered exponentials is justified without formal uniform moment expansions: use fixed Taylor polynomials for each unitary vector and Cauchy–Schwarz. The squared vector remainder for degree j is bounded by |t|^(2j+2) times the corresponding marginal moment of order 2j+2 divided by ((j+1)!)². In the limit k→∞ these marginal moments are Gaussian; the resulting bound tends to zero as j→∞ for each fixed t. The same argument works for zero marginal variance. The two-parameter proper-time/volume amplitude can now be uncapped because the left testing vector exp(irV/sqrt(K))Φ_K always has unit norm, and the norm Duhamel estimate applies to the right energy-evolution vector.

With u conjugate to mass, r conjugate to volume, and all quantities in the exponential centered by their actual means, the result is

    lim ⟨Φ_K, exp[−ir(V_K−Kpv)/sqrt(K)] exp[−iu(H_K−Kpm)/sqrt(K)] Φ_K⟩
       = exp{−[p(1−p)(mu+vr)² + p d u²]/2}.

In particular the GENUINE true mass law has variance density pd+3m²/16>0 (p=1/4); this is not the artificial spin-cutoff Hamiltonian's law. The corresponding physical observation time is t_phys=ħu/sqrt(K), at fixed ħ. Choosing the actual volume phase r=−mu/v cancels the random-number-of-contacts contribution completely and leaves exp(−p d u²/2). It separately measures the intrinsic mass dispersion of one occupied contact, even if that dispersion happens to be zero. No claim has been made here about an all-time macroscopic GR limit or finite-time causal propagation.

The targeted Lean leaf proves the disjoint spin-leakage sectors for arbitrary edge predicates, the exact binomial occupation second moments at every K, and the echo's covariance polynomial. Local operator domains, ordered mixed cumulants, the unbounded spin-cap removal and the normal limit are the analytic part above, not misreported as machine-checked functional analysis.
