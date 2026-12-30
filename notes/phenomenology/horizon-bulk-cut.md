[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Intermediate horizon flux, its exact CS level, and singlet entanglement

Take the real-γ ordered-puncture model of [1212.5166](https://arxiv.org/abs/1212.5166) and [1607.02380v1](https://arxiv.org/abs/1607.02380), with the precise [choice of marked charge and area count](horizon-exact-rotating-rate.md) in this lane. A word a₁,…,a_n has genuine areas A_a=u√(a(a+2)) and a fusion history 0=h₀,h₁,…,h_n=0 (neutral horizon). Uniformly sample actual basis paths with Σ A_ai in the fixed shell [A−δ,A]. For an interior fraction 0<t<1 set j to ⌊tn⌋, or to the first puncture crossing t times this word's total **physical area**. The result is independent of these two cut conventions in the limit. The observable is the intermediate doubled representation label h_j: the Casimir of the total flux of the ordered subset. It is not a constituent puncture's magnetic projection.

For ordinary SU(2), or for a CS ceiling k/√(κA)→∞, the cut has the Maxwell law
```
 (h_j+1)/√(κA) ⇒ √[t(1−t)] χ₃,                                 (1)
 κ=Σ p_a a(a+2)/(3μ),   μ=Σ p_a A_a,
 p_a=(a+1)e^(−bA_a),   Σ p_a=1 .
```
Here χ₃ is the radius of a three-dimensional standard Gaussian. In the ordinary SU(2) invariant **pure fusion basis state**, tracing out the other punctures has exactly h_j+1 equally weighted Schmidt values (probabilities 1/(h_j+1)). In particular, in natural units the mean of its von Neumann entropy over the stated path ensemble is
```
 E S_cut = (1/2)log[κA t(1−t)] + 1 − (EulerGamma+log 2)/2 + o(1),
 Var S_cut → π²/8−1 .
```
This is a bipartite random-basis-state statistic, not the black-hole entropy, a typical Haar-random superposition, or the entanglement of the entire microcanonical mixture. There is no canonical order for distinguishable punctures required by this result; it is about the specified cut (or any fixed permutation before coupling).

## True wordwise gluing, not a magnetic random walk

For a fixed allowed colour word factor its true count at the cut into the sum over h of (left multiplicity from 0 to h) times (right multiplicity from h to 0); reverse the suffix to evaluate the latter. More generally several cuts use the intermediate kernels left-to-right in the same fashion. After division by ∏(a_i+1), each segment has the exact matrix coefficient
```
 (2/K) Σ_{r=1}^{K−1} sin((d+1)θ_r) sin((h+1)θ_r) ∏ λ_a(θ_r),
 θ_r=πr/K , K=k+2 , λ_a(θ)=Σ_{m=−a,step 2}^a exp(imθ)/(a+1).
```
For ordinary SU(2) use the limit (2/π)∫₀^π. This expression comes from orthogonal sine diagonalization of the actual fusion matrices, as in [the original window derivation](horizon-neutral-diffusion-shell.md). The endpoint parity is fixed by each segment's own colours, not randomized between successive cuts.

Here are details of the conditional limiting argument. Under the exponential change of measure for the count the words at each length n have independently sampled colours p_a; one tilts back by a bounded factor inside the area window. One still weights by the exact vacuum fusion ratio. Normalized by e^(bA), the stationary full shell has size comparable to A^(−3/2) for fixed positive δ, also when K/√(κA)→w∈(0,∞). Removing stochastically atypical words of total normalized weight O(A^(−L)) for arbitrarily large L therefore costs o(1) in the actual state law. On the remaining words n∼A/μ; each macroscopic cut segment has Σa(a+2)/3 equal to its length fraction times κA (relative o(1)), a positive fraction of colour one, max a≤log²A, and Σa^r=O_r(A) for any finitely many fixed r. To justify these assertions uniformly over the random area cut: concentration of all macroscopic partial sums holds by union bounds over O(A²) index pairs; truncate at log²A and use bounded independent Bernstein estimates, with superpolynomially small discarded tails. The area crossing index/n then tends to t and the overshoot is at most the largest single area. The exact shell weighting and parity have not been replaced by an unconstrained product measure in (1).

Put V=κA. For a typical segment of length fraction s and matching parity, the character integral near θ=0 has ∏λ_a(θ)=exp(−sVθ²/2+o(1)) at θ=O(1/√V), by its Taylor expansion and the colour moment bounds. At θ=π a matching-parity segment has the identical contribution; if the parity mismatches it is exactly zero. Elsewhere the colour-one factors give |cos θ|^(c A). The same calculation uses the mesh rather than the integral for K/√V→w. On the rescaled coordinate x=(h+1)/√V, the interior-interior segment kernel tends after multiplying by √V/2 to the killed heat kernel
```
 p_s^w(x,y)=(2/w)Σ_{r≥1}e^(−π²r²s/(2w²)) sin(πr x/w)sin(πr y/w).
```
For w=∞ it is p_s^+(x,y)=[e^(−(x−y)²/(2s))−e^(−(x+y)²/(2s))]/√(2πs). With one vacuum endpoint multiply the original segment kernel by V/2 to obtain E_s(y)=∂_x p_s(0,y); with two vacuum endpoints multiply by V^(3/2)/2 to obtain Z_s=∂_x∂_y p_s(0,0). These assertions are uniform on compact rescaled coordinates away from the open endpoints; boundary derivative factors come from the explicit sine, not differentiation of an uncontrolled asymptotic error.

Dividing the glued count by the matching vacuum total and using mesh 2/√V for each *word's own* admissible parity gives all interior finite-dimensional laws with density
```
  E_(t₁)(x₁) [∏_{l≥2}p_(t_l−t_(l−1))(x_(l−1),x_l)] E_(1−t_m)(x_m)/Z₁ .
```
The normalization is exactly one by the sine-series or reflected-kernel semigroup and its endpoint derivatives; hence convergence on compact interiors already excludes mass loss at infinity or either wall. This identifies the finite-dimensional laws of the neutral Brownian excursion bridge (confined to (0,w) for finite w); a separate assertion of full process tightness in a path-space topology is not needed. At one time with w=∞ the expression gives precisely (1). For finite w the genuine cut **quantum dimension** satisfies log(d_(h,k))−(1/2)log(κA) ⇒ log[(w/π)sin(πX/w)] under X density E_t E_(1−t)/Z₁. A topological/categorical trace should not automatically be called the same conventional von Neumann entropy as in the ordinary SU(2) tensor product.

For completeness the unbounded singlet log moments in the ordinary case are valid. For either typical macroscopic segment, its vacuum-to-h coefficient is bounded by C(h+1)A^(−3/2) using |sin((h+1)θ)|≤(h+1)|sin θ| and the two Gaussian endpoint envelopes. It is also ≤C_m A^(−1)(1+h/√A)^(−m) for h≥√A. To see the latter, on the periodic magnetic-angle circle integrate by parts m times in the Fourier coefficient of sinθ ∏λ_a. For |θ|<c/log²A, log differentiation gives first derivative O(A|θ|) and higher derivatives O_j(A) using Σa^j=O_j(A); the product and its derivatives retain a Gaussian factor. The sine contributes a factor |θ| or, after differentiation, consumes one derivative. The resulting L¹ derivative bound is C_m A^(m/2−1). Mirror the other endpoint; outside those small arcs the remaining colour-one factors even after m differentiations beat every polynomial. Combining the two segment bounds and dividing by the matched even total (asymptotic to a positive constant times A^(−3/2)) dominates each selected h probability by C A^(−1/2)min(x²,(1+x)^(−2m)) up to a fixed constant, x=(h+1)/√V. This guarantees uniform integrability of the first two log moments; atypical words contribute o(1) since h≤A/u. The equally weighted Schmidt coefficients follow from SU(2) invariance: the prefix fusion selects one irrep V_(h/2); the remainder specifies an intertwiner into its dual multiplicity, which is isometric after normalization by Schur's lemma. The unique singlet in V⊗V* has reduced state I/(h+1). Finally E log χ₃=[ψ(3/2)+log2]/2 and Var(logχ₃)=ψ₁(3/2)/4, giving the displayed constants.

## Smallest actual CS level, and the peak cut charge

For any ordinary allowed path define L*=max_i (h_(i−1)+a_i+h_i)/2. Every step has even total and triangle inequalities, so L* is an integer, includes all three integrability bounds, and is *exactly* the smallest level k admitting that same entire SU(2)_k path. In particular the maximum h itself is not the exact finite-level test for general colours. On every path
```
 max_i h_i ≤ L* ≤ max_i h_i + (1/2)max_i a_i.
```
Thus under the ordinary neutral shell, for fixed w>0,
```
 Pr(max_i h_i/√(κA)≤w) , Pr(L*/√(κA)≤w)
      → √2 π^(5/2) w^(−3) Σ_{r≥1} r² exp(−π²r²/(2w²)).
```
Indeed the second finite probability at integer k is the exact shell-count ratio M_k/M_∞ by pathwise admissibility. The [two stationary prefactors](horizon-neutral-diffusion-shell.md) give Z₁(w)/Z₁(∞) shown above, continuous in w>0. The colour maximum is o(√A) on uniformly likely original words, proving the first statement too. This makes the level-diffusion crossover a cumulative observable of the *same* unrestricted neutral ensemble, not an identification of finite-k representation labels with classical Kerr angular momentum.

Native stock Lean RotatingHorizonBulkCut 44f9e40fdaac verifies exact enumeration/gluing for arbitrary finite ordered SU(2)_k words, true parity/wall admission, and the wordwise minimum-level criterion. Spectral limits, Clebsch–Gordan/Schmidt interpretation and logarithmic moments here are analytic.
