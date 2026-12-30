[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# No normal point-evaluation vector on all AL loops, even at the best complex label

Take the actual SU(2) Gauss-invariant one-circle subspace of the standard AL Hilbert space. Its orthonormal states are the unnormalized characters χ_d with doubled spin d; its Hall image at finite effective time s has orthonormal basis exp[-s d(d+2)/4] χ_d(w), w=Tr Z. Here s may be the true aℓ+2bm obtained on a simple geometric loop, not a free damping exponent inserted for counting. The squared norm of point evaluation on this one-loop subspace is therefore
  K_s(w) = Σ_(d≥0) exp[-s d(d+2)/2] |χ_d(w)|².
It is finite at each finite complex label when s>0. At s=0 it diverges everywhere, including w=0.

## Exact global minimizer

For all s>0 the *unique* minimum over the entire complex trace plane is w=0, and it equals
  K_s(0)=Σ_(k≥0) exp[-2s k(k+1)]>1.
Thus not even the best possible label gives a vacuum factor. Proof:

1. Each χ_d is the monic Chebyshev polynomial U_d(w/2) with d simple roots in (−2,2). Projection onto the real axis decreases each |χ_d|; the d=1 term decreases strictly if Im w≠0. For real |w|>2 all magnitudes are at least their value at the nearest endpoint, strictly for d=1.
2. For w=Tr g with g∈SU(2), character orthogonality implies K_s(w)=∫_K k_(2s)(ghg⁻¹h⁻¹) dh, where k_t is the actual compact heat kernel with Fourier multiplier exp[-t j(j+1)]. Conjugate g to (cosθ,0,0,sinθ) as a unit quaternion. Its commutator trace with h has exact value 2−4sin²θ(h_x²+h_y²). Thus its geodesic distance from the identity is maximal pointwise at w=0, strictly so for almost every frame h if |sinθ|<1.
3. The compact SU(2) kernel is strictly decreasing as a function of angular distance on (0,π). For completeness, start the round S³ heat flow from smooth radial nonincreasing densities peaked at the identity and tending to a delta. The first radial derivative evolves by a positive multiple of v''+2cotθ v'−2csc²θ v, with v=0 at its two endpoints. A positive interior maximum is excluded by the maximum principle. Pass to the heat-kernel limit; analyticity and its nonzero spin-half Fourier coefficient rule out any interval of constancy. The chosen overall Casimir normalization affects only positive time scale. This proves the strict minimum. At w=0 all odd d vanish, and χ_(2k)(0)=(−1)^k.

A purely finite check already gives a uniform gap: with A=e^(−3s/2), B=e^(−4s), the first nonvacuum spins alone cost A|w|²+B|w²−1|² ≥3B/4. In particular this obstruction needs neither a rare large-spin tail nor a smooth-label assumption.

## A countable family versus a true continuum label

On n edge-disjoint circles the squared norm of an evaluation label on their tensor product of class-function polynomials is ∏_(i≤n)K_(s_i)(w_i). This is exact by independence of AL edges and independent heat on the disjoint loops. On the closure for countably many such circles, bounded point evaluation is therefore equivalent to finiteness of the increasing product. One direction is Cauchy–Schwarz; the converse follows already by testing finite truncations of the Riesz vector at every finite n. The vacuum overlap of the normalized finite evaluation vector is the reciprocal square root of this product. If it diverges, the normalized vectors converge weakly to zero on this Hilbert subspace (test a finite cylinder, then use its density). None of this identifies raw point evaluation with a quantum probability law.

For positive individual s_i, existence of *any set of labels at all* allowing finite product is equivalent to Σ_i exp(−4s_i)<∞. Necessity is the minimum just proved. For sufficiency choose w_i=0 on all circles: the remaining series at each i is exp(−4s_i)+O(exp(−12s_i)) as s_i→∞. These jointly specified traces are allowed genuine generalized real-connection data on the disjoint system (also extendable by finite-intersection compactness there). If the bounded complex labels obey |w_i|≥c>0, the criterion is instead Σ_i exp(−3s_i/2)<∞: the d≥2 tails are O_R(exp(−4s_i)) for s_i bounded away from zero, by |χ_d(w)|≤(1+R)^d. In the test family s_i=κ log(i+1), the critical κ is respectively 1/4 optimally and 2/3 for a nonzero uniformly bounded-away fundamental readout. Equality does not suffice.

In the actual continuum projective AL setting at *fixed finite* a,b there are infinitely many spatially disjoint smooth or fixed-corner circles of uniformly bounded q-length. Thus the evaluation norm grows at least geometrically on this subsystem for **every generalized complex label**, including all smooth backgrounds: there is no common normal coherent vector implementing its evaluations on all finite graphs. A one-loop or any fixed finite-graph Hall coherent state remains perfectly normal. This does not contradict an isometric Hilbert-space completion of holomorphic cylinder polynomials, or the possibility of distributional coherent functionals or states in a different representation. Only Gauss-invariant Wilson tests were used, so keeping the color gauge unphysical does not remove the obstruction.

## Verification boundary

Native Lean 4.37.1 LQG.Kinematics.ALCoherentWilsonEvaluationCost, SHA-256 e9a747311923b495a2ee0d0e0d1aeab38aebb878e293e23879aafc3fd38d7989: exact integer/half-integer character selection at the optimizing trace, positive uniform lower bound on the complex plane from the two actual magnetic lines, and the genuine quaternion commutator displacement for arbitrary Haar frame. Analytic monotonicity of the compact heat kernel and the infinite product argument are supplied above, not claimed as new Mathlib receipts. Framework: [Hall](https://doi.org/10.1006/jfan.1994.1064), [ALMMT coherent transforms](https://arxiv.org/abs/gr-qc/9412014), [Bahr–Thiemann, gauge-invariant SU(2) coherent states](https://arxiv.org/abs/0709.4636).

