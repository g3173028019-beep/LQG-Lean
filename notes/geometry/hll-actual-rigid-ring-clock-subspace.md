[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Entire bare winding-ring subspace: energy cannot reveal the encoded material position

This is an operator-norm strengthening of [the bare-ring Gaussian](hll-actual-bare-ring-energy-gaussian.md) for the *unmodified* signed clock. It treats arbitrary graph-dependent superpositions of all translated straight fundamental rings, not just a single chosen vector. No coherent superposition of these kinematical geometries can repair the fixed-energy refinement failure. At the natural energy-spread time scale their still-recoverable relative quantum labels factor from a common Gaussian clock record.

On the periodic N³ graph let C_N be the span of the N² straight single z-Wilson rings, one at each transverse material position, with the identical normalized scalar product Gaussian. One can include the x and y orientations as well (3N² dimension). These are orthonormal physical Gauss spin networks with the actual area spins as labels. Distinct parallel rings disagree on 2N edge-center signs; different axial rings also disagree on 2N, since they have distinct edge directions even if they meet a vertex. Write P_C for the orthogonal projection. Let s_N be the standard deviation of the original full H in one such normalized ring. Proper axis rotations/translations give the same raw moments for every displayed basis ring, with zero mean and s_N≥2m√N. This argument applies on the algebraic source core regardless of how an extension is completed away from it.

## Exact low moments are scalar, before taking any limit

A single signed-source letter toggles at most eight edge-center parities: a Euclidean elementary boundary toggles four, the two K factors of the Lorentzian term at most eight, and the scalar and flux powers are neutral. Therefore whenever 8r<2N every off-diagonal element of H^r between distinct bare rings vanishes exactly. For all large N at fixed r this gives
```
P_C (H/s_N)^r P_C = μ_(r,N) P_C
```
as a finite code matrix, with μ_(r,N) the scalar moment of *one* ring. The previous proof shows μ_(r,N) tends to the rth standard-normal moment, even without deciding whether the ordinary vacuum has a nonzero variance per unit volume. Thus the normalized spectral law converges to G=N(0,1) on **every sequence** of unit vectors ψ_N∈C_N, with arbitrary phases and N-dependent coefficients.

For bounded continuous f, consequently
```
||P_C f(H/s_N) P_C − (∫ f dG) P_C|| → 0 .
```
For real f, failure of this norm statement would select a violating sequence of unit vectors in the code; apply the same argument to real and imaginary parts for complex f. The same holds for fixed Borel sets with Gaussian-null boundary. Uniformity over all moving interval centers of vanishing standardized width follows by contradiction and the uniform-CDF consequence of convergence to a continuous law along any chosen sequence. In particular for w_N=o(√N),
```
sup_a ||P_C 1_[a−w_N,a+w_N](H) P_C|| → 0 .
```
Equivalently, every normalized state restricted to any such true-energy window has **total** probability tending to zero in this entire bare N²- or 3N²-dimensional subspace, since ||P_C Q||²=||P_C Q P_C|| for a spectral projection Q. This is stronger than vanishing overlap with each separate ring: searching over their coherent superpositions cannot evade the conclusion. It is not a no-go for geometries dressed by additional transverse gravitational excitations.

Conversely for a fixed relative-energy interval B with p=G(B)>0, the true operation Q=1_B(H/s_N) restricted to C_N is √p times an isometry up to vanishing uniform operator error. Indeed P_C Q P_C→p I_C, so Q|C_N times its positive Gram inverse square root is an isometry for all sufficiently large N. The success probability tends to p for every logical superposition, and energy filtering need not erase its relative geometry labels. This concerns finite relative widths, not the excluded narrow absolute windows.

## The same actual clock evolution factors a common pointer from these geometries

Put U_N(t)=exp(−it H/s_N), so the original physical proper time is tℏ/s_N. For every fixed compact interval |t|≤T,
```
sup_|u|≤2T ||P_C U_N(u)P_C−exp(−u²/2)P_C|| →0.
```
This follows from the spectral result and uniform equicontinuity: the second-moment code identity implies ||H P_C||=s_N for all sufficiently large N, so ||(U_N(u)−U_N(v))P_C||≤|u−v|. The real Gaussian characteristic is also uniformly continuous. In particular the probability of finding **some** undressed original ring after true evolution converges to exp(−t²), uniformly over logical superpositions, and a successful bare-subspace read recovers the full relative state, not just a classical position label.

There is a stronger statement that need not postselect on bare return. In L²(G) let g_t(x)=exp(−itx). On any finite set of distinct clock offsets t_1,…,t_d their Gram matrix has entries exp(−(t_j−t_l)²/2) and is strictly positive: finite distinct exponentials are linearly independent on the full support of G. Form the linear synthesis map from C_N⊗span{g_(t_j)} by ψ⊗g_(t_j)↦U_N(t_j)ψ. The above compressed-unitary estimate makes its Gram operator approach identity in operator norm: the number d is fixed, the scalar pointer Gram has a fixed positive least eigenvalue, and the block entry errors are uniform over C_N regardless of its growing dimension. Polar decomposition corrects the synthesis map to an exact isometry V_N with vanishing operator error on these sampled times. A dense fixed grid and the Lipschitz estimates for both U_N(t)ψ and g_t give uniform approximation for all |t|≤T by nearest grid points. Taking grids increasingly fine by a diagonal sequence yields, at each N, a physical recovery map independent of the unknown time offset: invert V_N on its range and trace out its finite pointer (use any fixed output off its range). The recovered channel on C_N approaches identity uniformly for |t|≤T, including inputs entangled with an external reference, by the operator-norm isometry error. No efficiency or locality is claimed for this global decoding.

Thus a wide class of distinct genuine positions and axial winding orientations can carry quantum information through unknown clock offsets on this scaling, even while their bare return amplitude is nontrivially depleted. This is not a normalizable collection of fixed signed-energy eigenstates; indeed their combined success probability in a narrow absolute band vanishes. Nor is it a statement that the material position has not physically moved in the full state: it is a statement about an explicit compressed clock kernel and an asymptotic factorization of its orbit.

**Formal scope.** The core target checks arbitrary moment-order edge-parity separation, the positivity margins of the two graph scales, and the scalar-kernel identities that distinguish return amplitude from return probability. The closure of the spectral law in operator norm and finite-Gram polar comparison are analytic.
