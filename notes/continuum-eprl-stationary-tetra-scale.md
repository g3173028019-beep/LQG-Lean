[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Large noncollapsed tetrahedral geometry stationary under the original strip transfer, with an explicit confidence bound

CP17 continuum #363. The inverse-boundary construction #362 can put a regular semiclassical state at a prescribed cut, but it need not remain regular at later cuts. Here prove a distinct positive result with **no inverse preparation, no step-dependent cap state and no postselection**. At a single generic fixed positive γ, for every required confidence 1−ε and all sufficiently large equal spins j there is a native transfer eigenstate w_j whose four face areas are sharp, whose six mean intrinsic angle cosines are exactly −1/3, and whose physical volume stays noncollapsed on the area scale with probability at least 1−ε. These readings persist through *every* number of actual rim subdivisions, not only one target cut. Nonvanishing volume relative to area is not the claim that all angular uncertainties vanish.

## Actual signed-grasp spectral density and a finite physical quantile

Write d=2j+1, the dimension of the true four-equal-spin singlet W_j. The geometry lane's magnetic/recoupling calculation (geometry/generic-four-spin-volume) gives Q=J₁·(J₂×J₃) as a zero-diagonal Hermitian tridiagonal matrix in the (12) intermediate-spin basis 0,…,d−1. After a harmless diagonal phase convention its positive bonds are

  h_k = k²(d²−k²)/(4√(4k²−1)),   k=1,…,d−1 .

These are the bonds of Q, not those of 4Q; h₁=√3/4 at j=1/2. Uniformly over k, h_k/d³=a(k/d)+O(1/d), with a(x)=x(1−x²)/8. Indeed the ratio to a is (1−1/(4k²))^{−1/2}, whose deviation from 1 is O(k^{−2}); a(k/d)≤k/(8d). The tridiagonal operator norm after division by d³ is bounded by twice the maximum normalized bond. Therefore the empirical spectral probability of Q/d³ has support in a common compact interval.

For fixed moment order t, its normalized trace is the sum over length-t closed nearest-neighbor walks on the genuine ordered cut-spin interval, divided by d. For starting points distance >t from an end, there are binom(2s,s) simple return sequences if t=2s, none at odd order. The product of the normalized bonds for each such sequence differs from a(k/d)^t by o(1) uniformly: all involved k' differ by at most t, and a is uniformly continuous. Endpoints contribute O_t(1/d). Thus the t=2s limiting moment equals binom(2s,s)∫₀¹a(x)^{2s}dx, and the odd moments vanish. Equivalently the limiting law is that of

  Y = [U(1−U²)/4] cos Θ,

for independent U uniform on [0,1], Θ uniform on [0,π]. Compact support and polynomial approximation give weak convergence, with no assumptions on eigenvector distributions. Y has no atoms: the two endpoints in U have zero measure and otherwise its conditional cosine law is atomless. In particular the small actual signed volumes are not a positive fraction in the limit of a sufficiently small relative threshold.

For 0<ε<1 take η=ε/4 and δ_ε=3ε²/256. On η≤U≤1−η the factor U(1−U²) is at least η(1−η²)≥3η/4 by concavity and comparison of endpoints. The excluded U measure is 2η. Since P(|cosΘ|≤η)=(2/π)arcsin η≤η, it follows that P(|Y|<δ_ε)≤3η=3ε/4. By atomlessness and weak convergence, for all sufficiently large j the actual spectral projector

  Π_j = 1_{|Q|≥δ_ε d³}

has rank at least (1−ε)d. This is a rank statement about the *physical* Gauss space, not an assertion that a specific state is sampled uniformly.

## Extract a stationary, isotropic actual transfer state

On the homogeneous physical strip of #362 the one-cell original full integrated operator V_j=V(j;j,j,j) is Hermitian positive and intertwines the permutations of the three middle paths. Choose γ outside the single countable exceptional set of #362, so V_j is invertible for every finite j (no uniform lower scalar bound is needed). Simultaneously diagonalize V_j and the true unitary three-cycle R of these middle face slots. In that orthonormal basis the mean of <w,Π_j w> over the d basis vectors is exactly rank(Π_j)/d. Thus at least one *joint eigenvector* w_j has physical Born probability ≥1−ε of passing the genuine nonzero signed-grasp threshold. Π_j does not need to commute with V_j and is never inserted into the preparation or the intervening dynamics. This is an existence and finite-dimensional selection criterion, not a computation of the eigenvector for a specific conventional numerical γ.

On every true spin-j singlet the fourth flux equals minus the sum of the other three. In a three-cycle eigenvector the three middle-middle mean dot products coincide. Since all individual Casimirs are j(j+1), squaring the sum of the three middle fluxes gives each common mean −j(j+1)/3. Taking its dot with a middle flux gives the same value for all the fourth-face pairings. All six mean cosines are thus exactly −1/3 in w_j, irrespective of the multiplicity of its transfer eigenvalue. Every area is exactly a_j=c_A√j(j+1). If V_phys=κ_V√|Q| and A_tet=4a_j, then A_tet³=8 c_A³(d²−1)^{3/2}. Hence

  P_{w_j}( V_phys² / A_tet³ ≥ κ_V² δ_ε/(8 c_A³) ) ≥ 1−ε .

Both constants are fixed physical quantities; the bound is independent of j and the number of time subdivisions at the prescribed confidence. There is also a uniform upper bound on this dimensionless ratio, from the same true bond norm estimate. The explicit lower quantile is deliberately conservative.

Prepare this same w_j at the physical cap of the open triangulated strip, with the reflected conjugate at the far cap. At every actual step V_j w_j=λ_j w_j with λ_j>0; propagating from either cap multiplies its ket only by a scalar. Thus every intervening true cut has the same normalized positive state and the above measurements. Across a finite triangulated polygon disk, prepare the product of these eigenstates on the actual independent W_t with the same matched physical face spins. The original strip tensor-product transfer propagates the whole state. For a specified n-tetra patch choose the per-tetra failure threshold ε/n to obtain simultaneous noncollapse of all actual commuting tetrahedral volumes with probability ≥1−ε; alternatively fixed per-site ε gives a nonzero extensive-volume density. The bulk boundary area is still the ordinary boundary of the cut, not the sum of all interior faces. No repeated pinning at internal times, inverse eigenvalue in the ket preparation, or change of the EPRL dynamics is involved.

This does not show the normalized trace with *unknown* external state selects these eigenvectors, or that they sit at the top eigenvalue. A normalization scalar may be very small. Six isotropic mean cosines plus a high-probability noncollapse bound need not make any set of noncommuting dihedral-angle readouts sharply classical or exactly match a neighbor's three quantum lengths. At fixed G a large-j tetrahedron is physically large; it is not a limit refining space below the area gap. The extra result relative to #362 is persistence of controlled macroscopic **intrinsic geometry**, at arbitrarily many intervening actual cuts, without inverse boundary conditioning.

Lean EPRLStationaryTetraScale verifies the polynomial rescaling of the true squared bond, endpoint comparison, finite quantile constants, and the equal-Casimir/cyclic Gauss expectation identity. The spectral weak limit and choice of an eigenstate are the analytic finite-dimensional trace argument above, not represented as a fully kernel-checked continuum theorem.
