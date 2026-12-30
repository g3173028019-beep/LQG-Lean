[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exactly one soft near-zero-volume channel per shifted sector, with true clock persistence

In the macroscopic limit of the original [Husain–Pawłowski dust Hamiltonian (11)](https://arxiv.org/html/1108.1147v1), the preceding strong theorem recovered the entire Bessel dynamics for fixed macroscopic profiles, yet detected a maximal loss of uniform control at volume zero. Here the extra physics is identified rather than just bounded away. On the original, untruncated quantum Hilbert space **every bounded-energy small-volume measurement asymptotically counts ONE state per strictly shifted sector**, including over increasing true-clock windows. There is a constructive two-scale limit: the continuum Schrödinger evolution together with one frozen concentration amplitude. No new zero-energy eigenvector of a fixed strictly shifted infinite lattice is posited.

## A sharp spectral isolation calculation

Use H_δ=(A/δ)√q(2−S−S*)√q, q_n=|n+s|, with 0<s<1 as in canonical-improved-dust-macroscopic-propagation.md. The region W_N={−N,…,N−1} has macroscopic radius L=Nδ (its endpoints differ from ±L by at most δ). Temporarily restrict its energy form to vectors zero outside W_N: this is Dirichlet compression INCLUDING the two bonds to the exterior, not a change of the true clock. Write w_n=1/q_n and g_n=√q_n u_n. Norm and unscaled Dirichlet energy are

    ||u||² = Σ_W w_n |g_n|²,   Q(g)=Σ_all bonds |g_(n+1)−g_n|².

Let c=0 or −1 be an index closest to zero volume, so d_s=q_c=min(s,1−s). The two arm lengths from c to the exterior pinned sites are N and N+1; their combined capacity is κ_N=1/N+1/(N+1). Set Z_N=Σ_W w_n. Uniformly in the offset,

    Z_N = 1/d_s + 2 log N + O(1).

Indeed, excluding c, q_n=|n−c|+O(1/2) and the errors relative to 1/|n−c| are summable uniformly. For ALL vectors, whether or not they vanish outside W_N, telescoping from c and Cauchy's inequality give

    Σ_W w_n |g_n−g_c|² ≤ Q(g) Σ_W |n−c|/q_n ≤ 4N Q(g).                (1)

Here Q may be replaced by its interior-bond sum in (1). For Dirichlet vectors, Cauchy separately towards the two outer pinned points also gives Q(g)≥κ_N |g_c|². Equality at prescribed central value is attained by the piecewise linear tent decaying to each pinned endpoint. For the tent with g_c=1, its squared norm is Z_N−O(1) uniformly: the norm deficit is bounded by 2 Σ w_n|n−c|/N ≤8. The norm inequality ||u||≤|g_c|√Z_N+2√(NQ) and the tent yield explicit brackets for the lowest Dirichlet energy:

    (A/δ)/(√(Z_N/κ_N)+2√N)² ≤ λ₁ ≤ (A/δ)κ_N/(Z_N−8),   Z_N>8.

Thus λ₁=(A/δ)κ_N/Z_N [1+O(Z_N^(−1/2))] uniformly even if s depends on the mesh. At fixed shifted s this is asymptotic to A/(L log N), with coefficient one. The second Dirichlet eigenvalue instead satisfies λ₂≥A/(4L): every two-dimensional space has a vector with g_c=0, and (1) applies. For N≥8 the order is sharp: two disjoint tents on opposite outer subintervals of length comparable to N have Q≤C/N and weighted norm bounded below by a positive constant (width of the plateau and q are both of order N). Their span costs ≤C A/L. The ground state is unique and can be taken positive by irreducibility of the real tridiagonal matrix. At s=1/2 the actual box and Hamiltonian are reflection symmetric and uniqueness makes that state parity EVEN.

Independent exact inverse: on 1,…,D−1, with vanishing endpoints 0,D, the unsandwiched Dirichlet inverse is G_ij=min(i,j)(D−max(i,j))/D. The compressed inverse is (δ/A)√w_i G_ij √w_j. For D=2N+1 the center inverse is κ_N^−1 as above. This supplies an exact finite reconstruction unrelated to a guessed power-law fit; the companion Lean leaf proves the every-site source and endpoints. As a normalization test, s=1/2,N=2 has lowest even eigenvalue (7−√37)A/(4δ) and lowest odd one (9−√21)A/(4δ), from the actual two parity blocks.

## A true energy/volume detector with one singular value left

Let P_N be the projection onto W_N in the FULL original lattice, Π_M=1_[0,M](H_δ) its true energy projection (M>0). Write ξ_N=P_N√w/√Z_N. Since projecting onto ξ_N is the best constant-g fit, (1) implies

    ||(P_N−|ξ_N><ξ_N|) Π_M|| ≤ 2√(LM/A).

Let φ_N be the normalized positive Dirichlet ground state extended by zero. Its mean TRUE infinite-chain energy is exactly λ₁, by the Dirichlet form, though φ_N is not a true eigenstate. Eq. (1) shows its norm distance from ξ_N, with phases aligned, is O(1/√Z_N). Chebyshev on the true full spectral measure gives ||(I−Π_M)φ_N||≤√(λ₁/M). Consequently

    || P_N Π_M − |φ_N><φ_N| || ≤ 2√(LM/A)+O(Z_N^(−1/2))+√(λ₁/M).    (2)

The adjoint bound holds for Π_M P_N. If L→0 and L Z_N→∞ in fixed units, the right side tends to zero. For example one may set N=floor[L₀/(δ√log(L₀/δ))]. Thus the largest singular value tends to one, the second and every later singular value tend to zero. This classifies the previously observed norm discrepancy, with an operator-norm statement over ALL low-energy input states, not just a single trial function. On the even half-offset it is a physical absolute-volume detector. At s=0 with the zero site retained, (2) uses φ_N=|0> and on the remaining two half-ladders g_0=0, so the same conclusion follows without a logarithmic trial. If the zero site is excised at s=0, the resulting unshifted detector norm on the two remaining ladders tends to zero. No dimension bound across an arbitrary direct sum of offsets is asserted.

## The extra channel is stationary in actual dust time

With U_δ(t)=exp(−itH_δ/ħ), positivity and 2(1−cos x)≤2|x| imply
    ||(U_δ(t)−I)φ_N||² ≤ 2 |t| λ₁/ħ.
Because U_δ commutes with Π_M, the true Heisenberg near-zero-volume detector satisfies

    sup_(|t|≤T) ||U_δ(t)* P_N U_δ(t) Π_M−|φ_N><φ_N||| 
       ≤ RHS(2) + 2√(2T λ₁/ħ).

This holds uniformly even on growing macroscopic clock windows T=o(ħ/λ₁), not merely at a single initial time or with an artificial reflecting cavity. For bounded-energy preparations, repeated finitely many of those observations give the same one-channel result, by contraction, the displayed bounds, and ||(I−Π_M)φ_N||→0. An ordinary continuum low-energy state's corresponding absolute-volume occupation is instead ≤4LM/A by the continuum form inequality H≥A/(4|x|).

There is also a positive asymptotic encoding. If J_δ denotes the cell embedding, define D_δ(f,z)=J_δ* f+z φ_N for (f,z)∈L²(ℝ)⊕ℂ. Since the ground-state support shrinks, J_δ φ_N tends weakly to zero, hence ||D_δ(f,z)||²→||f||²+|z|². The full clock intertwines asymptotically on each compact time interval:

    U_δ(t) D_δ(f,z) − D_δ(exp(−itH/ħ)f,z) → 0 in norm.

Use the genuine strong propagation theorem for f and the preceding persistence estimate for z. Thus a superposition of macroscopic universe and near-zero-volume amplitude has an actual precursor on each lattice. The additional component is a two-scale concentration state only, not a normal state in the ordinary continuum L², not a finite-offset nonzero dust mass at zero volume, and not a proof that the entire unresolved continuum LQG Hilbert space is a direct sum with a vacuum. Strong convergence on the fixed macroscopic Hilbert space remains undisturbed.

**Verification boundary:** exact source/end values of the Dirichlet Green matrix for all finite sizes, center capacity numerator, and parity determinants are kernel-verifiable in the attached stock Lean source. The soft eigenvalue asymptotic, detector norm theorem and unbounded-chain propagation statements are analytic proofs. No whole build or discretization fit is used.
