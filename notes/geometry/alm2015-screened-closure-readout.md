[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A precise large-spin obstruction to identifying a common physical screened star with a closed coarse tetrahedron

This test uses scalar **physical input states**, unaltered ordinary face fluxes and their actual SU(2) singlet projection; no Hamiltonian pulse is required. At the same four nonzero old areas, normalizable noncoplanar on-shell states of all three original ALM scalar prescriptions have fine AL volume exactly zero. The chance that their four ordinary external faces actually close is exactly (2k+1)^(-3), and even a relative closure defect o(k) occurs with vanishing probability. Upon conditioning on the rare exact closure, the coarse four-face tetrahedron instead has a typical reconstructed volume of order k^(3/2). We calculate its exact finite fourth volume moment. This distinguishes a missing **physical refinement map** from failure of the SU(2) kinematics: the exterior closure and volume tests themselves are calculable, but these fine states are not a metric-faithful realization of an already closed coarse star.

## 1. The normalized four-face closure law on exact physical states

Use `alm2015-common-screened-vacua.md`: on the given fixed noncoplanar ordinary graph each ray has a single true old spin k>0 and fundamental based-loop partners, the four total-ray groups are separately singlets, and C, C†, S and V all annihilate the constructed states exactly. This is the connected, positive source Hilbert prescription of [ALM 2015, IV.6–IV.24](https://arxiv.org/html/1506.00299v1). Tracing only the loop indices leaves the maximally mixed density I/d^4 on the four ordinary faces, d=2k+1. Independent ray-rotation invariance gives this for every normalized state in the designated code, including genuine coherent graph/intertwiner superpositions. The enclosing cut has actual area 4a sqrt(k(k+1)) and ends on those four old links.

Set N=2k (so d=N+1). Couple old face 1 to 2, and 3 to 4; each pair has integer spin u or v in 0,...,N with multiplicity 1. For their total ordinary spin J=s count pairs satisfying |u−v|≤s≤u+v. For 0≤s≤N there are d(2s+1)−s(s+1) pairs satisfying the first condition, and s(s+1)/2 satisfy u+v<s (all automatically meet the first condition). For N≤s≤2N the first condition is automatic and the second leaves a corner triangle. Hence multiplicities and actual probability are
    m_s = d(2s+1) − 3s(s+1)/2,                0≤s≤N;
    m_s = (2N−s+1)(2N−s+2)/2,                 N≤s≤2N;
    P(J=s)=(2s+1)m_s/d^4 .
For s=0 specifically P0=d^(-3), not one. The full Gauss constraint still holds: it contains the screened loop endpoints as well as the old edges. We are testing the meaningful *four transported ordinary cut faces alone* as a candidate coarse cell.

For 0≤M≤N the exact cumulative probability, multiplied by 12d^4, is
    4d(M+1)(2M+1)(2M+3)−9M(M+1)^2(M+2).
For N≤M≤2N the complementary probability times 12d^4 is
    r(r+1)(r+2)(8N+5−3r),     r=2N−M.
The two formulas agree at M=N. Thus for any M=o(k), including fixed M, P(J≤M) tends to zero. If M→infinity as well, its leading value is (4/3)(M/d)^3. The full limiting ordinary closure-defect distribution for x=s/N is continuous:
    G(x)= (4/3)x³−(3/4)x⁴                         0≤x≤1,
    G(x)= 1−(2/3)(2−x)³+(1/4)(2−x)⁴              1≤x≤2.
For example P(J≤2k)→7/12. Consequently a coarse state that closes sharply, or with relative defect tending to zero on the natural face scale k, cannot have its ordinary flux distribution reproduced in this entire screened fine sector: the single compatible spectral projector already distinguishes the states with probability difference tending to one. At finite k the exact-closure discrepancy is 1−d^(−3). An unconstrained matching of the four area magnitudes alone would miss this.

## 2. The rare closed reading: genuine, normalized exterior volume

Condition on the ordinary gauge-invariant projector J=0. The normalized ordinary density is the identity on the d-dimensional true intertwiner space divided by d, since it was I/d^4 before projection. On that space take the actual tetrahedral coarse signed cubic Q_ext=4 J_1·(J_2×J_3), in the same tetrahedral orientation and AL volume normalization as for the original four-ray node: V_ext=nu sqrt(|Q_ext|). This is an operator built from the ordinary exterior fluxes, not the interior V_fine on the loop-decorated star.

The adjacent bonds of Q_ext in pair-spin h=0,...,N have squared moduli
      b_h² = h^4(d²−h²)² /(4h²−1),     1≤h<d.
This is the equal-pair specialization of the actual four-spin recoupling in `generic-four-spin-volume.md`, with the factor 4 for the signed AL combination retained (the single triple in the paper/baseline uses Q_ext/4). The diagonal vanishes. Define w=s(s+1), and
      P_d(s)=w[35d⁴(w+1)−14d²(3w²+w+1)+15w³−6w²+3w+3].
The finite primitive F_d(s)=P_d(s)/[210(2s+1)] satisfies F_d(0)=0 and F_d(s)−F_d(s−1)=b_s²; these are polynomial identities upon multiplication by 210(4s²−1). At the upper endpoint,
      F_d(d−1)=d(d²−1)(4d²−1)(d²+3)/210.
Hence the exact fourth moment of the actual exterior AL volume in this conditionally closed state is
      E[V_ext⁴ | J=0]/nu⁴ = Tr(Q_ext²)/d
         = (d²−1)(4d²−1)(d²+3)/105 .
It gives 3 at k=1/2 and 32 at k=1. In particular its ratio to k^6 tends to 256/105. The polynomial primitive provides a finite exact source check; a large expected moment alone would not establish a typical geometrical scale.

In fact the full conditional scaled spectral law has a simple limit. The normalized bonds b_h/k³ tend, with t=h/d in compact subsets of (0,1), to 4t(1−t²), and are uniformly bounded on all h/k by the explicit formula. In a normalized trace the endpoints occupy a vanishing fraction. For each fixed n, Tr[(Q_ext/k³)^n]/d is a sum over closed nearest-neighbor walks in this Jacobi matrix. Odd moments vanish; away from endpoints each fixed even walk of length 2r has product [4t(1−t²)]^(2r)+o(1), and there are C(2r,r) such walks. A Riemann sum gives the moments of the real random variable
      Y = 8T(1−T²) cos(Phi),
      T uniform [0,1], Phi independent uniform [0,pi].
The uniform norm bound permits polynomial approximation of continuous tests and proves the full weak convergence. This reuses the CP13 signed Jacobi global law (`four-spin-small-volume-spectrum.md`), now with the exact normalization forced by the physical conditional readout, not an arbitrary volume ensemble. It has no atom at zero. Thus V_ext/(nu k^(3/2)) conditioned on closure tends in law to sqrt(|Y|), nonzero almost surely and of order one. Directly E[Y²]=256/105, independently checking the large-k coefficient of the finite trace.

## 3. What can actually be concluded

Initially V_fine=0 sharply. It is legitimate to read that first (the corresponding projection does not disturb these particular on-shell states), then test the four old faces for closure and, only in the rare successful branch, read the closed V_ext. These last two commute because V_ext is an old SU(2) scalar. Do not assume an arbitrary intervening exterior projection preserves the kernel of C, C† or S, or that the fine volume will still be zero if measured again afterwards. The conditional tetrahedral readout is a face reconstruction, not a postselected positive-volume symmetric vacuum.

The result shows why increasing true individual old spins does not by itself make this large common physical sector match a coarse closed metric cell. The active loop degrees of freedom screen large exterior angular momenta; even approximate closure generally fails. When an old-face closure postselection does succeed, its ordinary quantum tetrahedron is not itself trivial, and typically has a macroscopic exterior volume; this does not rescue the vanishing unperturbed fine volume. No claims about every ALM physical sector, area-law thermodynamics or all continuum states follow.

`LQG/Geometry/ALM2015ScreenedClosureReadout.lean` checks both arbitrary-integer discrete mass recurrences, their normalization at the joining point, the signed-bond telescoping primitive and endpoint, and the exact finite and large-k moment arithmetic. The Haar/representation projection and spectral convergence are analytical. Checked using pinned Lean 4.37.1 on the single target.
