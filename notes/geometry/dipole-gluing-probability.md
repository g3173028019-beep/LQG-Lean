[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# An unconditional finite-J law for the face-shape mismatch under the actual two-tetrahedron Hamiltonian

No postselection or large-spin fit is needed. Start in the normalized exactly matching color vector F of dipole-exact-metric-swap.md, FOUR faces, integer total spin J per node. Compare both nodes' true pair coupling k=spin(J_1+J_2), equivalently compare the Gauss-invariant pair area or the dihedral grasp after also reading the common faces' colors. Under the unmodified e term,
   Pr[k_left != k_right at time t] = sin^2(2t) P_J,
   P_J = 28(J-1)(J^3+11J^2+36J+38) /
         [9(J+2)(J+4)(5J^2+20J+3)],       J>=1.
At J=1 both intertwiner spaces for all colors have dimension one and P_1=0; P_2=1/3. As J grows, the maximal unconditional discrepancy tends to 28/45 = 62.22...%. Every discrepancy is one unit of coupling spin, not a finite fractional jump in a generic macroscopic metric. The fraction is a probability of detecting a mismatch with a well-resolved quantum area measurement, not a claimed classical mismatch size. The wave function continues to satisfy all link-matching and Gauss constraints exactly.

## Derivation from the actual magnetic couplings

F is entirely diagonal in both complete left-right coloring AND coupled-spin indices, and e carries it to K at the quarter period. Hence the sought probability is sin^2(2t) times the squared Hilbert–Schmidt norm of the off-diagonal part of K divided by ||F||_HS^2; unitarity gives ||F||=||K||. Write S=j_1+j_2, T=j_3+j_4=J-S, d_1=j_1-j_2, d_2=j_3-j_4. At each fixed coloring the unique magnetic recoupling basis is max(|d_1|,|d_2|)<=k<=min(S,T) at unit spacing. F=4 d_1 d_2. Up to diagonal pieces K is 8G_13, since both J_1+J_2 and its dot product with J_3 reduce to the pair Casimir on singlets. The usual exact tetrahedral 3-grasp tridiagonal formula (also in the project's unequal-spin magnetic recurrence; q_{k,k-1} is k times the off-diagonal pair grasp) gives
 |K_{k,k-1}|^2 =
  4[((S+1)^2-k^2)(k^2-d_1^2)((T+1)^2-k^2)(k^2-d_2^2)]
   / [k^2(4k^2-1)].
Use only when k->k-1 is allowed; no divisions at k=0 or 1/2. This formula also follows from the reduced matrix element for the rank-one pair flux with the two coupling triangles. It gives zero outside the unit off-diagonals. At fixed S,T,k, summing d in {-k,-k+1,...,k} is legal even for the off-diagonal term because its endpoint factors k^2-d^2 vanish. The exact sums are sum d^2=(2k+1)k(k+1)/3 and sum(k^2-d^2)=(2k+1)k(2k-1)/3.

Introduce m=2k, x=S-k, z=T-k: these are nonnegative INTEGERS with x+z+m=J. The two possible k parities are thereby counted correctly with no parity average. Up to the common factor 1/9, the numerator N_J after both off-diagonal directions and denominator D_J are
  N_J=8 sum_(m>=2, x+z+m=J) (m^2-1)(x+1)(x+m+1)(z+1)(z+m+1),
  D_J=sum_(m=1..J) (J-m+1)m^2(m+1)^2(m+2)^2 .
For the first sum use sum_x (x+1)(x+m+1)t^x=[(m+1)-(m-1)t]/(1-t)^3; for the second the x,z convolution adds (1-t)^(-2). The elementary geometric-series derivatives in m now give
  sum_J N_J t^J = 8t^2(t+1)(27+2t-t^2)/(1-t)^9,
  sum_J D_J t^J = 36t(t+1)(t^2+8t+1)/(1-t)^9 .
Their ninth-order pole yields the stated limit; individual coefficient extraction gives the exact rational expression above. DipoleGluingProbability contains the finite extraction and normalization identities. The physical initial state is not the completely U(N)-invariant sector (where e is scalar); its four distinguished faces carry a finite anisotropic color quadrupole. Neither an artificial choice of a different Hamiltonian for different J nor conditioning on rare exactly equal colors is involved. The unit of time used here is coefficient one multiplying the published e; divide by any external coupling in other units.
