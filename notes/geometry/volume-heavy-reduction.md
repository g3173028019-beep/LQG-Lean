[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Arbitrarily many half legs and general distinguished spins: eliminate the half subsystem in the RS spectrum

**Exact scope**: n spin-1/2 edges and m other spins a_h, arbitrary independent SU(2) irreps, on the finite kinematical Gauss node. This concerns the unsigned radicand R=Σ|q_abc| only. There is no tangent dependence. No corresponding elimination asserted for AL, Q, or Hamiltonian constraint. Not a claim of literature priority.

## The local simplification with only ONE half (not restricted to two)

For one microscopic half plus arbitrary independent A,B, let X=σ·J_A, Y=σ·J_B. The genuine Pauli algebra gives X²+X=C_A, Y²+Y=C_B, [X,Y]=4i q_{½AB}, and (X+Y+1)²=C_tot+1/4. Set U=X+1/2, V=Y+1/2, α=A+1/2, β=B+1/2: U²=α²I,V²=β²I. Their anticommutator Z=UV+VU commutes with both; (UV−VU)²=Z²−4α²β²I and (U+V)²=α²+β²+Z. Therefore on the entire tensor representation, before imposing Gauss,
  16 q_{½AB}²=[(A+B+1)²−(C_tot+1/4)] [(C_tot+1/4)−(A−B)²].
The same factorization follows independently by applying the four-spin measured magnetic Heron bond in the total-t sector with a spectator spin t. This means the local absolute |q| is a scalar h(t)=(1/4)√T_AB(t+1/2) on each total triple-spin t, including the endpoints (h=0 for a single allowed pair channel). T_AB(k)=[(A+B+1)²−k²][k²−(A−B)²]. Crucially this local absolute commutes with the AB pair spin although q need not.

## Exact two-distinguished-spin whole-node spectrum

Let m=2 with spins A,B, C_a=a(a+1). Allowed s ranges over half-subsystem total spins AND the usual A,B triangles, each sector repeated with multiplicity d_n(s)=binom(n,n/2−s)−binom(n,n/2−s−1), no other Gauss states. Set C=C_s, x_A=(C+C_A−C_B)/2, x_B=(C+C_B−C_A)/2. Then the complete physical unsigned spectrum, including shape dependence across s, is:
 R_s = (n−2)[n(n+2)−4C]/(16√3)
     + Σ_{t=A,B} [n(n C_t+2x_t)−4x_t²]/(8√C_t)
     + {s(n+2s+2)√T_AB(s)+(s+1)(n−2s)√T_AB(s+1)}/[4(2s+1)].
For a zero distinguished spin, omit its zero term rather than divide by zero. Equal values from different s carry summed multiplicities. V_RS(s)=√(κ³R_s/8). This does not say the two-heavy spectrum is a single scalar: one-heavy is exceptional.

Derivation: HHH pair-square proof now uses total half Casimir C_s. For HHA, D_i=J_i·J_A and Σ_i D_i=−x_A on a Gauss wave in this sector, while 4D_i²+2D_i=C_A. Thus the same noncommutative sum-of-differences identity as for m=1 proves its contribution as displayed, and similarly for B. For HAB local h(t), t is the sum of spin s of AB with spin 1/2 on that leg; exactly s−1/2 and s+1/2 are possible. The sum of all n upper-branch spectral projectors is [(s+1)(n−2s)/(2s+1)]I: each projector is the affine interpolant in C_{AB+i}, and Σ_i C_{AB+i}=n(C_s+3/4)−2C_s on Gauss. The lower projectors sum to s(n+2s+2)/(2s+1). No unmeasured mixture probabilities are assumed.

Concrete finite check: four halves plus A=B=1 has a complete six-dimensional singlet. R spectra by s: s=0 gives √3+6√2 (twice), s=1 gives 2/√3+(35/6)√2+(2/3)√5 (threefold), s=2 gives (5/2)√2+2√5 (once). Independently constructed the full magnetic weight-zero block and total raising kernel and summed the positive matrix absolute of all 20 three-leg grasps: eigenvalues 10.21733218×2, 10.89499164×3, 8.00766986×1 (maximum numerical discrepancy 5.4·10⁻¹⁵). Only one small diagnostic; numerical check is not substituted for the analytic derivation.

## General m, exact reduction to distinguished-spin matrices

Write H for the total distinguished flux, C_H=H². For leg A or pair L=AB let C_L=J_L², X_L=H·J_L=(C_H+C_L−C_{H\L})/2. These are genuine heavy-only invariant operators. C_L and X_L commute; X_L's for unrelated choices need not. On the full Gauss subspace put the sum of half fluxes equal to −H as above. Then R is the restriction of the following single explicit heavy-only operator (tensored with the half identity):
  (a) (n−2)[n(n+2)−4C_H]/(16√3);
  (b) for EACH distinguished leg A, add [n(n C_A+2X_A)−4X_A²]/(8√C_A);
  (c) for EACH distinguished pair AB, work in its spectral block J_AB²=k(k+1), and set
      W⁺=[n(k+1)−2X_AB]/(2k+1),   W⁻=[nk+2X_AB]/(2k+1).
      Add [W⁻√T_AB(k)+W⁺√T_AB(k+1)]/4 on this block;
  (d) for EACH triple of distinguished legs add the original |q_ABC|, without truncation.
Why (c): sum the true upper/lower projectors of C_{AB+i} inside each k block; Σ_i C_{AB+i}=n(C_AB+3/4)−2X_AB on Gauss, and its two possible roots are C_{k±1/2}. Formula (b) uses Σ_iD_i=−X_A on all Gauss states. When squaring this relation X_A preserves Gauss, so there is no illicit commutation with a particular D_i. Different operators from (a)–(d) must be added in the same physical basis before diagonalizing, not treated as commuting numbers.

This reduces the entire arbitrary-unequal RS problem to matrices on the distinguished-spin multiplicity spaces at each H-total s. Each eigenvalue there occurs d_n(s) times before accidental coincidences. At fixed distinguished spins/m, matrix sizes are independent of n, however many identical half legs the node contains. For m≥3 genuine noncommuting shape matrices can remain; the reduction does not remove them. This is much stronger than counting the 4:0 and 3:1 angular sign circuits for the AL trace: it is a different regularization and an exact *all-state* spectrum construction.

## A measurable scaling consequence, not just a smaller numerical routine

Keep the finite collection of distinguished spins fixed, let n→∞ along its admissible parity (eventually all heavy s are present). On the entire finite-dimensional heavy space the previous exact matrix is the cubic polynomial
 R_n= [n³/(16√3)+n²Σ_A√C_A/8] I + n B_H + D_H.
Here on each k block of a heavy pair write t_−=√T_AB(k), t_+=√T_AB(k+1); then the two n-independent physical heavy operators are
 B_H=−(1+C_H)/(4√3)+Σ_A X_A/(4√C_A)+Σ_{AB}[k t_−+(k+1)t_+]/[4(2k+1)],
 D_H=C_H/(2√3)−Σ_A X_A²/(2√C_A)+Σ_{AB}2X_AB(t_−−t_+)/[4(2k+1)]+Σ_{ABC}|q_ABC|.
Therefore the full all-state R width is O(n) on top of an O(n³) common value. The absolute width of V_RS itself is O(κ^(3/2)n^(−1/2)), not merely its relative width; relative spread is O(n^(−2)). Large numbers of half legs with fixed high-spin impurities wash out even operator-norm shape resolution at the raw RS volume scale. This does not say shape is absent: (R_n−scalar)/n→B_H in operator norm on the fixed heavy space; for two spin-1 impurities it indeed distinguishes total s. No such width bound is asserted when the impurity spins also scale with n.

Multiplicity readout: for fixed s along compatible parity, d_n(s) is asymptotically proportional to 2s+1 with the same proportionality across the finite heavy s labels. This follows directly by ratios of the binomial/factorial formulas, no uniform-in-s asymptotic needed. Consequently the normalized physical Gauss spectral law of the centered/divided observable above tends to the normalized trace law of B_H on the *unprojected* heavy tensor space: each heavy multiplicity eigenvector appears weighted by its magnetic dimension 2s+1. The extensive half-spin degeneracy is not counted as a new heavy degree of freedom.

Live Lean status of the general local result: CliffordGraspPolynomial.factored verifies the noncommuting operator factorization without assuming U,V commute; OneHalfHeronReadout.actual_link (d64ee541) checks the true *independent measured magnetic hopping* for arbitrary doubled spins A,B together with a half and resulting t, with both all one-channel degeneracies covered. OneHalfMeasuredVolume.squared (59be5f3e) checks the complete squared matrix on every component of every such physical cut. Thus the local area-triangle positive spectral function is not an ansatz imported from a numerical 6j table. Conditional projector aggregations and the global multi-heavy spectral decomposition above are analytical unless a later register explicitly closes them.
