[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Near-stretched volume spectra with the actual temporary open spinor factors of ordinary QSD

The exact closed four-ray near-stretched spectral law alone does not suffice for the original Euclidean or Lorentzian word, because its temporary fundamental insertions put the source into small open total-spin representations. Here extend the low-volume spectral control to those genuine open magnetic sectors. The true signed four-ray cubic decomposes EXACTLY into four times the first-three scalar triple plus the actual total-open-spin generator contracted with a cross-product vector. On near-stretched first-three representations the latter is parametrically smaller than the j² signed volume spacing, provided the true open spin is bounded and the saturation deficit is sublinear. This gives a real finite auxiliary magnetic carrier reduction and spectral bridge for the full temporary factors, not an assumption that the inserted endpoints leave a closed Gauss state. It is directly relevant to actual ordinary E and nested Lorentzian T volume insertions; their amplitude combinations are still separate.

## Retain the true temporary representation and bound its actual total open spin

In an ordinary original full local E/T word the finite number of temporary fundamental holonomy spinors are real representation factors. Group them along their actual source tangent rays as prescribed by the genuine word. On each intermediate irreducible current-total-ray magnetic block let k0,k1,k2,k3 be the resulting four SU2 spins, and let G=sum_i J_i be the actual open total source momentum. Starting from the old Gauss singlet, a fixed finite number B of auxiliary fundamental indices implies that the total open spin satisfies G_total<=B/2. We do not set it equal to zero. Absorbing the same fixed fundamental factors into the actual ray spin labels changes the old/current saturation deficit by at most a fixed number.

Set K=k0+k1+k2 and D0=K−k3. If the total representation G_total is g, the first-three total L ranges over the actual coupling interval |k3−g|<=L<=k3+g intersected with the first-three spectrum. In the high-spin near-stretched regime k3 large and g bounded, the nonnegative allowed defects D_L=K−L satisfy

    D0−g <= D_L <= D0+g,

and are integral with the actual coupling parity. Thus on each allowed L with D_L=o(j) its highest-weight multiplicity is exactly D_L+1, as previously proved (individual spin upper cutoffs inactive). The total magnetic multiplicity at fixed g is the sum of these over the at most 2g+1 allowed L values, since coupling L and k3 to g has multiplicity one. The actual temporary carrier at the fixed current spin labels therefore has dimension O((g+1)^2 (D0+g+1)) including its bounded 2g+1 magnetic factor. This is a real representation reduction independent of the large j itself for fixed defect. It does not discard any angular/historical multiplicity which supplies these spin blocks, and it is not a constant-four-mode approximation of the full actual primitive word.

## Exact signed cubic including the total-open-spin correction

With the same true surrounding orientation convention define

    q012=J0·(J1×J2),
    Q=q012−J0·(J1×J3)+J0·(J2×J3)−J1·(J2×J3).

Write J3=G−J0−J1−J2. The actual noncommutative expansion gives

    Q = 4 q012 + T·G,
    T=−J0×J1 + J0×J2 −J1×J2.

Here G stands on the RIGHT in the displayed dot products, obtained directly from the ordered substitution; it is not replaced by a classical value. The repeated-ray terms cancel exactly: in each J_i·(J_l×J_i)+J_i·(J_l×J_l), the first is −i J_i·J_l and the second +i J_i·J_l by the true SU2 commutation relations. Distinct ray cross products commute between their factors as required. In particular only when G kills the input (exact Gauss singlet) does the known closed reduction Q=4q012 hold without correction. This identity is valid for the actual temporary combined momenta and is independent of the number of already existing angular/radial history labels.

Both q012 and the scalar T·G preserve the total g representation. The first also preserves the first-three total L, while the rank-one vector T can couple neighboring first-three spin representations in its correction.

## Uniform actual norm bound for the open correction near saturation

For any one of the permitted first-three L=D_L defect blocks, use its genuine highest magnetic M=L representation. Occupation lowering numbers n_i sum to D_L. A true transverse spin component norm on vectors in this sector is bounded by C sqrt(j(D_L+1)), allowing one extra fixed occupation in intermediate steps; a true longitudinal spin component has norm O(j). In each actual cross vector J_i×J_l the horizontal components are products of one longitudinal and one transverse generator, and the remaining component is a product of two transverse generators. Consequently on this highest magnetic sector

    sum_(a=1,2,3) ||T_a ψ||²
       <= C [j³ (D_L+2) + j² (D_L+2)²] ||ψ||²
       <= C j³(D_L+2)||ψ||²

for D_L=o(j). More than a preferred magnetic direction is controlled: sum_a T_a^* T_a is a rotation-invariant scalar on the first-three carrier, so its multiplicity operator at fixed L is independent of the magnetic index. The highest-weight bound therefore bounds its exact whole L representation, including all magnetic values involved when coupled to the fourth large spin. On the direct sum of the finitely many L allowed by bounded g, use the same uniform bound (the scalar commutes total first-three rotations and hence L). The T vector acting on these input states has exactly this controlled stacked norm, including possible outputs in neighboring L values.

Since each G_a has norm at most g on its own actual total-open-spin g sector and preserves the first-three L labels, this proves

    ||Q−4q012||_(g sector)
       = ||sum_a T_a G_a|| <= C_g j^(3/2) sqrt(D0+g+2).

Relative to the genuine natural signed low-volume frequency j² this is

    O_g(sqrt((D0+g+2)/j)) ->0      for D0=o(j).

The improvement comes from actual near-stretched magnetic occupations, not from a generic full-carrier q O(j³) bound or an assumed regular inverse volume. It covers the true temporary open spinor sectors even when their signed Q is zero on some vectors.

## Actual temporary signed spectrum as a union of near-stretched ladders with a small open correction

On the fixed total g sector, 4q012 is the direct sum over its allowed L of the preceding genuine closed-like first-three highest-spin scalar multiplicity matrices. The coupling of L and k3 to g is multiplicity one, so no untracked extra matrix occurs; there is just its common magnetic (2g+1) copy. For each such block the exact Heron formula has the appropriate fourth label L for the first-three scalar q, and its near-stretched oscillator spacing uses the same

    ω=sqrt(k0 k1 k2 K)

independent of L. The signed levels are 4ω(2p−D_L) with the previously proved multiplicative exp(O((D_L+1)/j)) control, and the exact zero parity for that individual closed-like block. This does not say the actual open Q has the same exact zero multiplicities: T·G can mix the neighboring defect blocks and split coincident/zero levels.

Apply the ordinary Hermitian sorted-eigenvalue perturbation estimate to the actual finite multiplicity matrix Q and the direct sum of these true q blocks. The additional ABSOLUTE signed eigenvalue error is at most C_g j^(3/2) sqrt(D0+g+2). Thus for every bounded open-spin intermediate, all genuine low signed spectrum clusters (indices 2p−D_L bounded) are within o(j²) of the integer oscillator ladders, even throughout the full sublinear current-defect regime D0=o(j). The actual temporary signed zero clusters may have splitting smaller than j²; their exact structure is a separate question. For far levels the closed-block relative approximation and the extra small j^(3/2) sqrt(D) error both tend to zero after scaling by j²(D0+1). This gives the actual open-sector low-volume spectral organization without treating the temporary volume as the original closed intertwiner's volume.

The whole temporary signed cubic norm is bounded by C_g j²(D0+g+2), so its actual AL volume norm is at most

    C_g eta^(3/2) j sqrt(D0+g+2).

For fixed defect this is precisely the eta^(3/2) j low-volume scale seen in the earlier exact one-arc zero-volume transition. Even at growing sublinear defect it remains small relative to the ordinary regular eta^(3/2) j^(3/2) volume scale. Hölder functional calculus can compare the two fractional volume functions in this regime, but to derive the actual original commutator matrix elements at their leading nonzero order one must control the relative coupling maps and cancellation of these near-equal temporary values. The present spectrum bound alone does NOT establish the desired original E/T transition amplitudes through all these sectors. In particular the small exact zero clusters need their own analysis when a nested Lorentzian commutator is sensitive to them.

This supplies the actual magnetic spectral input for a near-saturated original ordinary E/T amplitude calculation with bounded numbers of auxiliary spinors. It explicitly retains the open total spin omitted by a naive closed-Gauss substitution, gives a dimensional reduction independent of old j at fixed defect, and shows why its contribution is subleading in signed cubic spectral units without claiming it vanishes. Lean checks the exact signed algebra, allowed defect interval, multiplicity arithmetic and physical scaling; the actual SU2 invariant scalar norm, spectral perturbation and temporary-volume interpretation are analytical.

