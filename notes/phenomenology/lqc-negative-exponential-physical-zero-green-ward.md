[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A physical-zero Ward identity for the same compact-scalar-slab preparations

**Source and model.** Use the original positive-orientation flat densitized LQC operator for canonical scalar matter in [Ashtekar–Singh (2011), (2.45) and (4.22)](https://arxiv.org/pdf/1108.0893), with the unbounded negative exponential of [Cailleteau et al. (2008), (3)](https://arxiv.org/pdf/0808.0190). All geometric volume links are retained. This argument addresses the spectral parameter **zero**, unlike comparing the domains by a resolvent at i.

Let S be the minimal closed constraint, with conjugate-linear first argument, and write R_A(z)=(A−z)^−1 and P_A=1_{0}(A) for a self-adjoint realization. The preceding [full-coupling endpoint scattering proof](lqc-full-exponential-right-endpoint-scattering.md) supplies real adjoint test vectors f_n,g_n, all n≥1, from the exact coupled zero solutions with cosine and sine asymptotics in a normalized volume basis. They are cut off only at a common finite scalar slab. The *same* actual functions h_n=S* f_n, k_n=S* g_n are sources in that slab, rapidly volume decaying, not asserted to have finite volume support. Pick the two real self-adjoint realizations A_c containing every f_n, and A_s containing every g_n, as proved there. In particular A_c f_n=h_n and A_s g_n=k_n. At the right endpoint the conserved Wronskian, with d=√q/a, gives the sign-fixed identity

    B(f_n,g_m)=〈h_n,g_m〉−〈f_n,k_m〉=a d n δ_nm.           (1)

Indeed scalar integration by parts for C=−∂φ²−Θ−Q exp(2aφ) gives [〈f,g'〉−〈f',g〉] at the right endpoint, and W(cos ωτ,sin ωτ)=+ω. The geometric part is symmetric; regularity and the weighted energy bounds permit summation. The two source profiles on the two sides of a comparison below are not changed when the self-adjoint domain is changed.

## 1. Both mixed Green limits exist without any limiting absorption assumption

For ε>0 compare the two matrix elements with precisely those preparations:

    G_s,nm(ε) = 〈h_n,R_{A_s}(iε) k_m〉,
    G_c,nm(ε) = 〈h_n,R_{A_c}(iε) k_m〉
              = 〈R_{A_c}(−iε)h_n,k_m〉.

By the spectral theorem the multipliers E/(E−iε) and E/(E+iε) have absolute value ≤1 and converge to 1_{E≠0}. Thus R_{A_s}(iε) k_m→(1−P_s)g_m and R_{A_c}(−iε)h_n→(1−P_c)f_n in Hilbert norm. Neither a spectral gap nor an a.c. spectrum at zero is required. Each displayed scalar Green limit is finite even if the other operator has point spectrum at zero. Since data and operators are real, both limits are real. Write L_nm=lim_{ε↓0}(G_s,nm(ε)−G_c,nm(ε)). Exact subtraction gives

    L_nm + 〈h_n,P_s g_m〉−〈P_c f_n,k_m〉=a d n δ_nm.       (2)

These cross-projection terms are **not** the pole residues of G_s or G_c: those residues already vanish because one of their two preparations lies in the range. In particular when P_s=P_c (including the case both are zero) orthogonality h_n⊥ran P_c and k_m⊥ran P_s kills both corrections. The same bounded-scalar-slab measurements then have a countably infinite diagonal difference of *actual zero-energy* mixed Green limits. No adjustment to the sources at each ε is made.

## 2. Sharp finite-channel rank alternative even when the zero eigenspaces differ

For any N≥1 restrict the indices to any N distinct nonzero volumes. Let r=rank(P_s−P_c). If r is finite,

    rank [L_nm]_{N×N} ≥ N−r.                                  (3)

The often immediate estimate N−2r loses the complementary initial spaces of the projectors. Here is the sharper proof. Put D=P_s−P_c. Its square commutes with P_c (expand the idempotents, without commuting P_s and P_c). Since D is self-adjoint finite-rank, ran D=ran D² and is P_c-invariant, hence

    rank[(1−P_c)D]+rank[P_c D]=r.

In the first correction of (2) replace P_s by (1−P_c)P_s=(1−P_c)D using h_n⊥ran P_c. In the second write 〈P_c f_n,k_m〉=〈f_n,P_c(1−P_s) k_m〉 using k_m⊥ran P_s, with P_c(1−P_s)=−P_cD. In the finite compression the first correction therefore factors through (1−P_c)ran D and the second through P_c ran D; their ranks add to at most r. The diagonal contacts (1) have rank N. Equation (3) follows by subadditivity of matrix rank, without assuming linear independence of any unknown physical eigenvectors. Consequently the difference of true zero eigenprojectors has infinite rank **or** the mixed physical-value Green responses have unbounded matrix rank (possibly both). A point-projection contrast if present is detectable on a dense compact-scalar finite-volume test core by boundedness; do not replace the actual compact-scalar sources in the Green limits by arbitrary truncations before sending ε to zero.

## 3. Relation to positive rigging; what this does not show

For the own-domain source h=A f the Poisson/Abel approximate delta satisfies exactly

    0 ≤ 〈h,(ε/π)(A²+ε²)^−1 h〉
      = (ε/π) ∫ E²/(E²+ε²) dμ_f(E)
      ≤ (ε/π)||f||².

This applies to all h_n for the cosine extension and all k_n for the sine extension. Their own zero response in this *positive* rigging vanishes. The nonzero real Green contact in (2) is not the imaginary spectral density and does not assert inequivalence of the a.c. zero riggings: that remains open on generic localized finite-volume preparations. What (2) rules out is simultaneous equivalence of the actual zero projector and the zero Green propagation on the explicit scalar-slab preparations. It concerns the stated minisuperspace Hamiltonian and its real self-adjoint realizations, not a no-go for complete LQG, nor a selection of the correct extension.

Finite Lean: `LQG.Phenomenology.LQCExponentialPhysicalZeroGreenWard` certifies the range-resolvent and Abel numerators, Ward subtraction, square-of-projection-difference commutation and complementary rank factors (without commuting projections), and injectivity of the combined finite-channel readouts. Construction of the genuine source solutions, spectral limits and dimension/rank argument are analytic.
