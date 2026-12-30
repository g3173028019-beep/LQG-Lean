[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True unrestricted unitary: quantitative control by local high-spin probabilities of the UNMONITORED trajectory

The earlier fixed-Planck causal-transfer estimate used a local spin-cap compression of the actual HLL positive roots and a conditional coupling to higher spins along the artificially capped path. Here a sharper domain-safe comparison is available in terms of the actual unrestricted freely evolved trajectory's Born high-spin probabilities. This makes the sufficient localization condition physically interpretable, and supplies an explicit rate for positive-Hamiltonian compression on the true state without requiring a common product domain for unbounded local roots. It does not assume those probabilities small for arbitrary physical states or infer relativistic microcausality.

## Exact compression and finite local root on a spin cap

Use the original zero-Λ finite periodic cubic Gaussian or Brown HLL Hamiltonian, with actual microscopic ħ>0 and fixed β. Let h_v be the true localized positive fourth root and H its positive closed form sum. Use the genuine local spin polynomial bound established in canonical-dust-spin-causal-cost.md:

    ||h_v P_(v,J)|| ≤ C sqrt(ħ) (1+J)^5,

where P_(v,J) caps the spins of just the edge support S_v of the local root, and no constraint or volume root inside it is approximated. The bound remains valid on the whole Hilbert space tensored with all passive edges, and its constant is independent of graph size because the actual root support and word size are fixed. In particular h_v P_(v,J) is a bounded operator even if h_v is unbounded; its adjoint defines the bounded extension of P_(v,J) h_v. Let P_J cap ALL edge spins by J and Q_J=1−P_J. Factor P_J=P_(v,J) P_(out v,J); the outside projection commutes strongly with h_v because the root is truly supported on S_v. The exact bounded finite matrix H_J=P_J H P_J on P_J K consists of the compressed actual positive local roots, NOT roots of the squarely truncated signed constituents. Its unitary U_J is used only as a comparison. The actual free state throughout this theorem evolves by U=exp(−itH/ħ), not U_J or repeated measured projections.

For any η in the finite spin core, Hη=Σ_v h_v η as a genuine operator vector since each individual positive root acts there and the sum form is represented by that vector. For ψ∈Dom H, testing against P_Jη yields

    P_J H ψ = Σ_v (h_v P_J)^* ψ.

The right-hand side extends to a bounded map on all of K. This is the critical domain observation: it does not require ψ∈Dom h_v separately or an unbounded h_v h_w product. Now for any ψ, by the commuting support projections,

    ||(h_v P_J)^* Q_J ψ||
      = ||P_J h_v [P_(out v,J)(1−P_(v,J)) ψ]||
      ≤ C sqrt(ħ) (1+J)^5
                  ||P_(out v,J)(1−P_(v,J)) ψ||.              (1)

Here P_J h_v on the right is its bounded extension supplied by the adjoint. Terms with any high spin outside S_v are annihilated by its exact outside projection. The other factor is at most ε_v(ψ,J)=Pr_ψ{there is an edge in S_v with j>J}^(1/2), a TRUE spectral area-spin tail amplitude for the actual state. In fact the conditional outside-cap factor in (1) is often much smaller; the local bound is sufficient.

## Duhamel compared to the actual unrestricted trajectory

Let ψ(t)=U(t)ξ for any normalized initial state ξ. First suppose ξ∈Dom H, so ψ(t) is differentiable in norm. Since P_J ψ(t)∈D, its exact finite-dimensional inhomogeneous equation is

    iħ ∂_t P_J ψ(t) = H_J P_J ψ(t) + P_J H Q_J ψ(t).

The projected initial value is P_J ξ. Applying Duhamel on this finite-dimensional equation (the source is the bounded extension just proved) and then restoring the actual endpoint outside cap gives

    ||U(t)ξ−U_J(t)P_J ξ||
       ≤ ||Q_J ψ(t)||
          + C (1+J)^5 / sqrt(ħ)
               ∫_0^|t| Σ_v ε_v(ψ(sign(t)s),J) ds.             (2)

The first term is the square root of the total actual high-spin reading probability at the final time. The integral uses only local high-spin probabilities on the ACTUAL unmonitored trajectory, not a coupling evaluated on an auxiliary monitored evolution. This strongly distinguishes (2) from the earlier virtual generator-excursion criterion. It is possible for these sufficient bounds to be numerically poor: they make no cancellation assumptions between different site source couplings.

The argument extends to ALL normalized ξ, with no finite energy or area moment required for the inequality itself. Approximate ξ by exact total-energy spectral caps so the initial/result vectors are in Dom H. They converge in norm uniformly under U on compact times. Because P_J H extends boundedly and the true tail norms are continuous in the vector, the integral along this approximating sequence converges (fixed graph, cap and interval) to the same integral for the actual trajectory. The projected finite-dimensional equation then holds in its integral Duhamel form for the original ξ, and (2) follows. A passive reference or mixed input is included via purification. No statement that the local tail integral tends to zero for arbitrary actual states has been made.

This yields a practical explicit positive-root compression criterion in addition to the earlier ordered finite rectangular-root/Yosida convergence. For example if the actual unrestricted trajectory on [0,T] has uniformly summable local area/spin moments of order 2s with s>5, define J_v,max as maximum of spin labels on S_v. Markov gives

    ε_v(ψ(t),J) ≤ (1+J)^(-s) ||(1+J_v,max)^s ψ(t)||.

Thus the propagation error term is bounded by C T (1+J)^(5−s)/sqrt(ħ) times the corresponding integrated or uniform local moment-norm sum, plus the actual final cap leakage (itself bounded by the union of the local probabilities). On a fixed finite graph with this moment assumption the comparison converges quantitatively with J, while the true dynamics remains unrestricted. The cutoff generator has been neither substituted for H during the experiment nor assumed equal to a quarter-root of the truncated signed matrix.

## Order-one material-distance response requires actual high-spin-tail cost or a large cap

Use a unitary gauge invariant local preparation pulse V_X acting inside a patch X and preserving the cap (e.g. a real local Casimir/Gram phase), and a bounded norm-one local detector O_Y at material patch Y. Consider both true uncontrolled ξ and controlled V_Xξ, with arbitrary initial state ξ; their projected initial vectors satisfy P_J V_X ξ = V_X P_J ξ even when ξ itself is uncapped. The earlier compressed-root Lieb–Robinson finite-range bound is

    cap_response ≤ C |Y| exp(C' |t| (1+J)^5/sqrt(ħ)−d(X,Y)/R').

For the exact actual unrestricted expectation response S(t), compare both true trajectories to their capped finite-matrix counterparts by (2), denote the corresponding right sides of (2) by E_J(ξ,t), E_J(V_Xξ,t). A bounded detector expectation on possibly subnormalized vectors of norm at most one differs by at most twice their vector-norm separation. Therefore

    S(t) ≤ cap_response +2 E_J(ξ,t)+2 E_J(V_Xξ,t).             (3)

Here every additional term is explicitly expressed using ACTUAL unmonitored high-spin probabilities at the endpoint or integrated near original local root supports, not counterfactual high spins on a capped state. At fixed ħ and physical T, take J growing slowly enough compared with graph separation r=d(X,Y), for instance a fixed small multiple of (r sqrt(ħ)/T)^(1/5) so that the cap exponential is exp(−c r). A persistent order-one signal requires a nonvanishing contribution from the actual endpoint or local tail-amplitude integrals after the explicit factor (1+J)^5/sqrt(ħ). This does not imply a nonzero high-spin probability at a single time must be large: small probabilities amplified by the polynomial generator may suffice; (3) quantifies exactly which summed integral is relevant. Neither finite speed for every unrestricted state nor relativistic causal cones are concluded.

For an illustrative uniform sufficient unmonitored-tail condition on a sequence n³ boxes at fixed ħ and T, with separation r proportional to n, assume that both actual trajectories have uniform local moment norms ||(1+J_v,max)^s ψ(t)||≤K at every site and sampled t∈[0,T], s>20. Use a cap J proportional to a small c n^(1/5). The integral term in (2) is at most C n³ T J^(5−s)/sqrt(ħ)=O(n^(4−s/5)), tending to zero. The final endpoint tail under the union bound is O(n^(3/2) J^(-s)) and also vanishes. The compressed LR term tends exponentially to zero at fixed-size source/detector patches. Thus (3) proves a vanishing order-one transfer response under these strong but entirely true-trajectory measurable moment controls, with no intervening spin or geometry tests. The s>20 threshold is only a conservative sufficient requirement for this particular extensive sum of bounds; it is not a sharp physical exponent, and the assumption of such uniform tails is not automatically a consequence of bounded total positive dust energy (indeed degenerate-volume memory sectors illustrate why area tails can be independent). For expanding boxes, variable ħ or growing source/detector sizes the exact dependence in (2)–(3) must be kept.

**Proof scope:** stock Lean checks finite norm/union-bound arithmetic and an illustrative sufficient exponent budget. Full operator/domain extension, actual trajectory projection Duhamel and local support-dependent response estimate are analytic proofs from the previously established original root spin bound and finite interaction locality.
