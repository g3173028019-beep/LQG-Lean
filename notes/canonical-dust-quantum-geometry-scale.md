[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Necessary Planck-area hierarchy for convergence of complete original quantum geometry, including collective probes at fixed physical scale

The controlled original Gaussian graph comparisons previously gave diagonal small-ħ quantum-to-GR convergence. Here is an intrinsic REQUIREMENT on that scale, independent of graph Hamiltonian propagation estimates and considerably stronger than just observing the discrete area spectrum. Using the actual Gauss-invariant noncommuting Gram and absolute oriented triple, exact deterministic nondegenerate local geometry cannot emerge by mesh refinement at fixed Planck area. The argument also applies to a single genuine transported collective flux geometry meter on a finite physical block, even if arbitrarily many independent microscopic links underlie it. It does not forbid weak averaged classical states, finite quantum errors on macroscopic fixed regions, or a different quantum continuum limit.

## True physical gauge-invariant Gram algebra and state bounds

At a regular original cubic vertex choose three independent oriented source legs with physical fluxes p_1,p_2,p_3. Use units with the fixed physical area coefficient λ>0 (proportional to κβħ with the convention-dependent fixed factor). The actual generators in the SU(2)^E holonomy Hilbert space satisfy

    [p_a^i,p_a^j]=i λ ε^{ijk}p_a^k,      [p_a^i,p_b^j]=0 for a≠b.

Using the same outward orientation can change common signs, which does not affect the absolute obstruction below. Each edge area A_a=(p_a^i p_a^i)^(1/2) has the usual λ sqrt(j_a(j_a+1)) spectrum. Let s>0 be the classical physical face area scale to be resolved. Define X_a=p_a/s and the true local Gauss-invariant operators

    G_ab=Σ_i X_a^i X_b^i (a≠b),
    T=Σ_ijk ε_ijk X_1^i X_2^j X_3^k.

They are the normalized physical Gram cross entries and oriented triple. All factors from distinct legs commute. On each fixed spin block they are finite self-adjoint matrices; their direct sums define self-adjoint observables with standard spectral domains. They commute with the three edge Casimirs, the Gauss rotations of the common frame, and thus their spectral projections preserve the true gauge invariant subspace. In particular the exact common algebra is not obtained by imposing commuting classical fluxes, reducing to a scalar volume or choosing an external internal axis. On the common finite-spin core the exact relation is

    [G_12,G_23] = −i (λ/s) T.                                    (1)

(The sign follows from ε^{ijk} X_1^i X_2^k X_3^j; reversing orientation simply reverses sign.) This identity survives the exact restriction to any finite simultaneous area window and the physical Gauss subspace; no large-spin expansion of the commutator is made.

Assume a sequence of actual finite-graph normal states ρ_n, at arbitrary physical times after original HLL unitary evolution or other allowed preparations, is proposed to reproduce complete nondegenerate local classical geometry at physical scales s_n. This minimally requires:
* A_a/s_n bounded in probability, and for ordinary local deterministic metric convergence typically concentrating on the finite nonzero corresponding classical area values.
* The two cross-Gram entries G_12,G_23 concentrate on bounded real target numbers g_12,n,g_23,n with vanishing width and bad probability in their individual Born distributions.
* The absolute triple |T| remains bounded below by δ>0 in probability tending to one, as required of the actual physical nondegenerate triad frame. Its orientation may fluctuate, and we need not require the signed expectation to be positive. These are independent repeated measurements on the same normal state, not a hypothesis that noncommuting quantities admit a joint spectral measure.

Here bounded area in probability can mean tightness rather than convergence of moments. Choose a common area bound C so that the exact joint projection Q onto A_a/s_n≤C has success probability uniformly bounded below (indeed as close to one as desired, by tightness and the union bound). These spectral projections commute, and commute with G_12,G_23 and T. Condition onto Q by replacing ρ by QρQ/tr(Qρ). For any of the indicated Gram/triple good-events the probability of failure after conditioning is at most the original failure probability divided by tr(Qρ); it still vanishes. We are not conditioning onto a Gram eigenvalue or claiming physical postselection as part of free evolution; this is only a rigorous norm reduction for testing the necessary conditions. On this sector each X_a^i has norm ≤C (by its Casimir sum of squares), hence ||G_ab||≤3C², ||T||≤6C³ uniformly, regardless of λ/s or spectator spins. The bounded compressed operators still obey (1) exactly, since the projection commutes with them. Nondegenerate finite group orbits, Gauss projection and all passive spectator sectors cause no extra domain issue.

Use Hilbert-Schmidt norms ||D ρ^(1/2)||_HS to write the vector estimates for any mixed state (equivalently purify it). Convergence in probability of the two centered bounded Gram observables implies

    e_1=||(G_12−g_12) ρ^(1/2)||_HS→0,
    e_2=||(G_23−g_23) ρ^(1/2)||_HS→0.

For example, if a detector's tolerance is η and failure probability ε, its squared error is at most η²+(3C²+|g|)² ε. In contrast ||T ρ^(1/2)||_HS≥δ sqrt(prob{|T|≥δ}), bounded positively away from zero even for a superposition of opposite orientations. Taking norms of the exact commutator, using [G_12−g_12,G_23−g_23] instead of uncentered quantities, yields

    (λ/s)||T ρ^(1/2)||_HS
      ≤ (3C²+|g_12|) e_2+(3C²+|g_23|) e_1.                   (2)

There is no replacement of ||Tψ|| by a possibly vanishing expectation, no uncertainty relation with unspecified infinite moments, and no presumption that measurement of one Gram preserves the other's Born law. This strong state-norm argument rules out convergence even with signed-orientation cancellation.

Consequently a NECESSARY condition for the proposed complete nondegenerate deterministic geometry is

    λ_n/s_n → 0.                                                (3)

A fixed positive lower bound on this ratio along any subsequence directly contradicts (2), no matter which true Hamiltonian evolved these states, including both original Brown and Gaussian roots. At a fixed physical coordinate region geometry under refining mesh, selected face areas scale s_n∼μ_n² (or d_n² at an expanding-epoch physical spacing d_n=μ_n a), and (3) is precisely the necessary ħ_n/μ_n²→0 (or ħ_n/d_n²→0) hierarchy in fixed gravitational coupling conventions. It is stronger than area eigenvalue spacing alone: even if a particular physical area value is attained exactly by a spin eigenvalue at a finite ratio, the two independent Gram cross entries and a positive absolute triple cannot jointly concentrate in this sense. At fixed Planck area finite local faces eventually fall below the first nonzero area eigenvalue as well; Markov's lower-gap estimate on mean area gives prob(A_a>0)≤mean(A_a)/(λ√3/2) whenever the mean is finite. Thus it is not a solution to choose a very sparse population of spinful faces and claim that their mean equals the smooth metric; such a state cannot meet the required positive local deterministic Gram/triple tests.

## Extension to a genuinely transported collective physical flux

A distinct issue arises if one keeps a physical block of size L fixed while refining the microscopic graph. Choose three disjoint dual surface patches, e.g. three positive coordinate faces of a small block; let E_a be their distinct crossing-edge sets. Choose a rooted transport tree in the complement of all those crossing edges, reaching the sources of the active edges. This is possible for the specified open patches (only three faces of the box are selected, so the complement still connects their sources). Holonomy transport P_e along the tree maps the source frame of e to a common base frame. Define the actual collective physical flux

    F_a=Σ_(e∈E_a) Ad(P_e) p_e

with consistent outward orientation (choose the source factor and corresponding left generators). Since no transport path uses any active edge, the multiplication matrices Ad(P_e) commute with ALL active p_e. They may share passive links freely. Exact operator brackets then give [F_a^i,F_a^j]=iλ ε^{ijk}F_a^k, [F_a^i,F_b^j]=0 (a≠b). Under a Gauss rotation at the basepoint they transform in the adjoint, so their collective norms, Gram cross terms and absolute triple are true gauge-invariant quantities. One can see their self-adjoint Casimirs and direct-sum domains explicitly: for each configuration of the passive/tree holonomies, rotate each active SU(2) factor by the corresponding fixed group unitary. This fiberwise unitary rearranges the active flux generators to the usual total SU(2) angular momentum sums on each disjoint set; passive holonomies are unchanged. Thus the collective Casimirs have the ordinary total-spin spectrum, commute with the Gram and triple, and the compressed common algebra (1) holds exactly with X_a=F_a/s. Arbitrary numbers of active links, entanglement and gauge invariant states do not invalidate (2). If transports ran through active links, additional terms would occur, so their exclusion is a necessary assumption of this actual construction, not a casual identification of every extended flux with an SU(2) generator.

For a regular smooth continuum geometry at fixed time, take this block small relative to the geometry/connection variation radius (but not necessarily small compared with Planck length). Its three transported physical face integrals are approximately independent co-triad-normal vectors of magnitude ∼L², hence the true normalized absolute triple is positive for sufficiently small physical L. Their actual classical refined values converge by unitary path transport and surface Riemann sums, as previously proved on the original regular evolution. Therefore, even at a fixed physical block scale L, if one proposes that the SINGLE collective flux geometry meter defined above become a deterministic triad with vanishing Gram errors as microscopic refinement alone proceeds, the same exact necessary condition is λ/L²→0. For fixed finite L and fixed λ this fails as a statement of **zero-width limiting concentration**, even though λ/L² can be extremely small and a realistic finite error already satisfactory. Increasing the number of microscopic links inside the block does not erase the noncommuting algebra of the full physical collective flux. Additional independent averaging protocols may reduce estimator errors or different averaged geometry observables may have different limiting brackets; there is no assertion here that every macroscopic metric observable has a strictly positive variance independent of its measuring instrument. This is an operational condition on a specified genuine local/collective flux geometry and its exact physical algebra.

## Interpretation for the real original HLL finite-time continuum result

At each fixed graph the positive Hamiltonian acts on normal Gauss states, so (2) applies to the true time-evolved state at any finite regular or irregular physical time; it is not just a kinematic coherent-state ansatz. The preceding diagonal small-ħ propagation may always choose λ sufficiently small to satisfy (3), because the graph and physical interval are fixed when taking that limit. Taking μ→0 at fixed ħ instead cannot produce the already established deterministic local nondegenerate Gram/triple geometry in this sense, even if the exact original continuum classical equations hold in a different asymptotic regime. Condition (3) by itself is NECESSARY, not yet a sufficient uniform dynamical Egorov estimate: the HLL root and its increasing number of degrees require control of derivatives, local dust margins, regulator time scales and state localization. At coarse physical volume or mass with fixed Planck scale, existing regular quantum dynamics or weak collective averages may remain meaningful; this theorem does not disprove those or the original theory.

**Proof scope:** stock Lean checks the exact finite Levi-Civita sign, bounded detector/triple probability algebra and strictly positive scale margin. Full common-domain operator identity, conditioning, mixed-state Hilbert-Schmidt contraction and genuine collective transport representation are the analytic proof above.
