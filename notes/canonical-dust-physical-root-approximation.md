[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual closed physical HLL positive-root sum: rigorous finite-spin approximation for dynamics, spectral filters and zero constraints

This gives a mathematically justified finite dimensional approximation scheme for the ORIGINAL positive physical Hamiltonian on any fixed finite cubic graph. It keeps the true positive root in the correct order, the correct signed primitive closure, and the full positive form sum. It does not assume that the local roots commute, that compact spin tests automatically form a core for an unrestricted sum of fractional domains, or that a naive square spin truncation has the same physical boundary condition. Such assumptions can fail in the critical Brown root examples already documented. This is a core operator/spectral closure result, independent of the previously used semiclassical packet approximation.

## Choose and state the original positive realization exactly

Let K be the full compact finite-graph SU(2) holonomy Hilbert space, or its closed Gauss invariant subspace. Let D be the union of all finite spin-network sectors. For each site of the true Gaussian/Brown HLL Hamiltonian let T_v,0 denote its original signed polynomial/radicand primitive on D, including the actual Euclidean and nested Lorentzian volume-root words and the chosen original vector coefficients. We use the positive realization already specified in the preceding original domain and propagation notes:

    T_v = closure(T_v,0),
    S_v = T_v^* T_v,
    h_v = S_v^(1/4),       H = positive closed form sum Σ_v h_v.

Formal adjoints of the finite words on D exist there; volumes preserve edge spins and each finite fundamental holonomy word shifts only finitely many labels by bounded increments. T_v,0 is therefore densely defined and closable (its adjoint has dense domain), and its closure is the specified minimal signed primitive. T_v^* T_v is self-adjoint nonnegative. This construction does not require T_v to be essentially self-adjoint or even symmetric. Use the gauge-covariant contractions of the original expressions so every scalar T_v and hence S_v commutes with Gauss projection; spin cutoffs do likewise. The sum form domain is `D(q)=∩_v D(h_v^(1/2))`, `q(u)=Σ_v ||h_v^(1/2)u||²`. It is dense because D is included (all original finite words map D to D, and T_v^* extends the finite formal adjoint there), and closed because the finite sum of complete form norms is complete. Thus the specified positive H is unambiguously self-adjoint by the closed form representation theorem. This argument uses that realization; if one instead explicitly chose a different sign extension or reversed T_v and T_v^*, its operator could differ. No claim that every alternative realization agrees is made.

## Rectangular spin restriction: keep all signed primitive output, not merely its projection back

For each increasing integer J, P_J is the simultaneous spectral projection bounding every edge spin by J, with `D_J=P_J K` finite-dimensional. For each local primitive its finite original words imply T_v D_J⊂D_(J+r_v) for some fixed finite shift allowance r_v independent of J. The exact evaluation of the signed primitive on D_J thus gives a RECTANGULAR finite matrix, all output spins kept through J+r_v. Define as a bounded finite-rank operator on K

    R_(v,J)=T_v P_J : K→D_(J+r_v),
    S_(v,J)=R_(v,J)^* R_(v,J)≥0.

On D_J this is exactly the rectangular matrix Gram product, zero on its orthogonal complement. In particular its quadratic form is ||T_v P_J u||². A common wrong truncation first projects the output back to D_J, `P_J T_v P_J`; that loses the squared norm of every outgoing spin component and changes the quadratic form at the cutoff. A further wrong step takes the root of a signed truncated matrix without its positive adjoint product. We do neither. The calculation remains finite because the actual label shift is bounded. No approximation to the true volume eigenmatrices inside the retained blocks is needed.

We prove S_(v,J)→S_v in strong resolvent sense by the closed-form criterion, without assuming a common core for the later full fractional sum:

* Lower form bound: suppose u_J converges weakly to u and q_J=||T_v P_J u_J||² stays bounded along a subsequence realizing the liminf. P_J u_J converges weakly to u because P_J→I strongly and weakly convergent sequences are norm-bounded. The vectors T_v P_J u_J have a weakly convergent subsequence. The graph of the closed linear T_v is a norm-closed linear subspace of K⊕K, hence weakly closed, so u∈Dom T_v and that weak limit is T_v u. Weak lower semicontinuity gives ||T_v u||²≤liminf q_J.
* Upper form recovery: for u∈Dom T_v, D is a GRAPH-NORM core by the definition T_v=closure(T_v,0). Choose finite-spin approximants u_J∈D_J with u_J→u and T_v u_J→T_v u, e.g. retain the current approximant until the cutoff includes the next one. Then q_J(u_J)→||T_v u||². Outside Dom T_v the upper requirement with infinite form value is vacuous.

These two Mosco properties imply strong resolvent convergence of the represented nonnegative operators; equivalently minimize the quadratic form plus ||u−f||² and use the lower/recovery bounds for the unique resolvent minimizers. There is no need to suppose that P_J u converges in the T_v graph norm for arbitrary u∈Dom T_v. This is crucial for the degenerate and critical signed primitive domains. In particular h_(v,J)=S_(v,J)^(1/4) has the same strong spectral-functional limit to h_v for bounded continuous functions. Its definition is a finite matrix positive fourth root, extended by zero on the complement.

## Full true form sum without a hidden simultaneous form-core assertion

Even if D is a core for every local form, that fact alone does NOT establish a common form core for the maximal dense intersection of all local fractional domains. We avoid needing such a nontrivial assertion. For ℓ>0 use the bounded positive monotone regularizations

    h_v^(ℓ) = ℓ h_v (ℓ+h_v)^(-1),
    H^(ℓ) = Σ_v h_v^(ℓ).

By the scalar spectral theorem r_ℓ(x)=ℓ x/(ℓ+x) lies between zero and min(ℓ,x) and increases pointwise to x as ℓ→∞ for every x≥0. Thus the closed bounded forms of H^(ℓ) increase to the actual closed positive sum form q, including infinite value off its form domain. Monotone closed-form convergence yields H^(ℓ)→H in strong resolvent sense. This uses only density and closure of the given form sum, not an unproved identity of a minimal Friedrichs sum with some maximal extension.

Now use a completely finite matrix on D_J, extended by zero,

    H^(ℓ,J) = Σ_v ℓ h_(v,J) [ℓ+h_(v,J)]^(-1).

For each fixed ℓ the summands converge strongly to h_v^(ℓ) as J→∞, by the local spectral-functional convergence above. They are uniformly norm-bounded by ℓ, so H^(ℓ,J)→H^(ℓ) strongly with uniform bound N_v ℓ. Powers and the uniformly convergent exponential series (or a direct Duhamel estimate on compact time trajectories) then give strong convergence of exp(−itH^(ℓ,J)/ħ) to exp(−itH^(ℓ)/ħ), uniformly for t in each compact physical interval. In the second ℓ→∞ limit the monotone form convergence of these self-adjoint operators implies strong unitary convergence to the ACTUAL exp(−itH/ħ) uniformly on compact t. One justification is to approximate each input vector by a smooth compact-energy spectral cutoff of the limiting H, use resolvent convergence to obtain tight spectral measures uniformly along the approximants, and approximate the exponentials uniformly over the compact (time,energy) rectangle. This also follows from the usual self-adjoint strong-resolvent unitary convergence theorem. The microscopic physical ħ and graph are fixed throughout. Thus the correctly ordered double limit

    lim_(ℓ→∞) lim_(J→∞) exp(−itH^(ℓ,J)/ħ) ψ
        = exp(−itH/ħ) ψ

holds in state norm for every true Gauss state, uniformly on finite intervals. A diagonal sequence exists for any finite collection of prepared vectors and finite observation windows, including growing finite lists selected before each choice of ℓ,J. The bounded finite matrix procedure supplies a rigorous regulator convergence path to the original quantum dynamics; the intermediate ℓ bound is removed, not an alternative Hamiltonian imposed physically. No specific uniform rate across graph refinements, large times or fixed regularity classes is asserted.

## Spectral weights, true zero sector and quantitative approximate local constraints

The same limits give bounded continuous physical spectral filters f(H) on every state, and spectral intervals at continuity points of its spectral measure. Near a discontinuity one must retain the appropriate ordered spectral approximation; equality of small finite-spin eigenvalues or counting zero eigenvectors of the truncated H is not a valid test of the true exact kernel. On the original specified realization positivity gives the exact domain-sensitive characterization

    ker H = ∩_v ker h_v = ∩_v ker T_v.                            (1)

If Hu=0 then q(u)=0, forcing each local h_v^(1/2)u=0. Conversely a common zero vector lies in the sum form domain and its polarized form against every test vanishes; the representation theorem gives u∈Dom H and Hu=0. For each v, the spectral zero of the fourth root coincides with the kernel of T_v^*T_v, which is exactly ker T_v (requiring its actual closed domain). Nothing asserts that ker signed Brown radicand automatically equals ker of its separate constituent scalar and vector constraints. Nor that all these local kernels strongly commute. The exact joint projection follows as the strong limit of the full heat semigroup exp(−τH), τ→∞, by the spectral theorem. Combining limits in order supplies a legitimate finite-matrix route to its action on any state,

    P_kerH ψ = lim_(τ→∞) lim_(ℓ→∞) lim_(J→∞) exp(−τ H^(ℓ,J)) ψ.

All three limits are necessary to specify the true answer. In particular a finite J can contain spurious zero modes, and existence/rank of a finite zero space alone says nothing about (1) in the limit. This gives an actual exact physical zero-sector characterization, not a new proof of full anomaly-free original gravitational constraint algebra.

Finally if a state u has finite original physical energy form q(u)≤E and unit norm, the actual local root spectral projectors Q_v(η)=1_(η,∞)(h_v) satisfy

    Σ_v ||Q_v(η)u||² ≤ E/η

by the positive spectral theorem and q=Σ q_v. If desired apply the complementary low-root projectors P_v=1−Q_v successively in ANY order on the original state. The telescoping difference P_N…P_1−I is a sum of each (P_v−I) left-multiplied by products of contractions and with identity on the original input to its right. This yields

    ||P_N…P_1 u−u|| ≤ Σ_v ||Q_v u||
                      ≤ sqrt(N E/η).

It proves an operational near-joint low-root filter bound for the actual noncommuting original local constraints. It does not make the order-independent exact joint product a projection, and it is useful only when the indicated error is small. No exact conservation of individual h_v by H is asserted; total positive energy is the controlled quantity.

**Proof scope:** stock Lean checks the exact rectangular norm residual, bounded Yosida sign/monotone identities, positive sum and spectral event budget. The actual minimal signed primitive closed-graph proof, strong resolvent convergence, finite matrix unitary limit, sum form and joint-kernel statements are analytic operator theory linked to the specified original spin words, not end-to-end Lean formalized infinite-dimensional analysis.
