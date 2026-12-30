[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Finite-duration experiments classify the inverse-square zero spectral moment of the whole constraint

Take **any** nonempty finite scalar-clock interval I and F∈L²(I;K), regarded as one fixed preparation for all extensions of the actual full-line coupled negative-exponential LQC constraint. No choice of quantum realization is used to construct P_I: it is the restriction of the original homogeneous zero-energy wave with freely specified incoming and outgoing right traces. Put p=(p₊,p₋)=P_I*F. The [exact whole-line joining/control theorem](lqc-whole-clock-joining-and-causal-control.md) says that F has a **unique maximal-graph auxiliary preimage** v_F and that its strict future trace r satisfies

    x=D^{1/2}r₊=(i/2a)D^{−1/2}p₊,    y=D^{1/2}r₋=−(i/2a)D^{−1/2}p₋.

The flux space is K and the accessible strict flux profiles x,y are exactly T=Dom D^{1/2}; the bounded map F↦(x,y) is onto T⊕T in its graph norm, with bounded right inverse for each I.

## The actual full-line spectral criterion

Let U be a unitary on K mapping T boundedly onto T with bounded inverse; require conj(U)=U* for a reality invariant reflection. This includes all volume-dependent phase sequences, and all real Householder mixings along a unit vector in T, not only diagonal translations. There are conjugation-preserving whole-line self-adjoint realizations A_U of the complete original constraint, with

    ∫_{E≠0}|E|⁻² dμ_{A_U,F}(E) < ∞
       ⇔ v_F∈Dom A_U
       ⇔ y=U x
       ⇔ D^{−1/2}p₋ + U D^{−1/2}p₊ = 0.                         (1)

This holds for **every** finite-interval F at all positive exponential slopes a,q>0, including the critical a=c. Any self-adjoint extension containing the strict matching subdomain below gives exactly (1); uniqueness of the realization on rougher states is not assumed. There is no point mass at zero in any completion.

To construct the domain, start from the closed minimal domain and all actually retarded v_F with finite-duration F satisfying y=Ux; finite sums still have finite-duration support of the source. The domain is symmetric: the past current of two such solutions is zero, while the actual future Green form 2ia(<x,x'>−<y,y'>) vanishes by unitarity. Its invariance under real conjugation follows since the two conjugated traces exchange and U conj(U)=I. Its dense symmetric closure therefore has equal deficiency indices and a real self-adjoint extension (choose conjugate bases). This extends the [finite-energy reflection-domain construction](lqc-exponential-relational-endpoint-flux.md) directly to arbitrary time-localized sources rather than to a selected family of model states or individual diagonal phases.

Every matched v_F is already in the starting domain. Conversely take k=x−U*y≠0. Because U* preserves T, k∈T. Prepare, on the very same interval if desired, a probe with x'=k, y'=Uk. Its whole-line maximal preimage is in the chosen self-adjoint domain, and its boundary current with v_F equals 2ia∥k∥². Hence v_F cannot belong to any extension containing the strict domain. Since C*v_F=F and there is no other auxiliary preimage, F is in Ran A_U exactly in the matched case. The spectral theorem for a self-adjoint injective A gives F∈Ran A iff the inverse-square spectral moment is finite. No absolute continuity, asymptotic power law, pole, or limiting absorption assumption is needed. This proves (1).

In a matched case the integral equals ∥v_F∥² and is bounded by C_I²∥F∥², uniformly over all matching extensions for that F. Consequently μ_{A_U,F}([−ε,ε])=o(ε²) and ∥(A_U−iε)⁻¹F∥²→∥v_F∥². In an unmatched case the same squared resolvent norm diverges monotonically to infinity, because it integrates 1/(E²+ε²) against the **same** source's positive spectrum. This general theorem does **not** by itself give a divergence rate, a nonzero unsmoothed density μ/(2ε), or a whole-line rigged inner product. Stronger linear exponents previously proved on particular noncritical subspaces are separate statements.

## What this determines experimentally at the mathematical level

For each finite I, the matched sources form the kernel of the explicitly displayed continuous surjection L²(I;K)→T, up to a nonzero scalar. They form a closed infinite-codimension linear subspace, so the divergent inverse-square response is open dense amongst those finite-clock L² sources. A fixed matched source exists for arbitrary x, y=Ux; by the control formula it need not be finite in volume, though smooth clock and finite volume preparations are dense. Exact membership in a proper closed subspace is not robust against arbitrary perturbations.

If two regular reality-compatible unitaries U,V differ, choose x∈T with Ux≠Vx (T is dense), and choose **one actual source on I** producing (x,Ux). Its spectral inverse-square moment is finite for A_U and infinite for A_V. Thus knowledge of which finite-clock sources have finite inverse-square response determines the whole U, even if its entries mix widely separated volumes; this does not determine possible extension freedoms outside the strict trace sector. For a diagonal phase U_n=exp(2iχ_n), (1) reduces to the directly testable p₋,n=−exp(2iχ_n)p₊,n for every n. For a nondiagonal real involution exchanging two normalized channels it similarly detects the actual cross-volume reflection with an unchanged auxiliary source, not by preparing different physical states in the compared domains.

Lean 4.37.1, single leaf: `LQCExponentialClockSourceSpectralMatching.lean` checks general unitary-current separation, reconstruction from all surjective preparations, single-source distinguishability, complex doubled phase matching, and the nonnegative pointwise resolvent-weight complement. The full-line propagator, von Neumann domain and spectral measure arguments are analytic.
