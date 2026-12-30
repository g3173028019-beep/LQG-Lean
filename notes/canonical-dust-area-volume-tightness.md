[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Fixed-Planck smooth actual regional volume excludes tight actual transverse slice areas on cubic refinement, even with fully collapsed microscopic shapes

The preceding atomic-volume theorem shows that in any fixed-action smooth nonatomic **true AL regional volume** limit all individual volume atoms shrink in probability. On cubic graphs of bounded fixed valence and embedding orientation type, this additionally means all occupied positive-volume vertices must escape every fixed incident spin bound. Combining this with the genuine positive AL area of complete material cross-sections yields a strict incompatibility with uniform regular slice area at fixed physical volume and Planck. No local regular shape assumption is needed, so choosing only the highly collapsed states left open by the earlier topology and shape tests does not automatically resolve this particular joint geometry problem.

## Uniform positive-vertex-volume gap under a fixed incident spin cap

Keep the original periodically refined cubic graphs, n≥3, with the same local valence/orientation type and the fixed physical area quantum λ>0. For each fixed finite J let P_{v,J} be the exact joint edge-spin cap on all original edges incident at v, which commutes with the actual V_v. The local AL operator on it has a **finite set** of possible eigenvalues independent of n and v: the finite set of incident representations j≤J and fixed local tangent orientation pattern give only finitely many finite intertwiner blocks, with the same cubic signed flux matrix formula and the SAME fixed physical constants λ,κ,β. Gauge invariant intertwiners or the full local block only restrict this finite set. Thus the strictly positive values in this finite set, if any, have a minimum δ_J>0 uniformly for every mesh and vertex. If none occur, simply select any δ_J>0; all cap-volume outcomes are then zero. This argument does not assert a global AL volume gap across all spins or varying local valences. Indeed small positive high-spin volume levels are exactly the possible escape.

By the previously proved true nonatomic regional limit, Pr(max_v V_v≥δ_J)→0 for every fixed J. Therefore

    Pr(exists v with V_v>0 and all incident j_e≤J) ≤ Pr(max_v V_v≥δ_J) →0.

For each fixed spin cap, **with probability tending to one, every positive-volume vertex has at least one incident edge above that cap**. This is stronger than just occurrence of some large spins or some small shape factors in the state. The simultaneously measured total proper volume converges to some fixed positive value V, so with probability tending to one there is at least one strictly positive-volume vertex. As a result the maximum edge spin on the graph must tend to infinity in probability for such a volume limit, even though the physical total volume stays fixed. There is no assumption of finite-graph physical-state regularity; the argument concerns exact spectral events.

## Exact material cross-section areas bound all edges pointwise

For each direction i=1,2,3 and each transverse material layer r define the complete coordinate cross-section halfway between two parallel layers of vertices. It intersects precisely the positive i-oriented edge punctures crossing that slice, transversely in their interiors; the other oriented edges are parallel and do not contribute. Its actual AL area is the positive sum

    A_{i,r} = Σ_(edges e crossing that slice) λ sqrt(J_e²),

with the common original area convention. These exact spin Casimir sums strongly commute with every V_v and with each other. Each original edge occurs in exactly one of the corresponding oriented slice sums, so a uniform bound on the complete slice areas bounds EVERY original spin every time, irrespective of entanglement or flux directions. In particular for a fixed M<∞ the event max_{i,r}A_{i,r}≤M implies all actual edge spins≤some finite J(M,λ), fixed independent of the mesh. The positive-volume cap-gap argument above then shows the exact spectral event implication

    { total V>0 } ∩ { max_{i,r}A_{i,r}≤M }
                        ⊂ { max_v V_v≥δ_(J(M,λ)) }.

Take actual joint probabilities. In any sequence with smooth nonatomic true regional volume limit and fixed positive total volume, the right-hand probability tends to zero. Hence for every fixed M,

    Pr( max_{i,r} A_{i,r} > M ) →1.

This proves the actual maximum material slice area diverges in probability at fixed physical action, under the volume hypothesis, even allowing every vertex shape to be arbitrarily collapsed. It is impossible simultaneously to have the exact regional AL volumes converge to a fixed smooth positive continuum volume AND have the maxima of the actual AL area of these refining material cross-sections form a tight sequence. A smooth regular continuum metric on a fixed compact material torus has bounded physical areas of all parallel cross-sections, so the uniform actual slice-area convergence expected from a fully resolved regular geometric limit would imply precisely this forbidden tightness.

This strengthens earlier fixed-Planck obstructions: it does not require a noncollapse shape ratio, winding connectedness, local Gram concentration, fixed microscopic spin multiplicity, or independent microscopic cells; it uses only the actual globally bounded-valence cubic geometry and nonnegative true regional measurements. It also carefully does NOT exclude separate convergence of the area of every fixed macroscopic slice WITHOUT uniform control over slice offsets: hypothetical increasingly thin large-area spikes might evade a fixed finite selection of slices, so the maximum condition matters. Neither does it exclude a limit using coarse flux-combined effective area instead of the positive AL puncture-sum area, a growing physical volume scale, an action scale decreasing with refinement, an unbounded-valence graph family, or other observable choices. At fixed action the genuinely smooth uniformly resolved exact AL area/volume reading requirements are jointly incompatible; additional theory is required to explain why the intended physical continuum limit would use weaker or renormalized readings. All claims concern actual measurable bounded spectral probabilities and therefore apply equally at a specified finite actual original physical time if the volume and area hypotheses are made there. No mean-area domain, semiclassical product packet, or quantum clock stability is being assumed to rule out those simultaneous geometric limits.

**Proof scope:** Lean verifies exact slice puncture positivity, finite-cap atom separation and probability budget algebra. The uniform local spin-capped finite spectrum, genuine area/volume commuting spectral law and fixed-Planck maximum-area divergence are the full analytical proof above.
