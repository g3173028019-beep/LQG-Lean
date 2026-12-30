[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# From the Kolmogorov arc law to true graph coordinates

A product σ-algebra on the set of analytic arcs permits coordinates for different parametrizations, a parent arc, and its own two halves. It is not sufficient to *define* the product of three symbolic words and call that a physical connection.

Core results:

- **Actual path queries:** on every single common graph assignment, the observable of an original arc equals the product of its two affine subarc observables, and a reversed geometric arc is the inverse. More generally endpoint-fixing increasing reparametrizations preserve the entire ordered physical word.
- **Independent entire arcs:** whenever listed arcs meet only at endpoints, their signed fine-coordinate words involve disjoint nonempty sets of coordinates. An explicit Haar-preserving finite circuit realizes their joint arc readings, in any larger graph that also contains other edges. There is no independent resampling of crossings or hidden multiplication of repeated coordinates.
- **Independent physical subarc coordinates for every coarse family:** each chosen closed geometric cell can itself be run as an entire regular subarc. Different representative cells meet only at endpoints. Every assignment on a test chart lifts to a graph refined by extra marks. For any enlarged test chart containing the original arcs and the standalone representative subarcs, all original readings are computed solely from those independent subarc holonomies, with appropriate signs. Arbitrary marks previously chosen for the original graph need not already be in the enlarged chart. That last condition matters when transferring a projective finite-dimensional calculation to the continuum law.

Native receipts: `AnalyticMeshManifoldSubpathCylinders`, `AnalyticMeshManifoldPathIdentities`, `AnalyticMeshManifoldIndependentArcs`, `AnalyticMeshManifoldCellSubedges`, `AnalyticMeshManifoldSubedgeTransport`, `AnalyticMeshManifoldCoordinateRecovery` (SHA 190f063a…).

Pinned standard probability source: `AnalyticMeshManifoldRealPathRelations` realizes the analytic reparametrizations in actual chart coordinates and derives, for each fixed subdivision or inverse pair, an almost-sure identity between the separately indexed coordinates of the actual Kolmogorov law. Countable families may be intersected, but this is not a simultaneous pointwise claim for all uncountably many relations. The genuine matrix/SU(2) Borel Haar law for the independently controllable two halves is in `AnalyticMeshManifoldRealSplitLaw`, source only pending the official locked Mathlib cache. No full build or network rebootstrap was attempted.

