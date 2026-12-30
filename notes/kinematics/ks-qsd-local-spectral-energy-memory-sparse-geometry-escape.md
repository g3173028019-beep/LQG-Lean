[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Local energy memory controls penetration into soft magnetic-cap transitions

The smooth cutoff comparison reduced the required genuine reference trajectory criterion from six powers of inverse old spin to plain vanishing escape norm over a fixed physical interval. The following result goes toward that remaining problem: the actual ordinary regular-reference local *spectral energy memory* controls the probability of penetrating the deep transition band of a smooth high-current-spin/volume cap on local neighborhoods, and controls the spatial fraction doing so. The wide hard exterior is already an exact artificial reducing region of this reference and is NOT a nontrivial physical regularity result. It exploits the fact that a reference ordinary local word can be smoothly capped on both sides so it vanishes identically outside the genuine original geometric collar. The nontrivial issue is reaching a substantial transition toward the cutoff, not the artificially inaccessible region outside its support. This is not a proof of the narrow all-stars raw-agreement regularity required for full state-norm transfer.

## Use a local cap on the genuine ordinary local operator, not an angular truncation

Take the same actual disjoint fixed-middle-star factorization, true original Euclidean and Lorentzian normalized local S_i=H_i/ell, and actual AL V_i=ell³ v_i. In the regular proof-reference arrange the existing inner-spin/signed-cubic cutoff as a positive sandwich

    S_i^reg=C_i S_i^smooth C_i

with a smooth product C_i supported in a fixed nondegenerate current-total-spin/volume spectral collar P_i of the actual star, equal to one on a narrower old-regular collar; S_i^smooth has the usual bounded regular coefficients. It keeps the complete actual angular-history quotient and all modes. Distinct-star local operators commute exactly. This particular bounded reference variant has the same actual raw word on its inner agreement collar to arbitrary order, and the same globally bounded slow-variable commutator estimates (multiplying by smooth caps preserves them). More importantly, S_i^reg is *exactly* zero on the complement of P_i and preserves P_i.

Set H=sum_i ell S_i^reg, V the same positive regular total AL proxy with fixed physical volume bounds, W=sqrt(V), Theta=−2 W H W. The positive physical collar K=sqrt(Theta)∈[a,b] is fixed away from zero by the selected initial positive volume-energy preparation. Weaker local and global cutoff support conditions are distinguished: the wide P_i is the support of the genuine normalized local reference, while the narrow inner region where C_i=1 is that on which the raw original word agrees. Nonzero local energy alone does not force the latter exactly.

Let g_i be a smooth real spectral function, 0<=g_i<=1, g_i(0)=0, equal to one in the chosen compact local spectral window near an actual strictly nonzero positive or negative ordinary local energy. Such windows were already shown to exist on the full true angular principal generator (without a four-mode truncation), and signed local populations with those windows were used for the fixed-volume initial balance. At every fixed physical mesh the old-spin regular approximants approach these leading true local windows as j increases. Because S_i^reg annihilates P_i^perp,

    g_i(S_i^reg)=P_i g_i(S_i^reg) P_i,
    P_i^perp (1−g_i(S_i^reg))=P_i^perp.

This is an exact support statement in the actual high-spin/volume spectral geometry, not a conclusion from a volume expectation. Observe that since P_i commutes with the regular volume and every other local factor, the same exact support shows P_i REDUCES the reference Theta and K. Therefore wide exterior probability is constant from the outset; that fact is only a reference construction's artificial confinement. It cannot be used as evidence that the genuine raw dynamics stays regular.

## Turn the slow spectral memory into a local geometric escape probability

Write G_i=g_i(S_i^reg). The previous local energy-memory estimate comes from [H,G_i]=0 and

    [Theta,G_i] = [W,G_i] W^−1 Theta + Theta W^−1 [W,G_i].

The regular slow-variable derivative gives ||[W,G_i]||<=C ell³/j, since only the actual i-th normalized local volume participates. With two fixed compact positive energy wings the physical derivative norm of the compressed G_i is at most C ell (eta=ell²/j). Use a slightly larger positive energy collar P_big containing the conserved prepared physical support P_in with fixed margin. For the actual evolving reference state ψ=P_in ψ, this gives

    ||P_big (1−G_i) ψ(φ)|| <= δ_j + C ell T

on |φ|<=T whenever the initial true local window norm δ_j is small. This follows by integrating the actual physical Heisenberg generator for P_big G_i P_big, not by postulating that the uncompressed local G_i is a Dirac observable.

One must also control the extra energy wing to conclude the full local spectral detector norm, because g_i(S_i^reg) need not preserve the chosen positive band. The reference Theta is bounded globally at fixed mesh (its unrestricted normalized total H scales as ell^−2), and the exact commutator identity above yields ||[Theta,G_i]||<=C_mesh/j on that whole bounded chart. The spectral sets P_in and 1−P_big have fixed positive separation. The ordinary separated-block Sylvester inverse, or splitting into the two ordered outside half-lines, gives

    ||(1−P_big) G_i P_in|| <= C_mesh/j.

This controls the uncompressed local energy error

    ||(1−G_i) ψ(φ)|| <= δ_j + C ell T + C_mesh/j.

Now consider the genuinely nontrivial deep TRANSITION region, with spectral projector D_i(c)=1_(C_i≤c) on the actual soft cap, for any 0<c<1. Its complement is not an exact invariant region. Because g_i is supported away from zero at distance λ_i>0, write g_i(S)=S h_i(S), where h_i(s)=g_i(s)/s with h_i(0)=0 and ||h_i||≤1/λ_i. The genuine cap sandwich implies

    ||D_i(c) G_i||=||D_i(c) C_i S_i^smooth C_i h_i(S_i^reg)||
                  <= c ||S_i^smooth||/λ_i.

Consequently the actual evolving reference has

    ||D_i(c) ψ(φ)|| <= δ_j + C ell T + C_mesh/j + c ||S_i^smooth||/λ_i.

Here C may be chosen uniform over the finite local shapes and sign-window types in the earlier conical construction; for the smooth warped family compact shape types allow common windows/margins wherever their generator supports stay separated from zero. The fixed-mesh high-spin choice absorbs C_mesh and δ_j errors before refinement. With c~ell the probability of reaching this deep transition is O(ell²(1+T)²) on any fixed physical reference interval. This is nontrivial even though the exact wide cap exterior is reducing; it does not merely restate that artificial confinement.

For an OPTIONAL, more demanding near-extremal spectral preparation there is a second estimate controlling the upper part of the same transition. Suppose for sign σ_i=±1 a true bound σ_i S_i^smooth≤L_i I with L_i>0 is close enough to the actually prepared full principal spectral endpoint that initially <σ_i S_i^reg>≥L_i−ε_i. The cap then gives σ_i S_i^reg≤L_i C_i², an operator inequality for either sign. The same local slow-memory derivative applied to S_i^reg itself yields

    1−<C_i²>_(φ) <= (ε_i+C ell T)/L_i.

For a fixed β<1, the actual probability of C_i≤β is bounded by this ratio divided by 1−β². This could control most of the cap transition if near-extremal windows can be prepared at the desired genuine nonuniform shape with the requisite tight endpoint bounds. That last preparation is an extra hypothesis, not established for all the earlier signed populations. Exact equality C_i=1 is still not implied.

## Sparse escape at fixed physical scale, and exact limit of what follows

The commuting across-site genuine cap projections D_i(c) allow an actual joint measurement of which stars enter the deep current-spin/volume transition. Define its fraction F_bad=(1/q) sum_i D_i(c). Let E=δ_j+C ell T+C_mesh/j+c sup_i(||S_i^smooth||/λ_i). For a state prepared with the uniform local window errors above,

    <F_bad> <= E²,
    ||F_bad ψ|| <= E.

The second inequality uses 0<=F_bad<=1. For any fixed ε>0, the actual probability that a spatial fraction at least ε of cells is bad is at most <F_bad>/ε, which tends to zero on the fixed-volume regular reference refinement. For a bounded smooth spatial weight the weighted bad fraction is bounded in absolute value by the same operator times its sup norm. Since every regulated cell volume is O(ell³), the total reference regulated volume supported on these bad outcomes likewise has expectation O(ell²(1+T)²) at fixed physical volume. This is an actual sparse-deep-transition probability and volume fraction statement for the full angular reference dynamics, not a local magnetic-variable c-number fit.

For a chosen set J of k actual neighboring stars, the commuting event that at least one is bad has probability bounded above by k times the single-star bound, independent of entanglement. Hence a growing neighborhood of o(ell^−2) stars still has none of its local caps in that deep transition in probability along the whole fixed physical scalar interval at each measured time. This includes mesoscopic blocks with many genuine cells and size tending to zero while being much greater than the mesh spacing.

It is essential not to misread this result as the conjunction over the complete fixed-size volume. q~ell^−3, so the direct global union bound is of order q ell²=ell^−1 and is useless. The total escaped fraction can vanish even when at least one escaped star has probability one. Moreover the deep-transition control does not prove that any cap remains identically one, the narrower raw/B agreement region. An extra dynamical estimate is needed to keep the local cap transitions small and to propagate the weak raw comparisons in the presence of a sparse collection of defects. The full norm-transfer condition in the previous packet therefore remains open, and the actual raw unrestricted evolution is not substituted by this reference result. In particular no exact true unbounded volume of a bad raw star is claimed small just because its reference volume is bounded.

This result gives an explicit nonuniform fixed-volume physical-reference deep-transition control mechanism driven by the actual local ordinary-energy spectral law. It supplies local and spatial empirical control at all physical times as a quantitative intermediate step toward the required whole-path transfer, without assuming a full joint magnetic guard or dropping the original Lorentzian word. Lean verifies the genuine soft-cap factorization/support/complement and actual two-volume-wing algebra and basic probability scale identity. Spectral-band derivative, separated exterior energy-wing estimate, actual state preparation and joint-measure probability bounds are analytical.

