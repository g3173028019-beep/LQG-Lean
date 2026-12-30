[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Joint all-shape operator control whenever the largest true radial colour dominates the entire exterior

In the CP16 limiting physical EPRL pressure kernel, the full dyadic sector with maximum radial dimension K and maximum source/target exterior dimension L such that K≥C L (fixed sufficiently large C) is absolutely norm-summable, **even with arbitrarily unequal dimensions on the 48 exterior colour slots**. Earlier L^(61+δ)K^-9 required roughly K≥L^7. The improvement uses an alternative genuine all-tag wiring at ALL 24 sites, the CP17 axial magnetic line estimate on both sides, and an anisotropic count on the true connected radial graph. It is not a conclusion about the remaining K=O(L) hierarchical mixture or about high matching spins outside the cofinal kernel.

## A second physical operator routing valid for all eight side orientations

A (source) supplies the two m legs and B (target) consumes the n legs in all true flag cells. At each cell put the C low radial symbol in its **pair-source** orientation if its side tag is input, or its pair-sink orientation if C tag is output. Put the true D–E radial transfer T_k(x,y) in the opposite Hilbert-vector orientation (respectively sink or source). This uses its genuine original HS estimate Cφ(d(x,y))h(d(x,y)), h=1+1_(d<1)/d, not an identity in the radial channel.

With C as source, D receives physical (m_D,r_x) and sends (n_D,k); E receives (m_E,r_z) and sends (n_E,k). Conversely with C as sink, D receives (m_D,k) and sends (n_D,r_x); E receives (m_E,k) and sends (n_E,r_z). **Independently** at each of D/E its tag may be an input OR an output: for any chosen two physical input and two output legs the exact SU2 pair-rank decomposition supplies either the normalized stack or its adjoint. For tag output the row in rank s is the map C_out ε_s C_in†/sqrt(2s+1) with orthogonal tag output. For tag input one instead takes the adjoint of the stack with input/output magnetic pairs interchanged; the true pair projections in both ranges are orthogonal. Changing the four-valent intertwiner basis for this local pair split is a unitary on the legitimate shared side-tag space. Thus the norm in BOTH cases is ≤[1+2max(|j_in−r_in|,|j_out−r_out|)]^(-1/2), by the actual common-rank Gauss triangle. This argument applies even when D and E have opposite tag directions. A,C(or the Hilbert-vector source), the two side stacks in parallel, then B and the complementary radial sink form an acyclic network; no magnetic trace or extra open-tag multiplicity is hidden.

The original C–D,C–E transfers remain on their radial wires, each in op norm bounded by its φ root weight. Thus w_1=φ(ox)φ(oy)h(xy) from AxialPairComparablePressure is precisely an admissible outer weight for both physical A/B line maps (dropping φ(xy)≤1). The arbitrary entangled spectator side tags in the full bilinear matrix element are covered by its positive operator L² bound. In particular we did not multiply a fixed-D/E-tag factor into an unrelated full-tag estimate: both stack gaps and axial line powers occur in ONE full five-tag pairing.

## K≫L forces every actual radial spin into that same scale

Write d_v=2r_v+1 for the 14 true radial dimensions on the subset vertices, and x_e,y_e for source/target unmatched colour dimensions. At any of the 24 sides e=uv a nonzero compact invariant implies

    |d_u-d_v| ≤ x_e+y_e-2.

All dims at most a constant times their dyadic box scales; let L=max_e max(M_e,N_e). The unmatched graph is connected and has fourteen vertices. Any vertex can be joined to a maximum by at most thirteen unmatched edges. If max_v d_v∈[K,2K) and K≥C L (e.g. C=128 suffices), all d_v≥K/2 and both exterior dimensions are <2L. Consequently every D/E stack gap in the preceding actual wiring is ≥cK: each side compares one radial and one exterior index in each of its true pairs. There are 48 normalized side stacks, giving K^(-24) in the **all shape** upper on the entire network. This is uniform in the physical radial assignments and valid on all 48 exterior colour slots, even when the latter include tiny labels.

For fixed r the remaining scalar majorant of the block operator between exterior colour-multiplicity spaces, up to arbitrarily small powers, is

    C K^-24 ∏_e(x_e y_e)^(-1/2+η) Δ(x) Δ(y),
    Δ(x)=∏_actual flags t (1+|x_D(t)−x_E(t)|)^(-1/4).

The prefactors are the two honest line compressions (4) of AxialPairComparablePressure and the original sqrt(x_e y_e) boundary weight per edge. DO NOT take the Hilbert-Schmidt norm of a shape block. Instead, the triangle inequality bounds the operator on the direct sum of the real Hilbert blocks by the nonnegative scalar matrix of their op norms. This matrix is majorized by the rank-one scalar product displayed above, whose norm is the product of the two scalar Euclidean norms. On a dyadic box, the (x_e)^(-1/2) pays precisely the square root number of x_e choices. In the normalized counting average of Δ(x)^2 the edge-gap exponent is 1/2. Each actual four-cycle average is bounded by the product of its four max(M_i,M_{i+1})^(-1/2): separate edges whose dyadic scales differ by ≥4, then for remaining comparable forests integrate leaves; for a full four-cycle use the four deleted-edge spanning paths, giving the integrable leaf exponent (1/2)(4/3)=2/3. The argument allows different comparability components. Taking the square root yields a gain ∏_t max(M_D(t),M_E(t))^(-1/4), and independently its true target counterpart. No cost from supremum over a fixed resonant source is imposed in this rank-one estimate.

Write B_e=max(M_e,N_e). Since scales are ≥1, the product of the two maxima at each cap is ≥ max(B_D,B_E) ≥ sqrt(B_D B_E). Each true colour is incident to exactly two flags. Thus the product of the physical axial savings on source and target is at least ∏_e B_e^(1/4) in the denominator. All losses ∏_e(M_e N_e)^η can be bounded by L^δ after choosing local η small.

## Nonuniform true radial count, paying only the cheapest physical spanning tree

Fix any spanning tree T of the original graph on the fourteen radial colours. Root it at any fixed vertex. Its genuine radial assignment has O(K) possible root dimensions and O(B_e) possibilities for each successive child dimension at the edge e by the actual compact side inequality, independently of the other choices; ignoring additional cycles only enlarges the count. This gives ≤ C K min_T ∏_{e∈T} B_e. The physical product of the fourteen original radial weights is ≤(2K)^14. The graph is edge-transitive under permutations of the four elements combined with subset complementation, which exchanges 1→2 and 2→3 sides. Therefore averaging the log cost of the images of one real spanning tree gives exactly (13/24)Σ_e log B_e. A kernel-checked replay finds 26 incidences per edge in the 48 physical images. It follows that the minimal tree cost is at most ∏_e B_e^(13/24); no unsupported isotropic assumption on the exterior hierarchy is needed.

Summing the actual radial assignments in this shell before any claim about pressure, the block norm from exterior box M to N is consequently

    ≤ C_δ K^(14+1−24) L^δ ∏_e B_e^(13/24−1/4)
    ≤ C_δ K^-9 L^(7+δ)   (K≥128L).                       (1)

There are at most O((1+log K)^48) exterior dyadic boxes with all their dimensions ≤K. Their operator norm sum is bounded by C_δ K^(-2+δ) after rechoosing δ, and summing dyadic K converges, with the corresponding decaying tail from any lower threshold. Unlike merely bounding each fixed incoming column, this is an actual uniform norm estimate on arbitrarily correlated incoming/outgoing colours and tags. No positivity of individual radial-sum terms has been assumed.

Together with AxialPairComparablePressure (6), if all exterior colours are within fixed ratios of L, **all** fourteen radial colours may now be summed without any radial budget restriction: for K≤128L use that result (including mixed and small radials), for larger K sum (1) to get O(L^(-2+δ)). The whole balanced-exterior component is compact by norm approximation with finite true colours/tags. This improves the previously missing balanced regime and entirely removes the large-radial side of the central wedge. The case of hierarchically mixed exterior colours and K not much bigger than their maximum remains open; the old extreme exterior regime still has its independent sufficient bound. No implication of a full original pressure norm or nondegenerate Regge branch follows.

## Verification scope

AllTagRadialExteriorTail.lean checks the original radial graph, a concrete spanning tree and its genuine 48-image uniform orbit-cost certificate, the finite colour-band/gap guards and the radial/exterior exponent ledger. The true crossed magnetic-line integrals, recoupling operator estimates and infinite shell summation are the explicit analytic argument here with the CP17 predecessor, not a full formalization of the infinite-dimensional EPRL theorem.
