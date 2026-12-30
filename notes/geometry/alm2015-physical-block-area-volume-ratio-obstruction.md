[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact Wilson and positive volume do not guarantee compact block geometry: actual high-spin ALM physical area/volume obstruction

This is a distinct geometric test of the exact Wilson, uniform positive-volume-probability physical states in alm2015-perfect-wilson-typical-volume-probability.md. All operators and states retain the original nonsymmetric 2015 ALM vacuum C, [arXiv:1506.00299v1](https://arxiv.org/html/1506.00299v1), the actual fixed old spins k,k,1/2,1/2 and fundamental special loops. No new scalar constraint, candidate geometry operator, or matter rods are introduced. We show that the previously constructed high constituent-spin repair solves the selected Wilson and volume-probability conditions but **cannot preserve bounded, nondegenerate volume-to-area ratios on a specified connected internal region with real high-spin boundary punctures**, even if the common Planck area unit is rescaled. This identifies a concrete compact-geometry condition still missing from the repair, rather than inferring failure of all physical refinements.

## 1. Actual nested area readouts of the rigid eight-star inserted graph

Use the identical previously verified rigid 10→18 core, old external path replaced by 0--10--16--13--2, with the new actual high-spin internal cycle
    10--14--16--12--17--13--11--15--10 .
The eight inserted vertices each have two ordinary incident spin-k edges, exactly the cycle edges, and two ordinary fundamental edges. Choose the connected four-vertex subregion B={10,14,16,12}, consisting of four consecutive vertices on the actual high-spin cycle. The enclosing region U contains all eight added vertices. The genuine directed graph cuts (each edge counted from its unique interior endpoint) are
    high(B) = {(10,15),(12,17)},
    low(B)  = {(10,0),(14,15),(14,17),(16,13),(12,11),(12,15)},
    high(U) = empty,
    low(U)  = {(10,0),(13,2)}.
All of these punctures are actual original graph-edge assignments. The Lean leaf ALM2015PhysicalBlockShapeBound verifies these exact adjacency/color lists, not only a guessed count.

In a smooth spatial embedding, take a sufficiently small regular neighborhood of the vertices and connecting internal edges of either selected block, with the locally assigned special loops entirely inside the relevant vertex neighborhoods. The core is finite and distinct old edges can be separated except at endpoints; one can place the boundaries crossing each indicated cut edge transversely once and no other edge, by using regular tubular neighborhoods. This construction is available separately for every finite graph history at any finite k, and yields a connected B region since the indicated high edges form a path. The graph-relative boundary labels are transported with the graph representative under vertex averaging; the rigid core identifies the selected vertices independently of any arbitrary numerical coordinate choices. We use the actual AL area readouts for these relative cuts on the fixed-color sector. No claim that arbitrary coordinate surfaces are full Dirac observables is needed. In particular, the diagonal area eigenvalues below induce unambiguous physical compressed observables on the exact selected graph-orbit physical sector, because they act as constants on it.

Write a>0 for the usual area unit (fixed nonzero Immirzi absolute value and Planck-area factor), so the ordinary transverse area contribution of spin j is a sqrt[j(j+1)]. With K=k(k+1),
    Area(∂B)=a(2 sqrt(K)+3 sqrt(3)),
    Area(∂U)=a sqrt(3).
These are *sharp*, history-independent area spectral outcomes throughout the relevant physical top subspaces, including every exact physically normalized phi_k from the preceding proof. Every special loop lies inside its chosen star neighborhood and gives no extra boundary puncture. The ratio is exactly
    Area(∂B)/Area(∂U)=3+2 sqrt(K)/sqrt(3) → ∞ .
A genuine connected interior cut therefore displays diverging area even while the selected ordinary old external cut area is exactly preserved and the closed-path Wilson compression is unchanged.

## 2. State-independent genuine AL volume-to-area ratio bound

At each new star the actual loop-only aggregate spins equal k, the two old single-edge spins equal k, and the bare old pair is a singlet. The exact source AL spectrum is
    V_j=nu [4 j(j+1)]^(1/4), j=0,...,n=2k,
where nu=c*a^(3/2) for a fixed positive source normalization c (both genuine area and volume carry the same Planck scale). This volume spectral result does not assume a semiclassical coherent-state interpretation. It also holds for the permitted superpositions of physical loop histories. In any N-star subregion of the chosen spin sector, every allowed positive joint spectral value of its actual total AL volume V_R satisfies
    V_R ≤ N nu [4 n(n+1)]^(1/4).
There is no need for uncorrelated states for this upper bound; each local commuting volume is positive and obeys its spectral bound.

Suppose the boundary of R intersects H≥1 genuine high-spin old edges once, in addition to any number of low-spin edges, and avoids special-loop arcs. Then its actual area A_R ≥ a H sqrt[n(n+2)/4]. For every volume measurement outcome,
    V_R^4/A_R^6
      ≤ (nu/a^(3/2))^4
        (N^4/H^6) 256(n+1)/(n²(n+2)^3)
      ≤ 256 c^4 N^4/(H^6 n^4).
The last elementary inequality uses n²(n+1)≤(n+2)^3; its denominator-free arbitrary integer form and the exact local volume fourth-power bound are Lean-checked. Therefore
    V_R/A_R^(3/2) ≤ 4 c N/(n H^(3/2)).
This is a uniform operator spectral estimate for the genuine volume relative to the genuine area, not a mean-field ratio. On the exact connected B block N=4,H=2 it tends to zero as O(1/k) for **all** physical solutions in these selected spin sectors. That includes the earlier perfectly transmitting states whose actual local nonzero-volume probabilities are bounded below. Those positive probabilities do not resolve the geometric aspect-ratio obstruction.

The conclusion is scale independent. If the physical old exterior area A_U is maintained at a fixed nonzero size, the area unit a stays bounded away from zero (indeed fixed when A_U is fixed), so A_B diverges. If instead we rescale a=Theta(1/k) to keep the actual high-crossing boundary A_B finite and nonzero, then A_U→0, and V_B is at most O(k^-1) in physical units; even V_U for all eight inserted stars tends to zero by the same local spectrum. There is no common scale choice giving a finite nonzero area for both these actual cuts and a finite nonzero compact B volume. The dimensionless ratio version also rules out keeping A_B bounded while V_B remains fixed nonzero, regardless of how one treats the exterior area.

## 3. Large independent-block concentration does not remove a high-edge boundary obstruction

The preceding product physical construction gave a positive fraction of nonzero-volume stars with probability tending to one and total volume concentration for independent star count N≫sqrt(k). The present upper bound is compatible with those results, but limits the geometric interpretation. Whenever a sequence of genuine selected high-spin blocks has a designated boundary with H≥b N^(2/3) high punctures, for fixed b>0, we obtain uniformly
    V_R/A_R^(3/2) ≤ 4 c/(b^(3/2)n) → 0 .
The geometric cut-scaling condition is an explicit added hypothesis, not an alleged property of all graph embeddings. It means that even increasing the number of physical factors fast enough for volume concentration does not produce a bounded-aspect compact 3D block for this boundary family. If one tries to hold the actual boundary area at fixed physical size, the total physical volume must collapse. This remains true for entangled star states in the same fixed-color sector, since the bound is spectral. The exact ordinary count inequality N²≤s H³ implies its squared version as required by the fourth-power estimate in the Lean leaf.

More generally if a designated low-puncture-only coarse surface has L>0 fundamental crossings and another surface has H>0 high crossings, then
    A_high/A_low ≥ (2 sqrt(K)/sqrt(3)) H/L .
Keeping both areas comparable at a common scale requires H/L=O(1/k). In particular equal-order cut counts with unbounded k cannot jointly represent two comparable-size smooth geometric surfaces. This is a necessary condition for any putative fixed-size physical metric interpretation of these states, independent of their volume means, probability distribution, or exact Wilson matrix elements.

There is an important escape not excluded by this proof: a coarse block may enclose every high-spin cycle, as U itself does, leaving H=0 for its external boundary. Then the high-edge bound does not apply to that boundary. Nor is a volume/area lower ratio a requirement for every arbitrarily corrugated or thin physical region; the restriction matters when the specified blocks and cuts are intended to represent compact comparable-aspect macroscopic geometry. A more general successful refinement could coarse-grain the large internal area into hidden degrees of freedom, change how the high colors are distributed, or preserve a broader collection of genuine metric observables by constructing different physical states. The present Wilson isometry alone has not established such a dictionary.

## 4. Verification and scope

The exact finite graph cuts, arbitrary n area color ratio numerator, AL volume spectral fourth-power bound, and fourth-power scale-independent inequality are checked in LQG/Geometry/ALM2015PhysicalBlockShapeBound.lean. All volumes and areas are original quantum-geometric operators on the actual selected source physical state sectors. Graph-relative surface realization and the real positive spectral/scale argument are analytical. No theorem of arbitrary diffeomorphism-invariant metric reconstruction, full ALM physical Hilbert positivity, curvature evolution, or failure of LQG as a whole is claimed.

This isolates a meaningful remaining gap of the original high-spin repair: exact physical constraint, positive norm, genuine volume probability, and exact closed Wilson transmission can coexist, but fixed-size nondegenerate compact metric-area fidelity on cuts through the true high-spin interior cannot yet coexist in the same sector.
