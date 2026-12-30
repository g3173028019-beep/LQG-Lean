[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact finite-high-spin exclusion for arbitrarily many simultaneously growing middle stars

Use the **original** standard 24-flag EPRL coefficient in the reflected matched-h sector, fixed finite real \(\gamma\), \(d_{h_t}\asymp J\). On the input let \(P_{J,K}\) cut only the 24 ordinary dimensions to \(K\le c_0J\); all twelve naturally allowed matched offsets and all input shapes are included. In the original radial sum suppose the eight rank-one/rank-three **extreme** radial dimensions are at most \(K\). Do **not** put any upper bound on any of the six rank-two **middle** radials. Let \(\Phi^{X\le K,\ Y_{\max}\ge R}_J\) be the genuine partial signed amplitude with at least one middle radial dimension at least \(R\), \(R\ge C_0K\). No constraint is imposed on the output spins or shapes. Then
\[
 \|Z_J\Phi^{X\le K,\ Y_{\max}\ge R}_J P_{J,K}\|
       \le C_\gamma(1+K)^{424} R^{-6}.                    \tag{1}
\]
All six competing hierarchies may be arbitrarily different, and \(R/J\) may approach zero, a nonzero constant, or infinity. This controls not just the far supermacroscopic tail but also the original finite-high-spin **intermediate** range \(J^\lambda\ll R\lesssim J\). The 424 is deliberately conservative. It is a bound on the norm of the summed specified radial contribution, not a probability on signed interior histories.

## 1. The outgoing cap, not the matched side, is the correct local root

At the actual flag \((a,c,b)\) label true cap sites by \(A\) (input), \(B\) (output), its matched side by \(C\), and ordinary sides by \(D,E\). The integrated K5 vertex has two physical triangles **sharing \(B\)**:
* \(ABC\): \(AB=h_t,\ AC=u,\ BC=v\). The input cap polygon gives \(|u-h_t|=O(K)\). The matched-side C polygon has other two spins \(r_a,r_b=O(K)\), so \(|u-v|=O(K)\) regardless of every middle radius. All three dimensions are comparable to \(J\).
* \(BDE\): \(DE=r_c,\ BD=n_D,\ BE=n_E\). The genuine D,E side polygons give \(|d_{n_D}-d_{r_c}|\le C K\) and \(|d_{n_E}-d_{r_c}|\le C K\), because the incoming ordinary and the corresponding extreme radial are both small. Thus if \(d_{r_c}\ge C_0K\) all three dimensions are comparable to \(d_{r_c}\).
* The four connecting wedges \(AD,AE,CD,CE\) are precisely the two ordinary input legs and the two small extreme radial legs. They are all \(O(K)\), **without bounding the two output legs or any middle**.

Take \(B\) as the noncompact root. This is the same exact integrated opposite two-triangle rectangular Haar estimate as in unpinned-subpower-original-pressure, now with its outer triangle sites relabelled. The true four-valent tensor at B is left as the **entire vector** in its physically normalized output tag space; one does not pay its rank even when \(r_c\asymp J\). For fixed normalized A,C,D,E tags, the two real rectangle trace/op bounds for the ABC and BDE triangle loops, joint normalized Haar projection at B, and restoration of the four true crossing-ray integrals give
\[
 \|V_t\|_{\mathcal I_B}\le C_\gamma (1+K)^{12}J^{-5/2}
       \begin{cases}
         d_{r_c}^{-5/2}, & d_{r_c}\ge C_0K,\\
         1, & d_{r_c}< C_0K .
       \end{cases}
\]
For the second case one simply uses the true minimum dimension of BDE at least one, as permitted by that bound; if one of its dimensions vanishes as a spin, its dimension is still one. The proof uses the actual two high-pair one-leg marginals at A,C and D,E, the genuine rectangular root matrices and the \(K^{12}\) magnetic expansion on the four small crossings. It costs no derivative-dependent factor in \(J\) or \(r_c\), and all noncompact normals are restored. Rerooting here is plain invariance of the original fully integrated finite-spin vertex, not an extrapolation of a high-spin stationary geodesic to growing labels.

## 2. All shapes, all output colours, all six unbounded radials

Fix a unit source basis vector, a genuine radial tuple and a possible complete outgoing colour tuple. Temporarily fix the normalized side intertwiners on all 36 sides (then sum them); the outgoing shape vector is the direct tensor product of the 24 actual B-root vectors up to the original unitary orientation/duality phases. There are at most \(C(1+K)^{24}\) ordinary-side tag choices because any such tag space is no larger than its prepared small incoming leg. There are at most \(C(1+K)^{12}\) matched-side tag choices since its two extreme legs are small. This summation therefore costs at most \(C(1+K)^{36}\). There is **no** additional outgoing shape count. Local factors give \(K^{288}J^{-60}\) times \(R_c^{-10}\) per actual large *middle*, since each of its four true flags contributes \(R_c^{-5/2}\).

Now sum the actual physical normalized faces and colour labels (write \(K\) for \(1+K\) in these coarse powers). All matched weights cost \(C J^{12}\). Ordinary input square-root dimensions cost \(K^{12}\). Four distinct output ordinary weights meet each middle; at a small one they cost \(O(K^2)\), at a large one \(O(R_c^2)\). Thus a safe total ordinary weight upper is \(C K^{24}\prod_{c:\,{\rm large}}R_c^2\). At fixed complete radial tuple and input, every ordinary outgoing spin lies in an interval of \(O(K)\) possibilities about its own actual middle radial, and every matched output has \(O(K)\) choices about its actual matched input. Orthogonality of different *complete* output colours yields only \(O(K^{18})\) for all 36; this control is uniform when every middle grows. The full initial low-spin space has at most \(O(K^{60})\) basis vectors (24 ordinary labels, 12 offsets, 24 tags); initial Hilbert Cauchy adds \(K^{30}\) for arbitrary entangled input.

Sum the original radial amplitudes by the triangle inequality on the already restored physical output vectors. The eight bounded extremes including their face weights cost \(K^{16}\). All small middles together cost at most \(K^{12}\); each large dyadic middle shell additionally costs \(O(R_c^2)\) for its actual dimension *and* spin choices. Its four outgoing half-face dimensions were already accounted for. In total the raw bound for a box with large middles \(c\) is
\[
 C_\gamma K^{288+36+24+18+30+16+12}\,J^{-48}
                    \prod_{c:\,{\rm large}} R_c^{-6}.
\]
The identities \(Z_J\asymp J^{48}\) and \(288+36+24+18+30+16+12=424\) give (1) upon summing the genuine six independent dyadic tails. Requiring at least one scale \(\gtrsim R\) leaves \(O(R^{-6})\), since the sum of the other nonnegative dyadic factors is uniformly finite; the number of subsets of six middles is fixed. No positivity of signed radial amplitudes or fictitious orthogonality of different radii was used.

For \(K=J^\kappa,\ R=J^\lambda\) with \(424\kappa<6\lambda\), (1) is \(o(1)\) on the matching pressure scale. Small input alone does not imply the eight extreme radial histories satisfy this cap. The conclusion is instead that a competing original intermediate contribution must involve an extreme radial escaping this regime; it cannot arise solely by pushing any number of rank-two middle radials out of the low sector. This is compatible with, and distinct from, bounds in which **all fourteen** radials were capped. Large extremes, their correlated output charges, and unrestricted full pressure are not settled.

**Verification scope.** Lean checks the true middle/flag incidences, signed polygon-width arithmetic and physical face/label exponents. The integrated two-triangle estimate and finite/infinite output/radial norm sums are analytic.
