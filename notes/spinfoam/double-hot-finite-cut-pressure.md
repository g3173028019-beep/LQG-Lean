[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original finite-J pressure: matched double-hot radial channels and the exact 8-extreme cut

This continues one-hot-end-mixed-radial.md on the actual signed, uncut Lorentzian transfer with \(d_{h_t}\asymp J,\ Z_J\asymp J^{48}\); the source includes all natural matched offsets and all shapes, restricted only by the ordinary colour cap \(K\le c_0J\). No outgoing cutoff. All six middle radii are arbitrary. Let \(H\) be the subset of the eight true extreme radii with dimension above \(C_0(1+K)\). Define the following physically explicit masks to be accepted: **every** set of at most three hot extrema, and every four-hot-extreme set **except** the supports of a three-edge matched star or a matched four-cycle (one of the six middle squares). Then, on the genuinely summed accepted part with at least one of the fourteen radial dimensions at least \(R\),
\[
 \|Z_J\Phi_J^{\rm accepted,\ max\ge R}P_{J,K}\|
   \le C(1+K)^{500}(1+\log(2+J+R))^{C_1}R^{-1/400}.          \tag{1}
\]
In particular arbitrarily many hot middle stars can intersect an actual double-hot matched pair, or a three-extreme matched chain, without a competing finite-J correction. At exactly four hot extremes 56/70 physical supports are included. Neither the other 14 four-extreme supports nor arbitrary five-or-more extreme configurations are claimed here. This is a norm bound on the specified termwise accumulated original amplitude, not on the probability of a signed history.

## Pair estimate now includes a genuine large C intertwiner

At a matched side take \(X\ge Z\) the dimensions of its two extreme endpoints (if cold replace a cold log by zero with its size charged to the explicit \(K\) budget). Let \(H_0=d_u\asymp J\) be its matched input and \(B'=d_b\) its matched output. Use the opposite matching \(AB,CD\) in **both** adjacent flags, where D is along \(X\), E along \(Z\), rooting at E. Equation (2) of one-hot-end-mixed-radial.md continues to hold for arbitrary \(Z\): its only small root spoke is the incoming ordinary \(EA\), not \(EC=Z\). The two ordinary outgoing dimensions at the flags are \(D_i,E_i\), \(i=1,2\), all arbitrary. The actual C rank is at most \(\min(H_0,B',X,Z)\) by four-leg multiplicity. Sew at the C tag before taking the Hilbert--Schmidt norm, at cost at most the square root of that rank. At a fixed radial tuple/source, the dyadic matched-colour count is \(O(\min(B',V))\), where \(V\) is the second largest of \(H_0,X,Z\); this follows by subtracting the largest spin in the physical C polygon in both directions.

After both true K4 estimates, matched half-faces, conditional colour count, and shared tag rank, the extra scalar factor on top of \(H_0^{-4}X^{-2}(D_1D_2E_1E_2)^{-1/2}\) is at most
\[
 C\,\frac{H_0}{\max(H_0,B')}
 \sqrt{H_0/B'}\sqrt{\min(B',V)}\sqrt{\min(H_0,B',Z)} \le C\sqrt{X Z}.
\]
Indeed the last root is at most \(\sqrt Z\). If \(X\gtrsim H_0\), the first factors are at most \(\sqrt{H_0}\lesssim\sqrt X\). If \(X\ll H_0\), then \(V=X,\ B'\asymp H_0\) by the same polygon, giving \(\lesssim\sqrt X\) directly. Thus the local pair pays \(X^{-3/2}Z^{1/2}\); unlike a matrix-element argument this includes the possibly large physical C intertwiner. In logarithmic units \(x=\log_2 X,z=\log_2 Z\) its exponent equals \(-\frac12(x+z)-|x-z|\). For a side with at least one cold extreme take its cold logarithm as zero; the omitted \(Z^{1/2}\lesssim K^{1/2}\) is a harmless cold budget, or sum that cold C tag in the coarser existing budget. With both endpoints cold use the original B-root two-triangle bound instead.

## All middle stars, including squares with four hot neighbours

At a large middle \(Y\) let \(p,q\in\{0,1,2\}\) be its number of hot singleton/triple neighbours, \(k=p+q\). Exactly \(pq\) flags have two hot extreme endpoints, \(2k-pq\) have at least one, \(4-2k+pq\) have neither. In the \(2k-pq\) paired-K4 flags each ordinary leg gives its true inverse square-root. There are \(2k-2pq\) occurrences of such factors on *cold*-extreme ordinary legs; they have dimension \(\asymp Y\). A hot-extreme ordinary leg occurs in two flags in every case and its half-face plus conditional \(\ell^2\) label sum give the same \(\alpha(X,Y)=\min(1,\sqrt{X/Y})\) up to logarithms as in the one-hot proof. The \(4-k\) cold ordinary half-face weights cost \(Y^{(4-k)/2}\), and the independent middle radius costs \(Y^2\). The entirely cold-extreme flags contribute \(Y^{-(5/2)(4-2k+pq)}\). Thus this actual star's total residual is
\[
 Y^{g(p,q)}\prod_{x\sim y,\ x\ {\rm hot}}\alpha(X,Y),\qquad
 g=-6+\tfrac72(p+q)-\tfrac32pq .
\]
For all nine possibilities, either \(g\le0\) (so this is at most one) or \(g=k/2\). In the latter case the star costs at most \(\prod_{x\sim y,\ x\ {\rm hot}}\sqrt X\). Write \(m_v(H)\) for the number of its three adjacent middle squares with \(g>0\), depending only on the *actual* hot support \(H\). No assumption of common radius or equal chemical/area offsets has been used.

Each extreme has precisely three matched sides. After those pair factors and the \(X^2\) independent extreme spin count and face weight, the log exponent of a full radial box is at most
\[
 F_H(\boldsymbol x)
  =\tfrac12 \sum_{v\in H}(1+m_v(H))x_v
       -\sum_{(v,w)\ {\rm matched}} |x_v-x_w| ,
 \qquad x_v=0\quad(v\notin H).
\]
All 24 ordinary outgoing shape factors and all 12 matched ranks have already been restored, not multiplied a second time. The common scale \(J^{-48}\) has been extracted.

## Exact physical cut, not a test at a few equal-spin shell profiles

Use \(S_t=\{v:x_v\ge t\}\), \(t>0\). The last sum is \(\int |\partial S_t|\,dt\) over the 12 original matched sides, whereas the first sum is likewise the integral of the actual vertex weight. For each accepted \(H\), and **every** \(S\subseteq H\), the Lean finite certificate verifies
\[
 4|\partial S|\ \ge\ 3|S|+2\sum_{y:\ g_y(H)>0}|N(y)\cap S| .
\]
Consequently \(F_H\le-\frac14\sum_{v\in H} x_v\) uniformly over all different, potentially crossing radial hierarchies. The certificate identifies the matched graph with the 8-vertex cube/crown, and the six middle squares and eight three-edge stars with the *physical* incidences before checking any cut. It uses the four singletons followed by their four missing-bit triples, computes each true matched edge and middle square in those coordinates, and checks every admitted subset, not a floating-point optimizer. There are 149 accepted subsets including the empty one: 1+8+28+56 through cardinality three and 56 at cardinality four. The rejected four-sets are exactly eight actual stars and six actual square supports; the theorem makes no claim that a rejected set grows or carries a new eigenvector.

Restore the six middle towers as in the preceding one-hot argument. For \(Y_*=\max Y\le X_*^{100}\) at most \(O((1+\log X_*)^6)\) independent middle shell choices remain, with \(X_*=\max(2,1+K,\max X)\). A radial cutoff \(R\) implies \(X_*\gtrsim R^{1/100}\); the \(\prod X^{-1/4}\) tail gives \(R^{-1/400}\), absorbing a fixed \(K\)-power in the all-cold case. In the opposite region all extremes are bounded above by a fixed multiple of \(Y_*^{1/100}\). The previously established **termwise** B-root summation, with source small and all possible extreme sums included, gives \(Y_*^{-6+484/100}\) per dyadic largest-middle scale independently of support, summable faster than (1). The same conservative \(K^{500}\) budget as in the mixed one-hot result suffices: active pairs with a cold end can charge that end only once via its C-rank, within the previous matched-tag budget; both-hot ranks are paid in \(F_H\) itself. This proves (1).

**Verification scope:** the genuine finite incidence, all accepted cuts and scale arithmetic are Lean kernel statements. The integrated operator estimates, input/output Hilbert-space summation, coarea and dyadic tails are analytic. The dense matched/middle coupled sector and unrestricted leading eigenvalues remain open.
