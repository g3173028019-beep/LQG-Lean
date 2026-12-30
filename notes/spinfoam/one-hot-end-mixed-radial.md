[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A genuine joint finite-J radial sector: all six middles and a whole independent set of arbitrarily large extreme radii

Use the ordinary unmodified, signed EPRL 24-flag transfer in the previously specified matched equator, \(d_{h_t}\asymp J\), \(Z_J\asymp J^{48}\). Let \(P_{J,K}\) be the **full input** with all 24 ordinary boundary dimensions at most \(K\le c_0J\), all admissible matched offsets and source tags, and impose no condition on any outgoing colour or tag. Call an extreme radius hot if \(d_{r_x}>C_0(1+K)\). Within the genuine radial sum assume only that **no physical matched side joins two hot extreme endpoints**. Any or all of the six middles can grow, and can be incident to many hot extremes. In particular all four singleton extreme radii and all six middle radii can grow simultaneously through, or far beyond, \(J\), holding only the rank-three extreme radii bounded. Write \(\Phi^{\rm oneHot,\ max\ge R}_J\) for this actual partial amplitude with at least one of its fourteen radial dimensions at least \(R\). Then, uniformly in these potentially different scales,
\[
 \|Z_J\Phi^{\rm oneHot,\ max\ge R}_J P_{J,K}\|
 \le C(1+K)^{500} (1+\log(2+J+R))^{C_0'}R^{-1/100}.       \tag{1}
\]
The deliberately weak tail exponent avoids any hierarchy restrictions. For example \(K=J^\kappa,\ R=J^\lambda\) with \(500\kappa<\lambda/100\) makes the selected genuine finite-high-spin joint tail negligible; for a fixed tight source there is no \(K\)-power penalty in the exponent. This is not the entire original transfer norm and does not sum a radial probability measure.

## 1. Pair the two actual operators *before* charging their common matched output colour

At each flag use \(A,B,C\) for input, output, matched side, and \(D,E\) for ordinary sides. Suppress constants of the fixed equatorial family. On a matched side with exactly one hot extreme \(X=d_{r_x}\), both its flags have \(D\) chosen along that extreme and \(E\) along the cold extreme \(z\). They share \(H=d_u\asymp J\) on their matched input, and \(B'=d_b\) on their matched output. In either flag write \(D_i=d_{n_{xy_i}}\) and \(E_i=d_{n_{zy_i}}\) for the two ordinary outputs, where \(y_i\) is its middle. The physical D polygon contains \(D_i,X,d_{r_{y_i}},d_m\le K\) (the last inequality refers only to \(d_m\)); the E polygon contains \(E_i,d_{r_z},d_{r_{y_i}},d_{m'}\), with both \(d_{r_z},d_{m'}=O(K)\). In particular \(E_i\asymp d_{r_{y_i}}\) when the middle is sufficiently above \(K\).

In the exact integrated finite-spin K5 bound root at E and choose the two opposite K4 matching edges \(AB\asymp H,\ CD=X\). The four rim maxima at \(A,B,C,D\) are bounded below respectively by \(H,\max(B',D_i),\max(H,B'),D_i\). The true root recouples the spokes \(EA,EB\) to one another and \(EC,ED\) to one another. Since \(EA\) is a small **incoming** leg and \(EB\) has dimension \(E_i\), all its allowed block dimensions are \(\gtrsim E_i/(1+K)\). The normalized root recoupling therefore supplies a true additional \((1+K)^{1/2}/\sqrt{E_i}\), including superpositions. The fully restored 2|3 integrated flattening of full-macro-area-window-operator-bound.md §1, with normalized A,D,E fixed, leaves C and B on opposite sides and gives
\[
 \|H_i:\mathcal I_C\longrightarrow\mathcal I_{B_i}\|
 \le {C(1+K)^{1/2}L^{C_1}\over H^2 X}
 \left({H\over\max(H,B')}\right)^{1/2}
 [D_i E_i \max(B',D_i)]^{-1/2},                             \tag{2}
\]
where \(L=1+\log(2+J+\max d_r)\). No normal remains cut off; the same integrated-tail argument as in the full macro bound absorbs finite ranks using a fixed logarithmic ball. The common matched-side rank \(\dim\mathcal I_C\le d_{r_z}=O(K)\). Sewing the two operators into the actual output vector costs at most its square root by Hilbert--Schmidt contraction (even summing all fixed C tags costs \(O(K)\)).

For fixed input/radii the real C polygon implies \(H\lesssim\max(B',X)\) and \(B'\le C(H+X)\). In a dyadic \(B'\)-shell the actual number of allowed labels is \(\lesssim\min(B',H,X)\): either of \(|b-u|\lesssim X,\ |b-r_x|\lesssim H\), up to the bounded fourth leg, narrows the interval. Multiply the product (2) by the true matched half-faces \(\sqrt{HB'}\) and the square root of this **conditional** count. Relative to the required \(H^{-4}\), the common rim/colour factor obeys
\[
 \frac{H}{\max(H,B')}\,
 \frac{\sqrt{HB'}\sqrt{\min(B',H,X)}}{
           \sqrt{\max(B',D_1)\max(B',D_2)}} \le C\sqrt X .
\]
Indeed it is always \(\le\sqrt H\) since the denominator is at least \(B'\). If \(X\ll H\), the C polygon and the cold fourth leg instead give \(B'\gtrsim H\), so it is \(\le C\sqrt X\) there too. Consequently the **whole true paired contribution** including matched output width, ignoring fixed powers of \(K,L\), is bounded by
\[
 H^{-4} X^{-3/2}(D_1D_2 E_1 E_2)^{-1/2}.                 \tag{3}
\]
Dyadic matched-output summation costs only \(L^{O(1)}\); do not count the entire \(B'\) carrier as a new independent label. Mixed dynamical cancellations in which \(B'\) or \(D_i\) becomes microscopic are covered by (2)--(3).

For any matched side with **no** hot extreme, use the actual independent B-root two-triangle bound of arbitrary-middle-finite-matching.md on its two flags: \(C K^{12}H^{-5/2}\) each and an additional \(d_{r_y}^{-5/2}\) per flag whose middle is sufficiently above \(K\). The shared C tag and the matched outgoing band cost only fixed powers of \(K\); the matched half-faces restore \(O(H)\), hence exactly the required \(H^{-4}\) per pair. The B-root bound is for the entire output vector, so there is no large outgoing shape multiplicity.

## 2. Actual joint ordinary-spin sums and the true square-star incidence

A hot ordinary edge \(xy\), between hot extreme \(x\) and any middle \(y\), is the same physical ordinary colour in exactly two flags. Both flags contribute \(D^{-1/2}\) in (3). With the half face \(\sqrt D\) this leaves amplitude \(D^{-1/2}\), hence the squared sum over its true outgoing colours is at most a harmonic sum \(O(L)\), even when \(X\simeq Y=d_{r_y}\) and \(D\) can be as small as one. If \(Y\gg X\), the polygon gives \(D\asymp Y\) with only \(O(X)\) choices; the norm factor then improves to \(O(\sqrt{X/Y})\). Up to \(L^{1/2}\) this gives
\(\alpha(X,Y)=\min(1,\sqrt{X/Y})\) for every hot ordinary edge. Other ordinary colours at cold extremes lie within \(O(K)\) of \(Y\), providing a half-face \(O(\sqrt Y)\) if \(Y\) is large; their fixed-width bands cost only \(K\). These are conditional finite-colour bounds on complete orthogonal output sectors, not putative independent amplitudes at different radial histories.

At a given middle exactly two singleton and two rank-three extrema are adjacent. Every singleton there is joined by a **real matched side** to each rank-three neighbour. Therefore the no-double-hot assumption permits \(k=0,1,2\) hot neighbours, all on one side of this rectangle, even if other middles select different types. Exactly \(2k\) of its four flags contain a hot extreme, never two. A large middle \(Y\) pays \(Y^2\) for its true radial labels and weights; its \(4-k\) cold ordinary legs cost \(Y^{(4-k)/2}\); the E factors in (3) on its \(2k\) hot flags yield \(Y^{-k}\); its remaining \(4-2k\) actual flags yield \(Y^{-(5/2)(4-2k)}\). Its total residual is
\[
 Y^{-6+7k/2}\prod_{x\sim y,\ x\ {\rm hot}}\alpha(X,Y).
\]
For \(k=0,1\) it is uniformly bounded by one. For \(k=2\) it is bounded by \(\sqrt{X_1 X_2}\), since
\(Y\min(1,\sqrt{X_1/Y})\min(1,\sqrt{X_2/Y})\le\sqrt{X_1X_2}\).
This step handles *arbitrarily inequivalent scales*; it is false to charge simply one unmitigated middle power. Treat middles \(O(K)\) by fixed \(K\)-powers.

Each hot \(X\) occurs in exactly three disjoint physical matched pairs, giving \(X^{-9/2}\). Its independent radial weight and count cost \(X^2\); at most three middle neighbours can charge it \(X^{1/2}\) each. Thus even after all genuine middle and extreme incidences, a fixed dyadic radial box has bound \(C K^{P}L^{C_2}\prod_{\rm hot\ x}X^{-1}\), normalized by \(Z_J\). A sufficient coarse \(P<500\) allows 288 for local rectangle/crossing estimates, 24 ordinary side tags, 30 for arbitrary input, 12 for ordinary input half-faces, 12+12 for cold ordinary output weights/bands, 12 for matched tags, 6 for cold matched output bands, and 28 for all small radial weights/counts. Constants absorb a finite choice of hot subsets. Restoring the same complete output labels by Hilbert-space orthogonality and the original signed radial sums by norm inequalities uses no fictitious orthogonality of different radial histories.

## 3. Summability of the remaining unrestricted middle towers

Let \(X_*=\max(2,1+K,\max_{\rm extreme} d_{r_x})\), \(Y_*=\max_{\rm middle}d_{r_y}\). For \(Y_*\le X_*^{100}\), the six middle dyadic variables incur only \(O((1+\log X_*)^6)\) total choices. The eight factors \(\prod_{\rm hot} X^{-1}\) are summable. A radial cutoff at \(R\) implies \(X_*\gtrsim R^{1/100}\); if instead \(K\) is responsible for that inequality, absorb the extra factor \(1+K\) into the coarse budget. This gives (1) on the first region.

For \(Y_*>X_*^{100}\), the B-root two-triangle tail is uniformly \(C X_*^{484}Y_*^{-6}\) **before** any restrictions of the present radial subset. More explicitly this is a termwise norm majorant and can be reused on the subset, not an inequality between norms of arbitrary signed subsums. If \(X_*\ll J\), this is the previous arbitrary-middle estimate with its extreme/input bound enlarged to \(X_*\) (424 powers suffice). If \(X_*\gtrsim J\), all three first triangle dimensions are at most \(C X_*\); retain only its trivial inverse-dimension bound \(1\), keep the true \(Y^{-5/2}\) from each flag with \(Y\gg X_*\). The same explicit budget is \(288+30+36+24+12+18+16+12+48=484\): these are crossing estimates, source space, side tags, ordinary weights, matched weights, conditional target bands, bounded extremes, small middles, and \(Z_J\le C X_*^{48}\). Large middle weights/counts and their four output half-faces have already been paid to leave \(Y^{-6}\) per large middle. To see directly that no number-of-shell factor was lost, on a dyadic \(Y_*\in[M,2M)\) enlarge **every** extreme cap to \(C M^{1/100}\). The preceding positive majorant, including all its radial sums, gives \(C M^{-6+484/100}\); sum the geometric shells \(M\gtrsim R\). This proves the claimed full uniform (1).

Any competing original large-radial pressure from a tight source that is not already covered must contain **a matched C-side whose two actual extreme endpoints are both large**. Arbitrarily many hot middle stars and arbitrarily many hot extrema of a single parity, even adjacent and at comparable nonperturbative scale \(J\), are not enough. The separate arbitrary-extreme result also excludes keeping all middles tight. Joint branches with a double-hot matched side and large middles, or states already concentrated far from the tight source, are not settled.

**Verification scope:** Lean checks the actual square-star/matched incidence, matched-band inequality, two-neighbour gain and all shell exponents. The integrated K5 bounds, physical Hilbert--Schmidt sewing and infinite dyadic estimates are analytic.
