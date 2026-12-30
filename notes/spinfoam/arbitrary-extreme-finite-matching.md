[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original EPRL: all eight extreme radial histories at finite high spin, with six bounded middles

Fix the original signed 24-flag transfer and matched equatorial family, with \(d_{h_t}\asymp J\), \(d_j=2j+1\). At the input \(P_{J,K}\) bounds only the 24 ordinary colour dimensions by \(K\le c_0J\); the twelve matched offsets and all source shapes may take every admissible value. Bound the six rank-two middle radial dimensions by \(K\), but do not bound any rank-one/rank-three extreme radial, outgoing colour or outgoing shape. Denote by \(\Phi^{Y\le K,X_{\max}\ge R}_J\) the corresponding partial *amplitude* with at least one extreme of dimension at least \(R\ge2\). On the genuine pressure normalization \(Z_J\asymp J^{48}\),
\[
 \|Z_J\Phi^{Y\le K,X_{\max}\ge R}_JP_{J,K}\|
 \le C (1+K)^{240}(1+\log(2+J+R))^{C_0}R^{-1}.                 \tag{1}
\]
The extreme radii may coincide, be adjacent, share one or several large neighbours, or be arbitrarily far apart. This is a true original finite-spin estimate in the intermediate region as well, not a stationary limiting calculation or a positivity assertion about an individual signed interior history. The high-family constants can be fixed independently of \(J,K,R\).

## Three parallel finite-spin paths at each actual link flag

At a flag \((a,c,b)\), let \(A,B,C\) be respectively the input, output, and matched side; \(D,E\) are its two ordinary sides. There are three paths between \(B\) and \(C\):
* \(BAC\) has spins \(h_t,u\), where the input cap gives \(|h_t-u|=O(K)\), and the whole matched input \(u\) is known when collecting that column.
* \(BDC\) has spins \(n_D,r_a\); the side polygon gives \(|n_D-r_a|=O(K)\).
* \(BEC\) has spins \(n_E,r_b\); similarly \(|n_E-r_b|=O(K)\).

The direct edge \(BC\) is the matched output \(b'\). The three path midpoints \(A,D,E\) are joined to each other by the **two small ordinary inputs** and the **small true middle radial** \(r_c\). No assumption is put on \(b'\). Order the three dimensions on the C ends, \(d_u,d_{r_a},d_{r_b}\), as \(U\ge V\ge W\). Ties do not matter. The incoming matched dimension \(d_u\asymp J\) is the SAME at both flags of this matched side. Denote \(B'=d_{b'}\). The true C polygon implies
\[
 B'\le3U,\qquad |B'-U|\le 2V+O(1),\qquad \max(B',V)\ge U/3 .
\]
For dimensions \(2j+1\), the raw polygon \(j_1\le j_2+j_3+j_4\) actually implies the weaker corresponding dimension inequality without the \(O(1)\) slack. Thus at fixed source and radial tuple there are only \(O(V)\) possible matched output colours. It is important not to use the full output dimension \(U\) as its number of possible labels. The matched physical tag rank at C is at most \(W\) by the ordinary four-leg invariant multiplicity bound.

Root the actual fully integrated finite-spin vertex at the midpoint of the smallest path \(W\). Of the two other midpoints, match one to \(B\), the other to \(C\); this leaves \(B,C\) on opposite groups of the K4 flattening. Supply the fixed normalized tensors at the three path midpoints, keeping the complete operator \(H:\mathcal I_C\to\mathcal I_B\) on genuine intertwiners. Use the proof of full-macro-area-window-operator-bound.md §1 (no magnetic partial transpose). Its matching denominator is the product of the two matching dimensions and the square root of the largest rim dimension at each of the four nonroot sites. At the root there is also the norm of the recoupling blocks \(U_s/\sqrt{d_s}\), and their domains/ranges are orthogonal. On either side of this split one true root leg of scale \(W\) is paired with a leg \(O(K)\). The C-going root leg REALLY has dimension \(W\), so \(d_s\gtrsim W\) if \(W\gg K\); otherwise \(d_s\ge1\). This yields \(\lesssim (1+K)^{1/2}/\sqrt W\) even for the entire normalized root tensor, without picking a special shape. Equivalently for a fixed normalized root the block op estimate is immediate from the recoupling coefficients' squared sum one. The noncompact remainder is restored by the original ten-spherical-function bound, with a sufficiently large fixed logarithmic ball and all finite rank factors absorbed in a negative power of the largest actual dimension.

Every path's B leg is bounded below by its C-end scale divided by \(C(1+K)\), whether or not the path itself is smaller than \(K\). Consequently the two matching dimensions are \(\gtrsim UV/(C(1+K))^2\). The larger rim dimensions at the two path midpoints are at least \(U,V\) up to the same separate loss; at the two central sites they are at least \(\max(B',U),\max(B',V)\), again up to that loss. The product of these four comparability losses costs at most \(C(1+K)^2\) after the square root. Uniformly through all orderings the resulting **original** B--C operator bound is
\[
 \|H\|\le \frac{C(1+K)^5\,L^{C_1}}
 { (UV)^{3/2} W^{1/2}\sqrt{\max(B',U)\max(B',V)}}
 \le \frac{C(1+K)^5\,L^{C_1}}{U^{5/2}V^{3/2}W^{1/2}},
 \qquad L=1+\log(2+J+\max_x d_{r_x}).
\]
The last step uses the actual C polygon, valid even if \(B'\) nearly vanishes when the two largest path spins cancel. The input tensor at A and the fixed ordinary-side vectors at D,E can lie in arbitrary normalized superpositions in their physical tag spaces. The estimate does not hold \(B,C\) tags fixed and then incorrectly count them separately.

## Sew the matched pairs, count the conditional colours, and restore all radial scales

Temporarily fix the 24 normalized **ordinary** side tags, input basis, and complete source/target colours. Each actual matched-side contraction of \(H_1,H_2\) makes the output tensor \(H_1 U_C H_2^{\mathsf T}\) on the two outgoing tag spaces, up to harmless unitaries. Its Hilbert-space vector norm is the Hilbert--Schmidt norm, \(\le\sqrt W\,\|H_1\|\|H_2\|\): one genuine shared rank, not one shape-count penalty per flag. All 12 pairs are disjoint in these remaining tags. The two adjacent flags have the same actual \(d_u,d_{r_a},d_{r_b}\), so the same \(U,V,W\). Orthogonality of **complete** output colours costs at most \(\sqrt V\) per matched edge conditional on input and radii; its matched half-face weights are at most \(C\sqrt{d_u U}\). There are three ordinary outgoing half-face weights per extreme, totaling at most \(C(1+K)^{12}\prod_x d_{r_x}^{3/2}\), since each such colour is \(O(K+d_{r_x})\). At fixed radial tuple every one has \(O(K)\) allowed values; these intervals never need to be replaced by a growing-spin band. Extreme radial dimension and its actual number of independent spin labels cost \(O(D_x^2)\) in a shell \([D_x,2D_x)\). In total the positive single-extreme power from ordinary weights and radial **sums** is \(D_x^{7/2}\). It is distributed evenly over the three real matched sides at \(x\), giving \(D_x^{7/6}\) per endpoint.

Use lowercase \(u_*,v_*,w_*\) for logarithms of \(U,V,W\), \(h=\log_2 d_u\), \(x,z=\log_2 d_{r_a},\log_2 d_{r_b}\). Replacing actual dimensions with dyadic scale endpoints in counts changes constants only. Thus \(u_*+v_*+w_*=h+x+z\). After paying the true ranks, label widths, half-face weights and endpoint radial costs, the inverse exponent left from a matched pair **in addition to the required raw \(4h\)** is
\[
\begin{split}
 M&=5u_*+3v_*+w_*-\tfrac12(h+u_*+v_*+w_*)-\tfrac76(x+z)-4h\\
 &=\tfrac{10}{3}(u_*-h)+\tfrac43 v_*-\tfrac23 w_*
 \ \ge\ \tfrac23\max(x,z)\ \ge\ (x+z)/3.
\end{split}
\]
For the first inequality, \(u_*\ge h,\ w_*\le v_*\); if \(h\) is largest, \(v_*=\max(x,z)\), and otherwise \(v_*\ge h\) and \(u_*=\max(x,z)\). All logs are nonnegative. Each of the **eight** extremes occurs on three true matched sides; summing margins therefore yields at least \(\sum_x\log_2 d_{r_x}\). The twelve high factors give \(J^{-48}\). This covers adjacent equally large extrema without claiming additional suppression from incompatible caps.

The coarse \(K\)-budget can be read off before summation. The 24 cell estimates contribute \(K^{120}\); summing the 24 fixed ordinary side tags at most \(K^{24}\) (each has one small source leg); arbitrary source Hilbert Cauchy \(K^{30}\); ordinary source/target weights \(K^{24}\); 24 ordinary output bands of width \(O(K)\) after orthogonality \(K^{12}\); six bounded middle radials including both weight and spin choices \(K^{12}\). This is no greater than the displayed \((1+K)^{240}\); matched output counts and ranks are already in \(M\). Finally the product \(\prod_x D_x^{-1}\) over the independent eight extreme dyadic variables is geometrically summable even with the common logarithms. If any one is at least \(R\), a union bound gives \(R^{-1}(1+\log(2+J+R))^{C_0}\). All triangle inequalities were on restored vectors or operators, not on the squared signed radial amplitudes. This proves (1).

For \(K=J^\kappa,\ R=J^\lambda\) with \(240\kappa<\lambda\), (1) vanishes on the original pressure scale. Together with the complementary estimate for arbitrary middles with bounded extremes, this excludes both one-family radial escapes from a tightly supported source even in a shrinking relative window \(J^\lambda\ll J\). It does **not** exclude jointly growing middle/extreme histories, or source vectors entirely supported at large exterior spins. It does not determine the unrestricted Perron normalization.

**Verification scope:** Lean certifies the actual flag/edge incidence, polygon interval arithmetic, local exponent and paired full physical ledger. The integrated Lorentzian operator bound, Hilbert-space sewing, and dyadic norm sums are analytic.
