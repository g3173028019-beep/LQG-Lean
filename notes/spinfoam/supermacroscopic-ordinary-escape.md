[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Full original Hilbert-norm exclusion of co-comparable supermacroscopic ordinary output

For the actual growing matched/reflected EPRL sector with conserved dimensions comparable to \(J\), let \(P_{J,K}\) cut ONLY the 24 ordinary input dimensions at \(K\le c_0J\), with all natural matching offsets/shape tags and arbitrary input vectors. Let \(F_N\) be the complete physical outgoing projection with those 24 ordinary dimensions in \([cN,CN]\), \(N\ge C_0J\). There is **no** restriction on the 12 matched output dimensions: they can be \(1\), of order \(J\), of order \(N\), or at unrelated intermediate scales. All admissible output shape states, all 14 physical radials, all shared and inner intertwiner histories, and all noncompact integrations are restored. At fixed ratios and fixed finite real \(\gamma\),
\[
 \|F_N\Phi_J P_{J,K}\|
   \le C_\gamma K^{80} N^{-32}\max(1,J^6/N^5)
            (1+\log(2+N))^b .                             \tag{1}
\]
This is a bound on the ordinary **Hilbert-space operator norm** of the original full transfer with two exterior selections, not the Schmidt norm of a reshaped state. It holds even though very small matched target spins can make the earlier all-36-macro local bounds individually too weak. No cofinal-kernel replacement is made at these scales.

## 1. Integrated pair estimates with variable physical matched output

Use the fixed-input/side-tag preparation and subsequent true \(K^{80}\) restoration of macro-parity-schmidt-escape.md. Fix a full outgoing colour tuple and genuine radial tuple while performing the twelve exact matched-side identity sewings. Put \(n=\log_2N,\ h=\log_2J,\ b_e=\log_2 B_e\) for the dyadic bin of its actual matched output dimension. Gauss gives \(B_e\le C'N\); clipping its log at \(n\) changes only a fixed constant. The two outgoing ordinary legs at every flag have log \(n+O(1)\); the prepared root \(A\) still has two large spokes of order \(J\), two small spokes, and the true mixed-pair op gain \(J^{-1/2}\). To prevent a misleading replacement of the conserved \(J\) by \(N\), first use the *reference exponents* with \(h=b_e=n\), then list every resulting change.

For the physical \(H_t:C\to B\) HS bound choose the true BC,DE opposite matching with root A as in bivalent-macro-vertex-max-norm. BC is the variable matched output, explicitly contributing \(b_e\) instead of \(n\) in the gain; none of its four nonroot rim maxima involves this matched edge. No source root gain is used here. Thus the HS gain loses at most \(n-b_e\) relative to reference. For the physical op bound choose BD,CE or the swapped pair. The reference \(J\)-dependent root op gain changes by \((h-n)/2\); of the four rim maxima, only that at C can become smaller because BC decreased. It changes from \(\max(n,p)\) to \(\max(b_e,p)\) or the corresponding other extreme. Its half-log loss is at most \((n-b_e)/2\). The ordinary face weights at EACH flag change by \((h-n)/4+(b_e-n)/4\): each physical high input matched side and matched target side is counted once per *two* flags, as a square root dimension. The radial counts are unchanged at this reduction: they depend on ordinary \(m_e\le K,\ n_e\asymp N\) via the genuine unmatched Gauss constraints. In the moderate part, a low radial and its large neighbour impose the true interval of width \(O(K d_{\rm low})\); in the unrestricted large part the connected radial graph puts all 14 radials in one comparable bin with a summable positive excess. None of these steps replaces a small matched target colour by a fictitious large one.

At a true paired matrix \(H_1 U H_2^\top\) the physical Hilbert–Schmidt output norm admits BOTH
\[
  [\|H_1\|_{\rm HS}\|H_1\|_{\rm op}
     \|H_2\|_{\rm HS}\|H_2\|_{\rm op}]^{1/2}
   \quad\hbox{and}\quad
  C\sqrt{\min(J,B_e)}\,\|H_1\|_{\rm op}\|H_2\|_{\rm op}.
\]
The second uses the actual rank of either outgoing cap space, bounded by \(C\min(J,B_e)\) on this side (the other two legs are of order \(N\)). It is not an operator--operator bound for the HS norm with the rank omitted. Choose the better estimate **independently on each of the twelve true paired matrices** before taking their tensor product. For reference \(h=b_e=n\), the preceding real radial/full-weight ledgers give a ready HS/op *mean* margin at least \(25n/12\) per flag and a pure op margin at least \(9n/4\) per flag (before its actual pair-rank factor). The far radial region has at least an additional \(4(R-n)/3\) per flag in either choice. Those estimates were pointwise after the legitimate conditional radial counts had been distributed onto the real flag incidences, hence can be mixed per pair in the *same* summed proof.

## 2. Count the true matched and ordinary output colours together

For fixed matching bins there are \(O(\prod_e B_e)\) actual matched colour assignments. The 24 ordinary outputs do not always have \(N^{24}\) independent choices. At each middle the four genuine ordinary edges form the four-cycle of its four cap flags; the true output polygon gives
\[
 |d_{n_1}-d_{n_2}|\le C\max(J,B_{e(t)})
\]
at each of those flags. Delete one of its four edges to make a tree on the ordinary colour variables. Enumerate the initial ordinary colour at cost \(CN\), and enumerate the three others along the tree at cost \(C\max(J,B_{e(t)})\) each. All four trees give valid bounds, so take their geometric mean. Different middles have disjoint ordinary colour variables and each actual matched edge appears in two distinct such cycles. Therefore taking the square root for the norm over orthogonal complete output colour tuples costs at most
\[
 C N^{12}\prod_{e\ {\rm matched}} B_e^{1/2}
                   [\max(J,B_e)/N]^{3/4}.
\]
All 36 colours and their Gauss constraints occur here, not independent multiplicities for two copies of an edge.

Refer the box norm after this counting to \(N^{-32}\): if all \(b_e=h=n\), the fixed-output true HS bound is \(N^{-50}\), and the 36 independent full-macro colour square-root counts cost \(N^{18}\). For a given matched edge, the first local pair estimate and the above *physical* changes give relative excess log
\[
 u=\tfrac12(n-b_e)-\tfrac34(n-\max(h,b_e)).
\]
Indeed the net margin loss of its two flags relative to the HS reference is \(n-b_e\), the altered matched colour count returns \((n-b_e)/2\), and the last term is the newly retained square-cycle gain. The second pair estimate, with the true rank inserted, gives relative excess
\[
 v=-7n/12+b_e/2+\max(h,b_e)/4 .
\]
For clarity: switching from two reference \(25n/12\) flag margins to two \(9n/4\) op margins first saves \(n/3\); the root and face changes then cost \((n-h)/2+(n-b_e)/2\); put back \(\min(h,b_e)/2\) for the HS rank. Finally the matching output count returns \((n-b_e)/2\) and the square cycle saves \(3(n-\max(h,b_e))/4\). These are just the displayed \(v\), with no hidden label choice.

If \(b_e\ge h\) then \(u=(b_e-n)/4\le0\). If \(b_e<h\), adding the two legitimate alternatives gives \(u+v=h-5n/6\). Thus in all cases \(\min(u,v)\le\max(0,h/2-5n/12)\). Multiplying across twelve true pairs costs only \(\max(1,J^6/N^5)\). The far radial shell margin and input \(K^{80}\) restoration are exactly as above; the twelve additional matching bins range up to \(CN\) and cost only a fixed power of \(\log(2+N)\). This proves (1). Orthogonality was used for output colour blocks, not among the signed radial histories.

## 3. Unconditional unmeasured single-step tail and the genuine remaining gap

Sum (1) over dyadic \(N\ge N_0\ge J^{6/5}\). Overlaps between neighbouring comparable-width definitions can be removed by disjoint dyadic maximum bins or simply upper bounded by the triangle inequality. With \(F_{\ge N_0}^{\rm cmp}\) allowing all such ordinary outputs, the complete original normalized \(S_J=\Phi_J/\rho_J\), using only \(\rho_J\ge c_\gamma J^{-48}\), satisfies
\[
 \|F_{\ge N_0}^{\rm cmp}\, S_J P_{J,K}\|
    \le C_\gamma K^{80} J^{48} N_0^{-32}
                      (1+\log(2+N_0))^{b'} .
\]
In particular for \(K=J^\kappa\) and \(N_0\ge J^{3/2+(5/2)\kappa+\epsilon}\) the **total** outgoing Hilbert weight there vanishes uniformly on all unit physical inputs in \(P_{J,K}\). For any family of physical quantum inputs tight in the ordinary colours (in particular true nonzero power-window spectral bands of charged-pressure-boundary-geometry), split at a fixed \(K\), use contractivity on its complement, and send \(K\) to infinity after the \(J\)-limit. Thus the entire indicated ordinary output above \(J^{3/2+\epsilon}\) has vanishing one-step normalized weight for such states, without a fixed input power penalty. Self-adjointness gives the reversed off-block norm at every fixed growing cutoff.

This removes one genuinely unbounded finite-high-spin exterior region **with all radials included**, complementary to small-radial-only bounds. It says nothing here about macroscopically broad escape where only some of the 24 ordinary colours grow, or about the potentially significant intermediate scales \(J^\lambda\ll N\lesssim J^{3/2}\), or the self-pressure of the exterior sector. Unrestricted pressure equality is not proved.

**Verification scope.** Lean checks the actual middle/flag sharing, the polygon-difference bound, and the true pair-choice exponents. The physical noncompact vertex estimates, block-norm sums and high-spin conclusions are analytic as described.
