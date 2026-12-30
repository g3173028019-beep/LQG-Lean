[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Dense original finite-J pressure with **all** Lorentz normals restored

Fix the original 24-flag signed normalized EPRL transfer in the matched \(d_{h_t}\asymp J\) family and take the complete \(P_{J,K}\) input (all ordinary dimensions \(\le K\le c_0J\), every admissible initial matched label and all shapes). No outgoing ordinary spin or shape is restricted. Restrict the *radial labels* to the genuinely joint 14-variable shell \([cR,CR]^{14}\), and the actual twelve matched output dimensions to arbitrary dyadic intervals \(B_e\). **Do not cut any group or Lorentz normal anywhere.** For fixed \(\lambda>0,\ R\ge J^\lambda\), there are \(d>0\), fixed polynomial exponents and constants such that
\[
 \big\|Z_J\,\Phi_{J}^{[cR,CR]^{14},\,\{B_e\}}P_{J,K}\big\|
 \le C_\lambda(1+K)^{C_1}(1+\log(2+J+R))^{C_2}
       R^{-d} \prod_{e=1}^{12}\max(1,J/B_e)^{3/2}.       \tag{1}
\]
Absolute-value estimates are only used as majorants for the true signed norm. The nonzero exponent is uniform in all the indicated comparable radial scales, including the intermediate and genuinely macroscopic shell \(R\asymp J\); no high-spin Taylor expansion at growing \(R\) occurs. For tight input and \(R\ll J\) the entire matched output range is covered without loss since its physical polygons force \(B_e\asymp J\). At \(R\asymp J\), (1) closes the dense full-Lorentz sector with comparably large matched outputs (and sufficiently small aggregate polynomial deficits). A sum of these dyadic radial shells above \(R_0\ge J^\lambda\) remains negligible on this charge regime. This **does not** settle arbitrary anisotropic radial hierarchies or mutually collapsed macroscopic matched output colours, and is not a bound on high-to-high initial states or a complete unrestricted Perron theorem.

## 1. Unit-cell high path with the anchor A unbounded

Use the direct matched-colour Bessel fusion of direct-charge-three-ray-pressure.md. At each vertex choose its true matched side C as gauge root, and write A,B for the input/output cap normals, D,E for the ordinary-side normals. Decompose all four independently into cells of uniformly bounded radius and overlap on \(H^3\). Distance spherical weights below are \(\phi_{UV}=\phi(d(U,V))\), \(\phi(r)=r/\sinh r\); changing cell centres within a unit ball changes comparisons by a fixed factor. All ray factors discussed below are the actual CP1 resolution of the two small incoming ordinary wedges.

Let \(\mathcal R_A^j\) integrate \(E_v^j\) from the A-cell direct integral. For the A-cell high path \(M_A=\mathcal R_A^h\,\widetilde S_A\,(\mathcal R_A^u)^\dagger\) the normalized fixed-small-slot insertion has \(\|\widetilde S_A\|\le C m_A/\sqrt J\), where \(m_A\) carries only those two fixed small-ray envelopes and harmless \(K\)-powers. The actual one-carrier op bound gives \(\|\mathcal R_A^h\|\le C/\sqrt J\); the compressed opposite slot satisfies
\[
 \|(\mathcal R_A^u)^\dagger E_C^u\|_{HS}^2
 =\int_{v\in A}\|T_u(C,v)\|_{HS}^2\,dv \le C\phi_{AC}^2 .
\]
The true uniform HS Cartan bound \(C\phi(r)(1+1/r)\) gives the last inequality even for overlapping cells. Thus \(\|M_A E_C^u\|_{HS}\le C m_A J^{-1}\phi_{AC}\), at the same high power as the earlier compact estimate. On the B cell,
\(\int\|(E_w^h)^\dagger M_A E_C^u\|_{HS}^2dw
 \le C J^{-1}\|M_A E_C^u\|_{HS}^2\).
The genuine direct \(BC\) carrier, after simultaneous Bessel on its colour and both real multiplicity slots, contributes a cell \(L^2\) norm \(\le C\phi_{BC} J^{1/4}B_e^{-3/4}\) inclusive of the fourth-root face. The Cauchy integral over B therefore gives exactly the local factor \(J^{-2}\max(1,J/B_e)^{3/4}\,\phi_{AC}\phi_{BC}\), besides \(m_A\). No A or B compact constant is present. Integrate the fixed small rays at the end with the D and E cell envelopes: \(\int p_\omega(A)p_\omega(D)d\omega=\phi_{AD}\) and similarly \(\phi_{AE}\). All possible magnetic slots and the source Hilbert sum cost fixed powers of \(1+K\) independent of the cell centres. The projected D/E estimates below hold uniformly for the actual B within its unit cell.

## 2. An all-normal critical majorant with no hidden power of \(J\) or \(R\)

From dense-restored-ordinary-normals.md there are three genuine D/E bounds on one cell tuple at the same \(R^{-2}\), now retaining \(\phi_{BD},\phi_{BE}\) rather than replacing B by C and paying \(e^{CT_0}\):
* D in HS with its actual \((1+\delta_D)^{-1/4}\) triangle-defect gain, E a projected op retaining \(\phi_{BE}\);
* E in HS with \((1+\delta_E)^{-1/4}\), D a projected op retaining \(\phi_{BD}\);
* both projected op rows joined by the **true Hilbert--Schmidt kernel on the middle \(y\) carrier**, retaining \(\phi_{BD}\phi_{BE}\phi_{DE}\).
All three remain for bounded arbitrary cuts of each unit cell. The remaining \(\min(1,\sqrt R\phi_{CD})\), etc., may be dropped. Their equal geometric mean gives the full physical positive spatial envelope on A,B,C,D,E with weights
\[
  AC=BC=AD=AE=1,\quad BD=BE=2/3,\quad DE=1/3,
\]
and the two independent ordinary defect factors \(-1/12\) each. The two true flag occurrences of an ordinary colour then give squared weight \((1+\delta)^{-1/3}\); its physical count on an unrestricted interval costs \(O(K+R^{2/3})\), on \(\delta\le W\) only \(O(K+W^{2/3})\). As before this gives the critical zero shell power \(28+12+8-48=0\) before any strict gain.

One may place a severe auxiliary cutoff \(A_\lambda\log(2+R)\) on *all* original relative radii at power cost \(O(R^{-4})\) in the normalized full shell. This uses the original ten-spherical-function tail, uniform in normalized fixed spins/tags, and the fact that all physical spin/rank/face/normalizing counts are bounded by a fixed polynomial in \(J+R\); use \(R\ge J^\lambda\) to choose the one fixed \(A_\lambda\). No estimate at a subregion is being subtracted from the norm of an unrelated signed integral. On the resulting ball, the established weighted hyperbolic cut calculation in hyperbolic-weighted-cuts.md works at *equality*: if every nonempty free-vertex subset has crossed weight at least 2, the integral is \(O((1+\log R)^C)\). Indeed in its dyadic visual-cluster proof the measure gives \(2^{2\sum_t|\mathcal C_t|}\), every cut cancels that factor, and the number of bounded integer height matrices and all spherical polynomials are polynomial in the maximum radius. The same comparison holds for unit-cell sums. With C fixed there are exactly 15 nonempty subsets of the other four nodes; the weights above meet the criterion, including the critical all-four escape. Hence we have the original all-normal **critical** bound, sufficient whenever a single colour sum or normal escape yields a strict gain. In particular no ordinary normal, not even a joint cluster with A or B, has been omitted.

## 3. If B is close to C, restore A without changing the strict remote-triangle proof

Consider first \(d(B,C)\le\tau\log R\) in all cells with \(\tau>0\) sufficiently small as chosen below. If all D,E are within \(\eta\log R\) for a sufficiently small fixed \(\eta>\tau\), use the stronger two-defect compact calculation but keep A unbounded. Its high-path compression already supplies \(\phi_{AC}\); restoring the two small rays gives \(\phi_{AD}\phi_{AE}\). For fixed D,E in this ball,
\[
 \int \phi_{AC}\phi_{AD}\phi_{AE}\,dA
   \le C e^{C\eta\log R}\int\phi_{AC}^3\,dA
   \le C'e^{C\eta\log R}.
\]
This comparison also holds uniformly for the cell sums. The other three bounded normal sums and local polar estimates cost \(e^{C\eta\log R}\) in total. Therefore the genuine earlier \(R^{-2}\) angular-defect gain survives, irrespective of A, on this part. Choose \(\eta\) with \(C\eta<1\).

If at least one ordinary site is beyond \(\eta\log R\), mark the first such original site among the 48 occurrences. The two directions there to **B and C** differ, up to signs, by \(O(R^{2\tau-\eta})\). No A-normal position is involved. The precise magnetic Casimir moment argument and uniform older polar envelope in dense-restored-ordinary-normals.md imply that apart from \(O(R^{-4})\) normalized contribution its actual ordinary spin must satisfy \(\delta\le C R^{1-\xi}\) for some \(0<\xi<\eta/5\). It remains valid with A unrestricted: disposing of forbidden components uses the severe all-normal auxiliary cutoff and only polynomial spin/volume bounds already stated. For \(K\) larger than a small positive power, the critical bound allows any resulting fixed negative power to be paid by increasing the fixed \(K\) exponent. Within this single true ordinary colour strip the all-normal critical estimate of §2 **itself** now gives \(R^{-\xi/3}\) from that actual orthogonal output count; all remaining normals are summed. Finite measurable first-occurrence partitions only restrict allowed cells/labels and preserve their norm majorants. This proves a strict bound for all B-close configurations.

## 4. If one B is far, transfer a small amount of decay across the actual B--C cut

When some genuine \(d(B,C)\ge\tau\log R\), select one such flag. If any ordinary outgoing dimension \(D\le R^{1-\beta}\), use the original all-normal critical estimate and its real half-face \(\sqrt D\) instead of its coarse \(O(\sqrt R)\). This gains \(R^{-\beta/2}\) without needing any claim about its triangle defect. One may sum over the finite choice of a first small colour. Otherwise all the ordinary dimensions, in particular the two at the marked flag, are at least \(R^{1-\beta}\).

At a projected ordinary site D of this marked flag the op row used
\(\|\mathcal R^{DX}\|\le C\phi_{BD}/\sqrt X\), with the C-projected \(x\) carrier giving the inverse square root. There is an equally true bound
\(\|\mathcal R^{DX}\|\le C\phi_{CD}/\sqrt D\): exchange the two tensor factors, keep the C--D spherical decay, and use the actual B-projected ordinary carrier's one-slot op inequality. This is valid before the integration at B, uniformly on its unit cell. The analogous choice holds at E, with its outgoing and C-end dimensions. In the critical geometric mean two of the three bounds use an op row at any given D/E. Interpolate a fraction \(1/16\) of each of these rows toward this second choice. Per ordinary site this transfers exactly \((2/3)(1/16)=1/24\) of the effective spherical power, and costs at most \((X/D)^{1/48}\le C R^{\beta/48}\), or its E counterpart (a ratio below one only helps). Both sites together cost at most \(C R^{\beta/24}\), **only at the one marked flag**. No charge/rank multiplicity is reintroduced. The matrix-polar defect factors and label-count estimates do not change.

Thus in twenty-fourths the marked vertex spatial weights are
\[
 AC=BC=AD=AE=24,\qquad BD=BE=15,\quad CD=CE=1,\quad DE=8 .
\]
The finite actual incidence check gives \(\min_{S:\ B\in S,\ C\notin S}w(\partial S)=50/24\); the all-four free cluster attains it. Every other proper C-root cut remains at least \(48/24\). Reduce the BC exponent from \(24/24\) to \(23/24\); **every** cut still has weight at least 2. On the severe auxiliary ball the remaining cut integral is therefore only polynomial in \(\log R\), even with all four normals escaping together. The extracted \(\phi_{BC}^{1/24}\) is at most \(C(1+\log R)^C R^{-\tau/24}\) on this marked event. Against the dimension price from just these two swapped rows the genuine net gain is \(R^{-(\tau-\beta)/24}\). Choose, for example, \(\beta=\tau/4\). In all other 23 flags retain the original critical weights and pay no dimension cost.

Combining the small-face, tilted far B, close B with a remote ordinary triangle, and close ordinary normals with fully unbounded A cases gives a positive common exponent \(d\), after decreasing it for harmless fixed logarithms if desired. The auxiliary severe-cut remainder is smaller and was estimated for the *original* normalized shell. This proves (1) with every A,B,D,E physical normal and every allowed signed interior history restored. The dense shell now fails as a competitor at comparable matched output without any Lorentz normal qualifications; unequal radial hierarchies, general depressed matched outputs at \(R\gtrsim J\), and the unrestricted Perron comparison remain separate.

**Verification scope:** Lean directly checks the actual 15 cut inequalities, all 8 B--C separating cuts and the clearing of the marked fraction/scale loss. Original charge/shape fusion, positive carrier projections, the multi-normal integration and final operator-norm estimate are analytic, with the finite spectral and defect ingredients independently checked in the preceding packets.
