[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Genuine all-charge cyclic return, including a growing-depth lower with no intermediate projections

Use the original EPRL matching family, scaled operator \(A_J=Z_J\Phi_J\), and the embeddings of rerooted-full-charge-pressure and charged-pressure-boundary-geometry. Write \(T=\widehat T\) for the complete charged scaling operator, \(p=\|T\|>0\), \(P=P_{J,L}\) for the true small positive-power ordinary-colour cutoff \(L=\lfloor J^\lambda\rfloor\), and \(B_J=P A_J P\). No charge, tag or radial cutoff is part of \(T\). The conclusions distinguish the effective cyclic trace from the actual original histories which are *not measured* between bands.

## 1. Count actual coupled charge/rank spaces before taking a trace

Use the genuine dyadic boxes from the rerooting proof, containing both external ordinary lists and all 14 radial scales. Let \(E=\sum_{e,z=m,n} z_e\) be the total exterior log dimension. On one physical matched side the four incident ordinary log dimensions have flag pairs \((a,b)\), \((c,d)\) at a specified exterior slice. The two actual invariant tag counts are bounded, up to fixed constants, by \(2^{\min(a,b)}\) and \(2^{\min(c,d)}\): couple the two small legs first. The *one shared* exterior offset count is bounded by \(C2^{\min(\max(a,b),\max(c,d))}\) since the offset has to be within the true polygon ranges of both flags. The log sum of these three costs is at most \(3(a+b+c+d)/4+O(1)\). Indeed the sum of the two minima is no larger than the sum of the two maxima; the remaining min of maxima is no more than their half sum. Each ordinary variable appears in precisely two matched quartets. Including its own bin cardinality, the entire physical carrier at a slice has log dimension at most \(5\sum_e z_e/2+O(1)\). The box operator rank is bounded by the smaller of the two carrier dimensions. Consequently
\[
 \log_2\operatorname{rank} T_{\rm box}\le 5E/4+O(1).
\]
No decomposition of the rectangular box into independent charge species is used.

Let \(H\) be the available negative log degree of its operator norm before logarithmic or arbitrary-small losses, and \(X\) the sum of the eight extreme radial logs. The rerooted proof gives both \(H\ge \log_2 Q/10\) and two additional simultaneous inequalities. For the 24 matched side/slice groups, let \(S\) be the sum of its four ordinary logs and \(h=k_a+k_b\) the true two extreme logs. The total of \(S\) is \(2E\) and that of \(h\) is \(6X\). Keep the entire quartet \(S/16\) in one argument or use the parity-averaged gain \(h/2-S/4\) in the other. Subtract the \(X/2\) base cost and omit the other favourable incidence/band excesses to get
\[
 H\ge E/8-X/2,\qquad H\ge 5X/2-E/2.
\]
The 5:1 convex combination yields \(H\ge E/48\); this is better than combining a maximal box rank \(Q^{60}\) with only the inverse-tenth cutoff tail. For every \(q>60\), the actual box Schatten norm obeys \(\|T_{\rm box}\|_{S_q}\le (\operatorname{rank}T_{\rm box})^{1/q}\|T_{\rm box}\|\). At most the fraction \(60/q\) of \(H\) pays the dimension; the remainder leaves the genuinely summable tail
\[
 \sum_{\max{\rm scale}\ge Q}\|T_{\rm box}\|_{S_q}
       \le C_{q,\delta}\, Q^{-(1-60/q)/10+\delta}.
\]
The prior box polylogarithms and all positive spatial localization losses can be made smaller than any fixed \(\delta>0\). Thus \(T\in S_q\) for every \(q>60\). This is a sufficient trace exponent, not an assertion of optimality.

## 2. Actual finite-high-spin window and original periodic returns

Choose \(\lambda<1/40\) in the proven finite-high-spin power range. On its physical \(O((1+L)^{60})\)-dimensional cutoff carrier, the earlier direct operator approximation \(\|B_J-P_L T P_L\|\le C J^{-\lambda}\) gives \(\|B_J-P_L T P_L\|_{S_q}\le C_q J^{-\lambda(1-60/q)}\) for every \(q>60\). Since compressions of a Schatten operator converge in its Schatten norm as these projections increase to the identity, \(B_J\to T\) even in each such \(S_q\). In particular \({\rm Tr}(B_J^d)\to{\rm Tr}(T^d)\) at every integer \(d>60\), by the telescoped power identity and Schatten Hölder. These original words have actual \(P\)'s between the bands. For the original with **no intervening cap measurements**, use a different statement. At an even depth \(d=2m\) choose a physical eigenbasis of the finite compressed matrix. For each such unit eigenvector \(v\) with compressed eigenvalue \(\ell\), \(\langle v,A_Jv\rangle=\ell\), so the true spectral probability and convexity of \(x^{2m}\) give
\[
 \langle v,A_J^{2m}v\rangle\ge |\ell|^{2m}.
\]
Summing over this basis gives \({\rm Tr}(P A_J^{2m}P)\ge{\rm Tr}(B_J^{2m})\) for the full unmeasured interior, not an assumption that inserting observations increases or decreases each signed history. Thus for \(2m\ge62\) the actual normalized unrestricted-interior return trace has liminf at least \({\rm Tr}(T^{2m})\). Only the single closing cut on the left has been selected. Removing that cut also gives the same lower bound for the positive ordinary full even trace.

## 3. Joint increasing spin and depth, without an unknown limiting gap for the full operator

The nonzero compact self-adjoint \(T\) has peripheral values among \(+p,-p\), finite total multiplicity \(m_{\rm per}\ge1\), and a strictly smaller norm on the complement of these eigenspaces. Neither that multiplicity nor a numerical gap is postulated. Norm convergence of \(B_J\) preserves these isolated-cluster ranks. On a unit vector \(v\) in either peripheral eigenspace let \(w=\|(1-P_L)v\|^2=O_\alpha(L^{-2\alpha})\) for every \(\alpha<1/10\), by the true box tail applied to \(Tv=\pm p v\); the bound is uniform on those finite subspaces. For the positive branch expand
\[
  \langle P_Lv,T P_Lv\rangle
     =p(1-2w)+\langle(1-P_L)v,T(1-P_L)v\rangle .
\]
After normalization by \(1-w\), the expectation is at least \(p-2pw/(1-w)\). Use \(-T\) on the negative branch. The Ritz minmax principle applied to the injectively projected entire eigenspaces, the upper \(\|P_LT P_L\|\le p\), and the *actual* \(O(J^{-\lambda})\) comparison show that all these peripheral eigenvalue magnitudes of \(B_J\) equal \(p+O_\alpha(J^{-2\alpha\lambda}+J^{-\lambda})\). All other magnitudes are at most \(p-g\) for some \(g>0\) independent of large \(J\). Since \(\|B_J\|_{S_q}\) is uniformly bounded at a fixed \(q>60\), at \(2m>q\) their total contribution to the even trace is at most \(C_q (p-g)^{2m-q}\); this prevents a growing number of weak modes from masquerading as a principal cluster.

Consequently for any integer \(m(J)\to\infty\) with \(m(J)=O(J^\beta)\), \(0<\beta<\lambda/5\),
\[
 \frac{{\rm Tr}(B_J^{2m(J)})}{p^{2m(J)}}\longrightarrow m_{\rm per},
 \qquad
 \liminf_J\frac{{\rm Tr}(P A_J^{2m(J)}P)}{p^{2m(J)}}\ \ge\ m_{\rm per}.
\]
The second statement is about the actual unrestricted interior of the original Lorentzian amplitude for a **preassigned growing depth**, with only its single exterior cut. It has no requirement that the principal state or the whole pressure of \(A_J\) are confined to this sector. For a single incidence-compatible positive preparation one may choose a positive normalized peripheral \(Y\) of \(T\), compress it to \(P_LY/\|P_LY\|\), and use the same doubled-Rayleigh error and scalar Jensen; its true no-intermediate-observation even return divided by \(p^{2m(J)}\) has liminf at least one. Nothing here is an unconditional matching upper on the unmeasured deprojected operator; a larger exterior-sector pressure can give a larger actual return.

Lean checks the incidence-based rank budget per quartet, the rerooted box-degree trade, and the Rayleigh cancellation. The Schatten, functional-calculus, cluster, and unbounded-label statements are analytic.
