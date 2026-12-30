[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Correlated true slice-color counting further improves the original Schatten threshold to p>9

This is a genuine additional improvement to the full pressure's high-spin regulator, using the real pair of remaining cap-root slice spins. It preserves the newly established whole rho_h<=C_epsilon J^(-7+epsilon) polylog bound and changes neither the dynamics nor the fixed-source geometry. For the same total-log actual cap/radial spin regulator P_L,T_(h,R) from radial-cross-shell-pressure.md, the true complete operator now has the further bounds

    ||T_h-P_L T_(h,R)P_L|| <= C [J^(-3) (1+H+L)^B 2^(-L/9)
                                  + J^(-11/5) (1+H+R)^B 2^(-4R/15)],
    s_n(T_h) <= C J^(11/3) n^(-1/9) (1+log(2+J+n))^B1.           (1)

The earlier singular bound J² n^(-3/32) continues to be independently valid and can be better at moderate n; take the minimum of the two upper bounds. The new result improves summability at sufficiently large rank: for each fixed finite h the real physical T_h belongs to Schatten p>9, with the true ordinary periodic sewing trace now rigorously convergent for EVERY integer depth d>=10. In particular the complete even-periodic trace exists from depth 10 instead of depth 12. For the true matched reflected family, the positive cyclic spectral concentration and pressure-recovery estimates of cyclic-pressure-near-spectrum.md improve as described in section 4. No new cap geometry encoding or projection-based repeated transfer is introduced.

## 1. Pair differences on the actual triangle and a genuine coupled global count

At an actual cap of one cell, each of the three slice labels m_i corresponds to the actual link edge opposite rank i. In addition to ordinary dimension, equator difference, and slice/radial cross difference bins as before, record actual pair differences between the two remaining slice edges:

    p^m_(t,i)=floor(log2(1+|d_(m_j)-d_(m_k)|)), {i,j,k}={1,2,3},

and analogously p^n_(t,i). Their names in the proof code pm,pn are NOT independent physical spins, just log bins depending on actual colors. Thus each genuine triangle has three such pair logs for input and three for output. All earlier shell row/column restrictions remain true. In particular for a fixed genuine radial tuple and opposite cap colors the allowed number of each individual vary-cap label is bounded by C*2^g_i, with the actual g_i of the radial-cross difference proof.

The extra pair bins bound the number of assignments jointly, without assuming three input labels are independent. At a given actual triangle let z be the three varying cap labels. Their local joint possible tuple count is at most C exp2(c), where the nonnegative log c can be chosen as the minimum of all the following bounds:

    c <= g_1+g_2+g_3;
    c <= g_i+g_j+p_i,  c <= g_i+g_k+p_i    for distinct i,j,k;
    c <= g_root+p_j+p_k    for any root index and any distinct j,k.

The first is the old product count. For the next two, fix the freely counted label z_i and one of z_j,z_k; the other must belong to the actual union of two integer intervals of total length O(2^p_i) about that other label. For the last bound, the edges labeled p_j,p_k of this three-index complete difference graph form a real spanning tree. Starting with any root variable counted by 2^g_root, count the other two by their differences along that tree; each is in a union of two intervals of that corresponding length given its predecessor. Further actual triangle, side, or color compatibility constraints only decrease the count. This is a genuine enumeration bound, not an imagined additional face factor.

To use these local triple counts for the real 36-edge cap graph, consider the finite set of all actual allowed varying cap color lists in the fixed shell, conditional on the actual opposite cap and radial tuple. If empty, the bound is trivial. Otherwise put the uniform probability distribution on this finite set. Its entropy is log of its cardinality. Order the 36 actual independent slice edge variables arbitrarily, and use the entropy chain rule on the triple of edges of each actual physical triangle. Conditional entropy on the preceding edges within that triple is at least conditional entropy on ALL previous globally ordered edges, since conditioning on more variables cannot increase entropy. Every actual independent slice edge occurs at exactly TWO of the true 24 link triangles. Summing the chain rule yields the precise Shearer bound

    log # allowed full color lists
     <= (1/2) sum_(24 true triangles) log # possible actual local triples
     <= O(1) + (log 2)/2 sum_t c_t.

This uses only the ordinary probability counting identity, no quantum entropy or probabilistic replacement of amplitudes. It is a uniform bound on real possible spin labels. Both row and reverse-column counts apply conditionally on each genuine radial tuple, precisely in the order used in the previous true full-shell count. The preceding symmetric radial-count improvements k_m(v),k_n(v) are unchanged: first fix the row/column cap, count all compatible radial assignments, then invoke this uniform conditional varying-cap upper count. The complete original shell still sums EVERY actual radial term in its signed form (after side-tag identities) and is bounded by a single geometric-mean row/column Schur estimate.

## 2. The root's other pair uses exactly these physical color differences

When root is opposite cap 1-a and the smaller matching pair is cap a and actual side i, the two pairs of root spokes are the equator/slice-i pair and the remaining two slice legs j,k. The ordinary root block dimension satisfies d_s>=1+|d_(slice_j)-d_(slice_k)| by true compact fusion, as well as the already used equator/slice difference. Thus the same genuine integrated all-tag root estimate gives new valid lower gain rows

    D_i^0 >= B+p^n_i/2,     D_i^1>=B+p^m_i/2

in addition to every previous root row (including all true side-root slice/radial cross differences). The side DAG, tag-rank reordering and physical average G are unchanged. The new local cost replaces the former independent slice counts by the correlated true triangle costs, because each global row/column joint color log has the coefficient 1/2 proved above and the symmetric geometric mean adds another half:

    C = sum_i[(r_i+(k_mi+k_ni)/2)/degree_i]
          + (sum_i(m_i+n_i)+c_m+c_n)/4,

with degree_1=degree_3=6 and degree_2=4. This is the exact same physical half-face/radial weight ledger with stronger rigorously valid color count upper. If the joint counting reduction is dropped, c_m=sum g_m and c_n=sum g_n, giving the previous cost. No intermediate physical slice projection or change of shape tags has been inserted.

## 3. Exact unbounded scales and global trace-class consequences

The 59 nonnegative variables consist of the earlier 51 ordinary/cross-shell/count/exponent variables, six new pair comparison logs, and the two true local triple count logs. Use just the specified true additional count/gain rows, with the old inequalities and same three radial-order representatives. Nine exact rational certificates prove the following three stronger local tail inequalities, with no additional physical hierarchy branches:

    G-C >= (1/8) H + (1/18) sum_i m_i,
    G-C >= (11/120) H + (1/15) sum_i r_i,
    G-C >= (47/408) H + (1/51) sum_i (m_i+n_i+r_i).

Use cap exchange for n. The old whole bound G-C>=7H/24 remains valid since only stronger upper norm/count rows were added. All these inequalities are true up to uniform fixed dyadic errors, absorbed by constants. Actual independent m/n variables have two cell occurrences and r has four or six. Hence the four true global margins are

    >= 7 H,
    >= 3 H +(1/9) max(S_m,S_n),
    >= (11/5) H +(4/15) S_r,
    >= (47/17) H +(2/51) M,

where M is the maximum of all independent ordinary logs as before. All pair-distance bins have upper logs H+M+O(1); the shell count is still a fixed polynomial in 1+H+M, not a new physical summation factor. Using the same split of the geometric M tail as in radial-cross-shell-pressure.md gives the two regulator terms of (1) with the full stated exponents in J, L and R. The actual old cap rank remains C J^60 (1+H+L)^36 2^L, so insertion only into the true singular-value min-max approximation (not into actual powers) gives the new singular upper via 60/9-3=11/3. For each fixed physical h this is a summable S_p tail at p>9. Uniformity for all ordinary radial cutoffs follows from the same possible label count upper. Norm convergence plus the uniform singular-value tails of operators and their differences again implies S_p convergence to the actual full T_h at p>9. By exact cyclic trace sewing and Schatten Holder, for each integer d>=10 the original full physical graph amplitude Tr(T_h^d) is the regulator-independent limit in that ordinary spin order. It is still not a termwise absolute expansion in arbitrary rearranged internal tag coordinates. No claim at p=9 or d=9 is made.

## 4. Stronger normalized long-depth budgets and effective trace concentration

At our genuine matched growing reflected h one has the actual lower rho>=c J^-48, hence the relative regulator error is at most

    C [J^45 (1+H+L)^B 2^(-L/9) + J^(229/5) (1+H+R)^B 2^(-4R/15)].

At any integer depth k a sufficient budget for normalized unmeasured operator-norm comparison is U=47H+2 log2(k+1)+A0 log2(2+H+log2(k+1)), L=ceil(9U), R=ceil(15U/4) with fixed sufficiently large A0. Then eta<=C J^-1(k+1)^-2, and the actual normalized power telescoping bound is O(J^-1/(k+1)). This supersedes the sufficient budgets of the prior shell result, without conjecturing smaller physically optimal cutoffs.

For the full normalized spectrum u_i of |S|, the new singular bound yields u_i<=min(1,A i^-1/9 polylog(2+J+i)), A=C max(1,J^(11/3)/rho). Its dyadic count as in cyclic-pressure-near-spectrum.md now gives

    Q_10 = Tr |S|^10 <= C A^9 polylog(2+J+A)
                   <= C J^465 polylog J.

The integer 465 is 9(48+11/3). The head-tail dyadic sum uses 10/9>1. This is stronger than the old Q_12 bound J^(1600/3), with a smaller admissible moment power. The actual reflected periodic CP trace remains nonnegative at all trace-class depths (d>=10) by the same exact finite matrix corner proof. For k>=5, even cyclic trace roots and neighboring even trace ratios therefore give the same true pressure brackets; the exponent in the spectral-tail relative-error bound becomes 2k-10. At k>=6, the same genuine adjacent trace state has undesired positive near-peripheral complement mass <=delta+2 Q_10(1-delta)^(2k-10). The shrinking window and pressure extraction still work uniformly for k/log J -> infinity, now with an improved effective spectrum-size logarithm and lower minimal trace depths. No unknown spectral gap is invoked.

If evaluating actual periodic traces rather than only norms of unmeasured powers, the previous trace-norm telescoping argument now needs only ten Schatten factors among the N-1 others (N>=11): the bound is N eta Qbar (1+eta)^(N-11), with Qbar=C J^465 polylog J uniform for original and radial/cap-regulated operators normalized by the original rho. One may take U_trace=513H+3 log2(N+1)+A0 log2(2+H+log2(N+1)), L=ceil(9 U_trace), R=ceil(15 U_trace/4), since 229/5+465=510.8<513-1. This sufficient relative trace comparison is tighter than the prior 582H budget. The true first unmeasured periodic trace depth 10 exists by S_10 convergence independently of that particular N>=11 quantitative telescoping estimate. No large numerical trace computation or claim of explicit principal geometric overlap is made.

## 5. Verification

paired-color-shell-tail-replay.py independently reconstructs the 59-coordinate actual local rows and all nine exact rational Farkas witnesses without any optimizer. All coefficients, row membership, no-carry budget and symmetry representatives are checked. The two native Lean packed modules check the signed integer certificate identities and cleared exponents. The actual physical conditional joint count is derived explicitly by finite entropy chain rule on the real two-occurrence slice graph, not inserted as an assumed independent probabilistic spatial model. All analytical Lorentzian vertex and original spin-band gluing arguments are inherited unchanged from the preceding true all-tag and radial-cross-shell bounds.
