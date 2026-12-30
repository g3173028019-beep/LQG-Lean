[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Normalized full massive gauge-invariant hybrid constraint: dense genuine common mass/homogeneous Hilbert domain and real selfadjoint extensions at finite MS cutoff, with unbounded background

The original combined normalized gauge-invariant massive MS mass coefficient of arXiv:1503.03907v2 has just been furnished with a true dense symmetric joint weak operator domain (and selfadjoint extension existence) over the full original scalar and volume Hilbert space, by actual compact inverse-congruence, damped high-scalar continuation and exact scalar-coordinate transport. To go towards the full interacting constraint one must additionally control the distinct normalized homogeneous generator. We strengthen that same **genuinely entangled domain construction** so that the full normalized homogeneous weak row is also Hilbert-valued, simultaneously with the combined mass row. This establishes dense real symmetric realizations, hence real selfadjoint extensions, of the source's **normalized unbounded-background operator at every actual finite MS interaction cutoff**, retaining free spectators. The normalization/congruence back to the unbounded original lapse, the all-mode UV counterterm involving \(a^2\), and homogeneous domain control after the infinite controlled squeeze remain separate; this is not a claim of renormalized full all-mode selfadjointness or physical zero density.

## 1. Stronger actual damped tail bounds, retaining real all-volume control

Use the actual compact normalized geometry of [the inverse congruence](../kinematics/hybrid-ms-normalized-compact-inverse-congruence.md), [global damped tail](hybrid-ms-normalized-global-damped-tail-domain.md), and [global scalar transport](../kinematics/hybrid-ms-normalized-global-joint-domain-sa-extension.md): \(f=K u\), \(W=K^*K\), \(L=i\mathcal B\partial_t+\mathcal C(t)\), \(t=\log|\phi|\), \(x=e^{4t}/4\), and \(D=V^{1/3}\). We use the same true interpolation
\[
 \|\mathcal B y\|\le C_\theta\|K y\|^\theta\|y\|^{1-\theta},
 \qquad 0<\theta<3/4,
\]
proved from the original inverse-half Green trace and the smooth-volume compact tail energy. Choose \(\theta=7/10\), so \(p=\theta/(1-\theta)=7/3>2\). On the sufficiently large scalar half-line the positive damped equation is
\[
 Q_d u_x=G(x)u+h(x),\qquad
 Q_d=i\mathcal B-\alpha W,\quad \alpha>0,\qquad
 G=c_4I-(4x)^{-1/2}\mathcal C_2-(4x)^{-1}\mathcal C_0\ge c I ,
\]
with zero initial datum to the left of the forcing. Choose compact smooth \(h=K^*\widetilde g\) with fixed finite true geometry values for \(\widetilde g\). This condition is compatible with dense auxiliary forcing approximation because \(K^*\) of finite-volume vectors already has dense range (contains the actual \(Q^{1/2}\) finite test range). For actual compact-target approximation use increasing finite geometry directions of this range with their genuine finite preimages. Their scalar coefficients are smooth and compact.

The same positive energy proof works with one more scalar differentiation. For \(v=u_x\), \(w=u_{xx}\), \(r=u_{xxx}\) on the actual finite spectral projections of \(\mathcal B\), differentiation \(j=0,1,2,3\) gives
\[
 Q_{d,N}(u_N^{(j)})'=G_N u_N^{(j)}+k_{j,N},\quad
 k_{j,N}=\sum_{l=1}^{j}\binom jl G_N^{(l)}u_N^{(j-l)}
                              +h_N^{(j)} .
\]
All initial derivatives vanish before the forcing; take compact smooth forcing with its \(H^4\) norms. The actual \(G\) derivatives of all needed orders are uniformly bounded on the finite initial interval and integrable on the right tail, with \(G^{(l)}=O(x^{-l-1/2})\) for \(l\ge1\). The genuine augmented positive energy \(\mathcal E[y,k]=\langle y,G_Ny\rangle+2\Re\langle y,k\rangle+A\|k\|^2\) satisfies the exact earlier derivative formula
\[
 \mathcal E'=\langle y,G'_Ny\rangle+2\Re\langle y,k'\rangle+
   2A\Re\langle k,k'\rangle-2\alpha\|K y'\|^2.
\]
In \(k_j'\), the highest current derivative appears only with the integrable \(G'\) coefficient; all lower derivatives have already been controlled. Thus successively applying the same finite-interval and tail Gronwall estimates yields \(\sup_x(\|u_N\|+\|v_N\|+\|w_N\|+\|r_N\|)\le C\|h\|_{H^4}\), uniformly in every actual proof projection. These are proof projections of the original compact \(\mathcal B\), not a projected physical background.

On the homogeneous tail (forcing zero), normalize \(\|h\|_{H^4}=1\). For the first energy \(E=\langle u,G u\rangle\), \(G u=Q_d v\) and the exact interpolation with bounded \(v\) give \(E\le C\|Kv\|^{2\theta}\). Hence the genuine derivative \(E'\le a(x)E-c E^{1/\theta}\) with \(a=O(x^{-3/2})\) yields \(E=O(x^{-p})\). For \(v\), the augmented energy \(F_1=\mathcal E[v,G'u]\) obeys the estimate previously proved, now with this exponent:
\[
 F_1'\le a_1 F_1-c_1 F_1^{1/\theta}+C\|G''\| E +C\|G'u\|^{2/\theta}.
\]
Indeed \(Gv=Q_d w-G'u\) and bounded \(w\) give \(F_1\le C(\|Kw\|^{2\theta}+\|G'u\|^2)\). Therefore \(F_1'=\,\) the actual augmented derivative is bounded as displayed after substituting its negative damping term. Here the two lower terms are \(O(x^{-p-5/2})\) and smaller, and \(a_1=O(x^{-3/2})\). Compare with \(A_1x^{-p}\), using \(p/\theta=p+1\), with \(A_1\) sufficiently large to absorb the finite initial bound and the faster-decaying errors. This gives \(F_1=O(x^{-p})\). For \(w\), the same proof uses \(k_2=2G'v+G''u\), \(G w=Q_d r-k_2\), and \(k_2'=2G'w+3G''v+G'''u\), giving
\[
 F_2'\le a_2 F_2-c_2' F_2^{1/\theta}
     +C(\|G''\|+\|G'''\|)(E+F_1)+C\|k_2\|^{2/\theta}.
\]
All lower terms decay faster than \(x^{-p-1}\) and \(a_2=O(x^{-3/2})\). The identical comparison proves \(F_2=O(x^{-p})\). These bounds are uniform in the actual proof projections and homogeneous in \(\|h\|_{H^4}^2\); their true infinite-geometry limits follow by weak lower semicontinuity and the earlier locally weak Sobolev/core convergence. In particular
\[
 \|u(x)\|^2+\|v(x)\|^2+\|w(x)\|^2=O(x^{-p}).
\]

We also need the higher weighted **physical** derivative estimate. Multiply the exact \(v\)-energy identity by \(x^2\) and integrate along the actual homogeneous tail. The damping term is \(2\alpha x^2\|Kw\|^2\). The total other energy derivative terms are in absolute value at most \(C[a_1 F_1+\|G''\| E]\); after multiplication by \(x^2\) these are integrable since \(p>2\). The integration by parts yields only the boundary \(x^2F_1\), which tends to zero, and \(\int 2x F_1\), which is finite precisely because \(p>2\). Thus in the true limit
\[
 \boxed{\quad \int_{x_0}^\infty x^2\|K u_{xx}\|^2dx<\infty .\quad}
\]
The original \(\int x\|K u_x\|^2\) bound also holds. The use of the larger true interpolation exponent (enabled by the smooth volume cutoff) is important here: the earlier \(\theta=2/3\) gave only \(p=2\), insufficient for this particular higher derivative integral.

## 2. Actual strengthened volume moments from the true coupled row, not separate inverses

Use the exact range identities of the full scalar transport proof. With \(Z=YV^{-1/3}\), \(J=Q^{1/2}Z^{-1}\), \(P=J^*J=Z^{-1}QZ^{-1}\), \(\mathcal C_j=J D_j J^*\) for the actual bounded finite-shift \(D_j\), and \(\mathcal B=J\mathcal R\), one has the actual \(V P\mathcal R\) bounded estimate from the preceding transport theorem. The weak output \(g_F\) of a general sufficiently regular auxiliary profile \(F=K U\) in the high scalar region obeys
\[
 q P\zeta -P D(t)P\zeta=P\mathcal R\,iU_t-P V^{-1/3} g_F,
 \quad U=J\zeta,\quad L_2 U=P\zeta,\quad q=c_4e^{4t},\quad
 D(t)=D_0+e^{2t}D_2 .
\]
These true finite-shift rows preserve all fixed positive volume moments. On \(D(V^{1/3})\) this gives the previously proved strengthened \(V^{2/3}\) moment and the true physical preimages \(g_j\) of \(\mathcal C_j U\).

For the constructed \(u\), its actual normalized mass weak output in the log scalar is
\[
 g_u=4x(\alpha K v+\widetilde g),\qquad h=K^*\widetilde g.
\]
On the homogeneous tail \(\mathcal C_j u=K^*g_j\) with the previously proved \(\|g_j\|\le C(\|v\|+\|Kv\|)=O(x^{-p/2})\). On the finite interval the same true range estimate gives Hilbert \(g_j\), with weighted scalar norms bounded by the actual \(u,u_t,g_u\) estimates.

Apply the genuine local joint row also to the derivative profile \(v\). Since \(Q_d w=Gv+G'u+h'\), its **actual normalized mass weak output** is
\[
 g_v=4x\,[\alpha K w+\widetilde{(G'u)}+\widetilde g'\,],
 \qquad K^*\widetilde{(G'u)}=G'u .
\]
The last preimage is precisely the known linear combination of the true \(g_0,g_2\) with the actual derivative coefficients of \(G\), not an assumed inverse of \(K^*\) on arbitrary vectors. The profile \(v\) is locally \(H^1\), and the actual local comparison factors follow from the bounded geometric maps as before. Thus this is a genuine local joint Hilbert output. The basic \(V^{2/3}\) range estimate now applied to \(F=K v\) gives
\[
 \|V^{2/3}K v\|\le C e^{-4t}(\|v_t\|+\|g_v\|)
 \le C\big(\|w\|+\|K w\|+\|\widetilde{(G'u)}\|
                                  +\|\widetilde g'\|\big).
\]
Consequently \(\|V^{2/3}K v\|=O(x^{-p/2})\) on the homogeneous tail, and it is controlled on the finite interval by the already proved actual derivative/forcing bounds. The original external source \(\widetilde g\) has genuine finite volume preimages, so its \(V^{2/3}\) moment is finite on the finite scalar support. It follows that
\[
 \int V^{2/3}\!g_u\text{ squared in }dt
 \ \le C\int x\,\|V^{2/3}K v\|^2 dx+\text{finite external term}
 <\infty ,
\]
where the notation on the left means \(\int\|V^{2/3}g_u(t)\|^2dt\); the tail integral is bounded by \(\int x^{1-p}dx\) with \(p>2\).

Now invert the exact joint row for \(u\) displayed at the start of this section in the **stronger \(D(V)\) graph**, not just \(D(V^{1/3})\). The true \(V P\mathcal R\) bounded estimate controls its first right term by \(C\|u_t\|\). Since \(P\) is an actual bounded finite-shift matrix on the physical lattice, it preserves that weighted graph; the second right term has \(V\)-moment controlled by \(C\|V^{2/3}g_u\|\) because \(V V^{-1/3}=V^{2/3}\). The norm of \(q^{-1} P D(t)\) on this graph is \(O(e^{-2t})\); choose the large left endpoint sufficiently far so the same exact Neumann inverse is valid uniformly, agreeing with the ordinary Hilbert inverse. Thus
\[
 \boxed{\quad
 \|V^{4/3} f(t)\|=\|V P\zeta(t)\|
 \le C e^{-4t}(\|u_t(t)\|+\|V^{2/3}g_u(t)\|)
 =O(x^{-p/2})\quad\text{on the homogeneous tail}.
 \quad}
\]
In particular \(\int\|V^{4/3} f\|^2dt\) and
\(\int\|\phi^2 V^{4/3} f\|^2dt\) are finite: on the tail the latter is proportional to \(\int\|V^{4/3} f\|^2 dx\) and \(p>1\). They are finite on the forcing interval by the same proven graph estimates and the finite-geometry smooth sources. These are actual outputs of the joint normalized mass equation; we do not infer a separately Hilbert-valued odd coefficient, or stability under arbitrary scalar multipliers (the earlier obstructions remain).

## 3. The true normalized homogeneous generator has a Hilbert row on this same domain

In the exact twice-constraint source normalization the distinct normalized homogeneous part is
\[
 G_{\rm norm}=M^{-1/2}(\pi_\phi^2-H_b)M^{-1/2}
    =\frac1{2d_e}\left[
       V^{-2/3}\pi_\phi^2
       -\kappa V^{-1/3} Q V^{-1/3}
       +\mu V^{4/3}\phi^2\right] .
\]
The geometric middle row is understood as the genuine closed \(Q^{1/2}\) form with both actual normalized volume factors. Its normalized finite-shift row coefficients grow at most \(C n^{4/3}\), because the two \(n^{-1/3}\) factors multiply the exact \(Q\) row of order \(n^2\), with bounded neighboring ratios. Hence for any \(f\in D(V^{4/3})\) the normalized row is a true Hilbert vector with norm at most \(C\|V^{4/3}f\|\). Its form equality extends by finite lattice cutoff approximation in this weighted graph (which also implies \(Q^{1/2}V^{-1/3}f\in\mathscr H\)). This does **not** require claiming the separate intermediate \(Q V^{-1/3}f\) itself is Hilbert; it is the actual normalized **weak** row that has Hilbert output. The genuine potential term is Hilbert by the above \(\phi^2V^{4/3}\) estimate.

For the full scalar kinetic term, in the unitary log half-density \(t=\log|\phi|\) coordinate its exact second derivative on either sign is
\[
 \pi_\phi^2=-e^{-2t}(\partial_t^2-2\partial_t+3/4).
\]
With \(f=K u\), \(f_t=4x K v\), \(f_{tt}=16x^2K w+16x K v\). Its leading \(e^{-2t} f_{tt}\) component therefore has physical squared integral controlled by the proved \(\int x^2\|K w\|^2 dx\); the lower derivative by \(\int\|K v\|^2dx\), and the last ordinary term by the decaying physical \(f\) norm. The finite initial scalar interval is controlled by the same genuine local Sobolev derivative estimates. Zero initial data before the forcing includes the derivative, so zero continuation creates no scalar first- or second-derivative delta. Thus \(\pi_\phi^2 f\) is a true Hilbert weak derivative in the original scalar coordinate, and multiplying \(V^{-2/3}\) is bounded. In particular the actual \(G_{\rm norm}\) weak row is Hilbert valued on the same dense constructed inputs as the full normalized mass coefficient.

## 4. Transport and simultaneous domain over the full scalar space

Use the exact previous translation \(x\mapsto X=x+c\) with \(c>0\), old profile vanishing for \(X<c+\delta\), and \(x\ge\delta>0\) on its transported support. The actual combined normalized mass output is still
\[
 g_{\rm new}(x)=\frac{x}{X}g_{\rm old}(X)+(1-\frac{x}{X})g_0(X)
             +2\sqrt{x}(1-\sqrt{x/X})g_2(X),
\]
as already proved using the true local-coefficient physical preimages. The stronger geometry estimate improves two details. First \(g_j=V^{1/3}D_j P\zeta\) now has \(V^{2/3}\) moment bounded by \(C\|V P\zeta\|=C\|V^{4/3}f\|\), since the actual \(D_j\) finite shifts preserve these weights. Thus the translated output also retains the \(V^{2/3}\) graph. Second the geometric \(V^{4/3}\) and its scalar \(\phi^2\) moment directly transport with bounded measure ratio \(X/x\) on the support and \(x\le X\). For the scalar second derivative use the compact-coordinate identity \(u_{\rm new}(x)=u_{\rm old}(X)\): its \(x\)-derivatives \(v,w\) are the same old ones, so the true scalar \(t\)-derivative weights are exactly \(4x\), \(16x^2,16x\) instead of \(4X\), \(16X^2,16X\). Their \(e^{-2t}\) factors differ by only the bounded positive ratios \(x/X\) with the corresponding powers (or its reciprocal bounded by \(1+c/\delta\)), and the strengthened \(\int X^2\|K w\|^2dX\) estimate transfers. Hence the genuine \(G_{\rm norm}\) weak Hilbert action survives the exact translation into arbitrary small or indefinite scalar intervals as well.

As before, for any compact smooth auxiliary target on either scalar half-line, translate into the positive high region and approximate its compact forcing in \(H^4\) by real or complex finite-geometry \(K^*\) preimages. The already proved homogeneous estimates and density after translation are sufficient for physical norm density of the resulting joint inputs. Each approximating member now has **both** \(a f\) and \(G_{\rm norm}f\) genuine Hilbert outputs; no convergence in the \(G_{\rm norm}\) output graph or joint graph-core claim is made (the finite external source preimage norms may grow). The same homogeneous forcing-difference estimates still give convergence in the entire a-only comparison norm for approximations of finite geometry compact scalar tests, as in the earlier damped transport theorem; the additional geometry preimage norms used for \(G_{\rm norm}\) are only required to be finite for each member. Their finite linear span and conjugates therefore furnish a dense real common Hilbert weak domain \(\mathscr D_{\rm joint}\) over the entire original scalar–volume space, not merely the high-positive auxiliary region. On it the normalized mass symmetry is the proven exact scalar boundary cancellation. The normalized homogeneous symmetry follows from the actual local real potential and scalar integration by parts on \(H^2\), and the genuine \(Q^{1/2}V^{-1/3}\) form identity with its just proved normalized Hilbert row. Thus both weak operators are symmetric there in the **original background Hilbert norm**.

## 5. Consequence for the true finite-MS-cutoff full normalized signed operator

With vacuum normal ordering chosen as in the original weak-form construction, let the perturbative Hilbert space contain the whole original Fock space, retaining all free spectators at an interaction cutoff \(R\). The exact normalized signed source has expression
\[
 C^{\rm norm}_R=G_{\rm norm}\otimes1+1\otimes H_0+
    a\otimes\sum_{\omega_k\le R}\omega_k^{-1}
                (a_k^{\dagger2}+a_k^2+2N_k).
\]
The same actual normalized mass form \(a\) appears in number and pair corrections. On \(\mathscr D_{\rm joint}\otimes_{\rm alg}\mathcal F_{\rm fin}\) each actual term is a genuine Hilbert vector: the background actions were proved above, the finite interaction sum acts ordinarily, and the true all-mode spectator \(H_0\) acts on finite occupations. More generally one can take \(\mathscr D_{\rm joint}\otimes_{\rm alg}D(H_0)\) as a domain for each fixed finite cutoff: its finite sum of \(a_k^{\dagger2},a_k^2,N_k\) is bounded from the true free number-energy graph by the elementary individual oscillator number inequalities, with an \(R\)-dependent constant. Thus the source keeps all free spectator states and arbitrary finite-mode finite-particle tests, not merely the vacuum. This is a dense real symmetric operator on the original unbounded background times the full Fock space (or the actual translation-invariant scalar-perturbation subspace with its equal sine/cos coefficients). The combined real conjugation preserves this domain and actual source action, so the closure has equal deficiency indices and has real selfadjoint extensions by the ordinary von Neumann theorem.

Thus every actual finite MS interaction cutoff has a full **noncompact** normalized background joint Hilbert-operator realization and selfadjoint extension existence, beyond both finite-background weak matrices and separated tensor-domain assumptions (the background vectors are genuinely entangled). The weak rows of the constructed minimal domain agree with the original source when paired against all original finite comparison tests; no finite geometry or scalar background replacement is part of the result. We do not claim fidelity of every new vector of an extended domain without the relevant weak-form comparison hypotheses. The mass form's own all-mode perturbation-only spectral interface is also available for a chosen true mass extension. However the ultraviolet subtraction includes \(a^2\), not known to preserve this common background domain, and the infinite conditional squeezing need not preserve the full unbounded homogeneous \(G_{\rm norm}\) graph. Neither selfadjointness of the fully dressed infinite coupled constraint, its physical unbounded lapse congruence, essential selfadjointness of the cutoffs, nor physical zero-spectrum density follows from this finite interaction-cutoff existence theorem.
