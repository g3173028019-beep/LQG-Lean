[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual normalized massive MS domain: the mass output itself has a genuine normalized homogeneous Hilbert row

The preceding original normalized mass construction supplies a dense real symmetric Hilbert-output domain for the combined even+odd background coefficient \(a\), and a dense common domain with the genuine distinct normalized homogeneous operator \(G_{\rm norm}\). The all-mode conditional Fock dressing additionally needs actual graph regularity beyond a mere common input domain. Here, using the same exact damped construction with more smooth physical forcing derivatives, we show that a dense choice of its physical inputs \(f\) has **both \(f\) and its actual mass output \(a f\) in the genuine normalized homogeneous weak Hilbert graph**. This is a one-step physical graph result. It does not assert \(a f\in D(a)\), analyticity in \(a\), or preservation of the homogeneous graph by the infinite conditional squeezing. The separate full spectral/lapse questions remain open.

## 1. Higher actual volume-edge regularity of the compact odd factor

Use the exact original compact inverse congruence \(K=(Q^{1/2}Y^{-1})^*\), \(Y\asymp V^{4/3}\), \(Z=YV^{-1/3}\asymp V\), \(H=KJ=Y^{-1}QZ^{-1}\), \(L_2=V^{1/3}K\), \(\mathcal B=J\mathcal R\), \(\mathcal R=(d_o/(4d_e))S L_2\) of the global scalar transport proof. We first sharpen the genuine \(V^{4/3}K\mathcal B\) bound when the physical input already has further true volume moment.

On the actual positive lattice the reduced coordinate of \(h\) is \(\chi_n=\sqrt n h_n\), with \(\chi_0=0\), edge weight \(w_n=n+1/2\), and flux \(b_n=w_n(\chi_{n+1}-\chi_n)\). The exact source rows are
\[
 (Qh)_n=c\sqrt n(b_{n-1}-b_n),\qquad
 (\Lambda_0h)_n=i\sqrt c\sqrt n\,(b_n/w_n+b_{n-1}/w_{n-1}).
\]
We claim \(\overline{\Lambda_0}\) maps \(D(Q)\) into \(D(Q^{1/2})\) with
\[
 \|Q^{1/2}\overline{\Lambda_0}h\|
 \le C(\|Qh\|+\|Q^{1/2}h\|).
\]
On finite \(h\), the reduced output coordinate is
\(\eta_n=\sqrt n(\Lambda_0h)_n=i\sqrt c\,n(b_n/w_n+b_{n-1}/w_{n-1})\).
The two coefficient sequences \(n/w_n,n/w_{n-1}\) are bounded and have neighboring differences \(O(n^{-2})\) (the first physical endpoint is handled separately with fixed coefficients). Therefore the actual adjacent difference of \(\eta\) is bounded by \(C(|b_{n+1}-b_n|+|b_n-b_{n-1}|+n^{-2}(|b_n|+|b_{n-1}|))\). Its weighted squared sum is controlled by \(\sum_{n\ge1}n|b_n-b_{n-1}|^2+\sum_{n\ge0}|b_n|^2/w_n\), which are exactly the squared \(Q\) and \(Q^{1/2}\) norms up to fixed genuine constants. The zero lower endpoint contributes the same finite estimate. Approximate in the true \(Q\) graph by its finite core, use the original \(\|\Lambda_0h\|\le C\|Q^{1/2}h\|\) bound and closedness of \(Q^{1/2}\), proving the displayed graph assertion. In particular, for \(y\in D(Q^{1/2})\cap D(Q^{-1/2})\), \(Q^{-1/2}y\in D(Q)\), so
\[
 S y=Q^{-1/2}R y\in D(Q),\quad
 Q S y=Q^{1/2}R y,\quad
 \|QS y\|\le C(\|Q^{1/2}y\|+\|y\|).
\]
This uses the actual central \(S\) inverse theorem and not a new inverse choice. It does not give any extra positive volume moment of \(S y\), which remains excluded for positive-volume-moment input.

We also strengthen the earlier local bound on \(QZ^{-1}\):
\[
 h\in D(Q)\quad\Longrightarrow\quad
 V Q Z^{-1}h\in\mathscr H,\qquad
 \|VQZ^{-1}h\|\le C(\|Qh\|+\|Q^{1/2}h\|+\|h\|).
\]
Here \(Z^{-1}_n=z_n\asymp n^{-1}\); its actual inverse-volume formula has a smooth positive interpolation with \(z'=O(n^{-2}),z''=O(n^{-3})\). This follows by ordinary differentiation of the source's displayed positive cube-root difference (or its uniform binomial expansion with differentiated remainder at large \(n\)); the finite initial rows need only fixed constants. On finite \(h\), split \(VQZ^{-1}=VZ^{-1}Q+V[Q,Z^{-1}]\). The first factor \(VZ^{-1}\) is bounded. The reduced commutator row before multiplying by \(V_n\) is
\[
 c\sqrt n \left[
       w_n(z_n-z_{n+1})\chi_{n+1}
       +w_{n-1}(z_n-z_{n-1})\chi_{n-1}\right].
\]
The two coefficients are \(O(n^{-1})\); their **sum** is \(O(n^{-2})\) by Taylor's theorem with the actual opposite leading derivatives. Subtract \(\chi_n\) in each neighbor term, retaining that sum multiplying \(\chi_n\). Multiplication by \(V_n\asymp n\) makes the difference terms bounded by \(C\sqrt n\) times the adjacent edge gradients, while the local term is bounded by \(C|h_n|\). Thus the exact weighted commutator is bounded in the actual \(Q^{1/2}\) graph. Extending from finite \(h\) in the \(Q\) graph is legitimate: the earlier unweighted \(QZ^{-1}\) energy estimate gives convergence to \(QZ^{-1}h\) by closedness, and the new weighted images converge by closedness of \(V\). This proves the claimed genuine domain and bound.

Now \(K\mathcal B=H\mathcal R=Y^{-1}QZ^{-1}\mathcal R\), and \(V^{7/3}Y^{-1}\asymp V\). For \(f=Ku\) with \(V^{4/3}f\) Hilbert, \(y=L_2u=V^{1/3}f\in D(V)\subset D(Q^{1/2})\). Also \(Q^{-1/2}y=C'K u\) always exists genuinely. Apply the two preceding bounds to \(S y\) and the known bounded \(S L_2\) action. We obtain the improved exact estimate
\[
 \boxed{\quad
 \|V^{7/3}K\mathcal B u\|
       \le C(\|V^{4/3}f\|+\|u\|).
 \quad}
\]
This is a genuine weighted graph implication from the actual difference rows, not a high-frequency principal-symbol approximation.

## 2. Actual damped solution derivatives have \(V^2\) moments and better decay

Use exactly the real damped positive-region equation of the earlier full common-domain construction:
\[
 Q_d u_x=G(x)u+h,\qquad Q_d=i\mathcal B-\alpha W,\quad
 G(x)=c_4I-JD_x J^*>cI,\quad
 h=K^*\widetilde g
\]
with \(x=e^{4t}/4\), \(\alpha>0\), compact smooth finite-geometry physical forcing \(\widetilde g\), and zero left data. We may take arbitrarily many *fixed finite* scalar derivatives of this forcing, which is enough below. The previous true interpolation with \(\theta=7/10\) gives baseline decay squared \(O(x^{-7/3})\) for all finitely many required auxiliary derivatives: differentiate the finite proof equations \(j=0,\ldots,8\), with forcing \(h_N^{(j)}+\sum_{l=1}^j\binom jl G_N^{(l)}u_N^{(j-l)}\); its derivative has the current \(u_N^{(j)}\) only with integrable \(G'\), lower derivatives already bounded. The exact augmented energy and uniform Gronwall apply, taking the smooth forcing through enough derivatives (e.g. \(H^{10}\)). Then successively the same homogeneous-tail scalar energy comparison gives \(O(x^{-7/3})\) squared decay for derivatives through \(j=8\), using the uniform next derivative bound at each stage, and \(G^{(l)}=O(x^{-l-1/2})\), \(l\ge1\). This is the same actual damping proof, with a fixed larger finite derivative order; no analytic-vector estimate or unbounded derivative iteration is claimed. Pass to the original full geometry by the prior weak Sobolev compactness and uniqueness.

Let \(F_j=K u^{(j)}\), where derivatives in this section are in \(x\). The exact direct physical equation of the homogeneous graph-density note gives
\[
 (c_4 I-\mathcal A_x) F_j
   = iK\mathcal B u^{(j+1)}-\alpha KK^* F_{j+1}
      -K h^{(j)}+\sum_{l=1}^j\binom jl\mathcal A_x^{(l)} F_{j-l}.
\]
The actual \(\mathcal A_x=H D_x V^{1/3}\) is fixed finite-shift bounded on each fixed volume weight with norm \(O_s(x^{-1/2})\); each nonzero derivative row decays \(O_s(x^{-l-1/2})\). Its inverse with \(c_4 I\) is valid uniformly on every finitely many weights used here by taking the large left endpoint sufficiently far. \(K h^{(j)}=KK^*\widetilde g^{(j)}\) has finite geometry, hence every weighted norm finite on the compact forcing interval. \(KK^*\) is the true finite-shift row gaining \(2/3\) volume moment.

Apply the equation first in \(D(V^{2/3})\) successively in \(j\le7\), using the already bounded \(V^{4/3}K\mathcal B\) and unweighted \(F_{j+1}\); the lower derivative terms are handled in increasing \(j\). Then apply in \(D(V^{4/3})\) for \(j\le6\), using the already obtained \(2/3\) moment of \(F_{j+1}\). Finally apply in \(D(V^2)\) for \(j\le5\), using the **new** \(V^{7/3}K\mathcal B\) bound on \(u^{(j+1)}\) (with its just obtained \(F_{j+1}\) \(4/3\) moment), and the \(2/3\) gain of \(KK^*\) on that same weighted \(F_{j+1}\). Each step is in the true closed weighted space, with its bounded inverse agreeing with the ordinary Hilbert inverse; no weighted approximation of the auxiliary spectral projections is assumed. This is a bootstrap on the exact full infinite-geometry solution already obtained. On the homogeneous tail the same \(O(x^{-7/3})\) squared decay passes through each of these weighted estimates; on the finite forcing interval all terms have finite bounds. In particular
\[
 \sup_x\|V^2 F_j(x)\|<\infty,\qquad j=0,\ldots,5.
\]

This gives a stronger damping interpolation on these actual solutions. For any \(s>1/3\), \(Q^{-1/2} V^{-(s-1/3)}\) is bounded (indeed Hilbert--Schmidt): the true Green diagonal gives
\(\sum_n V_n^{-2(s-1/3)}(2h_n^{(0)}/cn)<\infty\), with \(h_n^{(0)}=O(\log n)\). The actual \(C'\) closure therefore has \(\|C'f\|\le C_s\|V^s f\|\) on this weighted space (finite cutoffs approximate there). Thus
\[
 \|\mathcal B y\|\le C_s \|V^s K y\|
          \le C_s \|K y\|^{1-s/2}\|V^2 K y\|^{s/2}
\]
whenever the latter moment exists, by exact scalar multiplication interpolation. Choose \(s=4/11>1/3\), so \(\theta=9/11\). On each actual derivative \(y=u^{(j+1)}\), \(j\le4\), the second norm is uniformly bounded by the preceding exact bootstrap. Consequently the previous damping energy proof repeats **on the exact solution**, not on spectral proof projections which need not preserve this weight: the local auxiliary derivatives are Hilbert Sobolev functions, \(Q_d\) bounded, so its augmented energy derivative identities hold directly by differentiation. The negative physical dissipation is still exact. For the first energy \(E\), \(Gu=Q_d u_x\) on the tail implies \(E\le C\|K u_x\|^{2\theta}\) and the same Gronwall/power comparison yields squared decay \(O(x^{-p_1})\) with \(p_1=\theta/(1-\theta)=9/2\). For derivatives \(j=1,\ldots,4\), \(G u^{(j)}=Q_d u^{(j+1)}-k_j\) with \(k_j=\sum_{l=1}^j\binom jl G^{(l)}u^{(j-l)}\). The preceding derivative augmented energy has \(F_j^\mathrm{en}\le C(\|K u^{(j+1)}\|^{2\theta}+\|k_j\|^2)\). Already improved lower derivatives and the \(G^{(l)}\) bounds give a decaying inhomogeneous remainder \(O(x^{-p_1-5/2})+O(\|k_j\|^{2/\theta})\) in \(F_j^\mathrm{en}{}'\le a_j F_j^\mathrm{en}-c_j(F_j^\mathrm{en})^{1/\theta}+\) remainder, with \(a_j=O(x^{-3/2})\). This is faster than \(x^{-p_1-1}\); comparison with a sufficiently large constant times \(x^{-p_1}\) works as before. Thus the actual auxiliary derivatives through order four have improved squared decay \(O(x^{-9/2})\).

Repeat the preceding physical weighted bootstrap with this improved rate: \(2/3\) for \(j\le3\), \(4/3\) for \(j\le2\), \(2\) for \(j\le1\). These are bounds for the very same actual constructed solutions, now all with improved squared \(O(x^{-9/2})\) tails. We also require the physical third derivative estimate. Multiply the exact augmented energy identity for \(w=u_{xx}\) by \(x^4\). It contains the damping \(2\alpha x^4\|K u_{xxx}\|^2\). Its positive time-coefficient and lower-derivative terms in absolute value are at most \(C[a_j F_j^\mathrm{en}+(\|G''\|+\|G'''\|)(E+F_1^\mathrm{en})]\) as above, which after multiplication by \(x^4\) are integrable at \(p_1=9/2\). Integration by parts leaves \(x^4 F_2^\mathrm{en}\to0\) and \(\int 4 x^3 F_2^\mathrm{en}<\infty\). Thus
\[
 \boxed{\quad
   \int_{x_0}^\infty x^4\|K u_{xxx}\|^2 dx<\infty .
 \quad}
\]
Uniform estimates on the finite interval are immediate from its local Sobolev derivatives. Constants here may depend on the genuine finite physical forcing's high geometry and scalar norms; this strengthens individual output graphs, not a new homogeneous graph-approximation rate.

## 3. The physical mass output has a genuine normalized homogeneous Hilbert action

In the original log coordinate the actual mass output is \(g=a f=4x(\alpha F_1+\widetilde g)\). On the homogeneous tail \(g=4\alpha xF_1\). Since \(F_1\) has improved \(V^2\) squared decay \(O(x^{-9/2})\), the actual \(\int\|V^{4/3}g\|^2dt\) and \(\int\|\phi^2 V^{4/3}g\|^2dt\) converge (the latter is controlled by \(\int x^2\|V^{4/3}F_1\|^2dx\), finite since \(9/2>3\)). All finite external forcing terms have actual finite geometry and smooth scalar coefficients. Consequently the real normalized local geometric row \(V^{-1/3} QV^{-1/3}\), whose exact finite-shift coefficients are \(O(V^{4/3})\), and the normalized homogeneous quadratic scalar potential both have Hilbert output on \(g\).

For the actual scalar second derivative, on that tail
\[
 g_t=16\alpha(xF_1+x^2F_2),\qquad
 g_{tt}=64\alpha(xF_1+3x^2F_2+x^3F_3).
\]
The true half-density operator is \(\pi_\phi^2=-e^{-2t}(\partial_t^2-2\partial_t+3/4)\). The leading \(e^{-2t}x^3F_3\) squared physical integral is exactly of the already controlled type \(\int x^4\|K u_{xxx}\|^2 dx\); the lower terms require only \(\int( \|F_1\|^2+x^2\|F_2\|^2)dx\), finite by improved decay. Thus the actual \(\pi_\phi^2 g\) is Hilbert, with no boundary delta because the original forcing and all the necessary derivatives vanish at the left cutoff before the forcing. All finite scalar interval estimates follow from the actual local high derivative Sobolev bounds. It follows that
\[
 G_{\rm norm}g=\frac1{2d_e}
  (V^{-2/3}\pi_\phi^2 g-\kappa V^{-1/3}QV^{-1/3}g
          +\mu\phi^2V^{4/3}g)
\]
has a true Hilbert representative of the original normalized homogeneous weak row. As in the preceding common-domain theorem, the middle actual normalized weak row is Hilbert by its local coefficient estimate; we do not separately assume the intermediate unbounded operator \(QV^{-1/3}\) acts.

## 4. Transport of this additional graph and physical density

Apply the exact coordinate transport \(x\mapsto X=x+c\) to reach arbitrary compact targets away from zero scalar. The established mass output identity uses \(g_{\rm old}\) and \(g_j=V^{1/3}D_jV^{1/3}f\), \(j=0,2\), with their bounded scalar coefficients displayed in that original transport note. Now each \(g_j\) has the stronger homogeneous geometric moments just proved for \(g\): its actual local row has coefficients \(O(V^{2/3})\), so
\(\|V^{4/3}g_j\|\le C\|V^2 f\|\), with decay \(O(x^{-9/4})\) in norm. With the scalar potential factor their squared integrability follows at once. For the scalar kinetic weak term, \(V^{-2/3}g_j=V^{-1/3}D_jV^{1/3}f\) is a fixed bounded finite-shift geometry row on \(f\) which commutes with scalar differentiation. Thus \(V^{-2/3}\pi_\phi^2 g_j\) is Hilbert by the already established genuine \(\pi_\phi^2 f\) estimate, as is its lower derivative. The corresponding first form derivative \(V^{-1/3}\pi_\phi g_j\) is controlled by the actual \(V^{1/3}\pi_\phi f\) graph. In this step we claim the actual *normalized weighted* scalar Hilbert weak row, not necessarily the unweighted scalar second derivative of \(g_j\).

On the support \(x\ge\delta>0\) all three actual scalar transport multipliers, and their first two derivatives in the original scalar coordinate, are bounded; this follows directly from \(x/X\), \(1-x/X\) and \(2\sqrt{x}(1-\sqrt{x/X})\) with fixed \(c\), \(X=x+c\), by their compact-away-zero smoothness and decaying large-\(x\) derivatives. All transformed derivatives of old profiles use only bounded \(x/X\) ratios when comparing the actual scalar second derivative weights (the extra first derivative terms have the already controlled norms). The measure ratio \(X/x\) is uniformly bounded on the stated support. Thus the full translated actual output \(g_{\rm new}=a f_{\rm new}\) also has genuine \(G_{\rm norm}\) Hilbert weak output. No stronger \(\phi=0\) trace is asserted.

The dense-control argument for the original \(f\)'s is unchanged: for each true compact auxiliary target on either half-line translate it up, approximate its damped forcing in the finitely many needed Sobolev norms by compact smooth finite-geometry physical preimages in \(K^*\), and use the original global physical-norm homogeneous estimates for the resulting actual solution difference. Then translate back. Each approximant separately has the improved graphs established here; no uniformly bounded improved forcing-preimage geometry norm or convergence of the \(a f\) outputs is required for this density conclusion.

We obtain a dense choice of genuine real symmetric-domain vectors on the entire original background Hilbert space for which both \(f\) and its actual normalized mass output \(a f\) have Hilbert outputs of the original normalized homogeneous weak operator. This is a one-step regularity result for the **actual** mass operator, independent of how its eventual selfadjoint extension is chosen on the extra domain. It does not show \(a f\) is itself a mass-domain vector: on the old homogeneous tail \(a f=4\alpha x K u_x\), whereas \(K u_x\) has a genuine local mass weak output by the differentiated divided-\(x\) equation. The earlier scalar multiplier obstruction is precisely a warning against assuming that multiplying such a stronger-volume local joint-output vector by \(x\) preserves the mass domain. Hence no claim \(a^2 f\) exists, no analytic-vector theorem, no automatic conditional high-mode squeeze \(G\)-graph invariance, and no full ultraviolet coupled-operator selfadjointness is made.
