[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original massive MS normalized coefficient: dense actual local joint weak-output domain at large scalar field

The true combined normalized gauge-invariant massive MS coefficient of arXiv:1503.03907v2 has no simple geometry--scalar compact-profile tensor operator domain, even allowing nonfinite geometry. The previous exact compact inverse congruence reduced its true mass weak form to
\[
 f=K u,\qquad
 L u=i\mathcal B u'+\mathcal C(t)u,\qquad
 \mathcal C(t)=\mathcal C_0+e^{2t}\mathcal C_2-c_4e^{4t}I,
\]
on either scalar half-line with \(t=\log|\phi|\). All coefficients here are the actual bounded geometry factors of that proof, \(\mathcal B\) compact selfadjoint injective, \(K\) compact injective dense-range, \(c_4>0\). Physical Hilbert output \(g\) means \(Lu=K^*g\), not just auxiliary \(L^2\) output. Here give a positive construction of a **dense local physical joint weak-output domain** on every finite scalar interval entirely in the sufficiently large-\(|\phi|\) region. These are genuinely correlated all-volume scalar--geometry vectors with actual weak Hilbert output of the combined even and odd source. Their *right endpoint is not fixed*. This is not a selfadjoint operator (or a global operator domain with zero continuation) on the entire original scalar line.

## 1. True initial-value solution with estimates independent of small odd eigenvalues

Choose any bounded interval \(I=(a,b)\) of the actual log scalar, with \(-\mathcal C(t)=H(t)\ge c I\) on its closure, \(c>0\), guaranteed for sufficiently large \(a\) by the actual \(-c_4 e^{4t}\) identity term. Write all Hilbert-valued functions below on the original infinite geometry space. Let \(h\in H^2(I;\mathscr H_{\rm grav})\) vanish on a neighborhood of the left endpoint. We prove the genuine equation
\[
 i\mathcal B u'=H(t)u+h(t),\qquad u(a)=0
\]
has a unique \(u\in H^1(I;\mathscr H_{\rm grav})\), with
\(\|u\|_{H^1(I)}\le C_I\|h\|_{H^2(I)}\).
The estimate does not divide by the arbitrarily small eigenvalues of \(\mathcal B\).

Take increasing finite spectral projections \(P_N\) onto eigenvectors of the actual compact selfadjoint injective \(\mathcal B\); their union is dense because its true kernel is zero. \(\mathcal B_N=P_N\mathcal B P_N\) is invertible on that finite subspace, but its inverse will not enter the estimates. For \(H_N=P_N H P_N\), \(h_N=P_N h\) solve the finite ordinary initial-value equation \(i\mathcal B_N u_N'=H_N u_N+h_N\), \(u_N(a)=0\). This finite projection is just an approximation for the proof of the original unbounded physical Hilbert construction, not a projected background definition of the mass. \(H_N\) has the same positive lower bound \(c\), and the two operator-norm derivative bounds of \(H(t)\) on the fixed interval are uniform in \(N\).

For any such ordinary solution \(v\) with forcing \(k\) define
\[
 \mathcal E[v,k](t)=
   \langle v,H_N v\rangle + 2\Re\langle v,k\rangle +A\|k\|^2,
\]
where \(A\) is one fixed sufficiently large real constant (e.g. \(A>2/c+1\)). The elementary Young inequality gives lower bound \(c\|v\|^2/2+\|k\|^2\) and upper bound \(C_I(\|v\|^2+\|k\|^2)\). The exact derivative is
\[
 \mathcal E'[v,k]=
 \langle v,H_N'v\rangle+2\Re\langle v,k'\rangle+
 2 A\Re\langle k,k'\rangle .
\]
Indeed \(H_Nv+k=i\mathcal B_N v'\) gives zero real pairing against \(v'\), by actual selfadjointness of \(\mathcal B_N\). Thus
\[
 |\mathcal E'[v,k]|\le C_I\big(\mathcal E[v,k]+\|k'\|^2\big),
\]
uniform in \(N\), without any estimate of \(\mathcal B_N^{-1}\). Apply this first to \(v=u_N,k=h_N\). Their zero initial data give uniform \(\sup_I\|u_N\|^2\le C_I\|h'\|_{L^2}^2\).

Now differentiate the *actual* finite ordinary equation once. \(v_N=u_N'\) obeys the same equation with \(k_N=H_N' u_N+h_N'\); both \(v_N(a),k_N(a)\) are zero since the forcing vanishes near the left endpoint. \(k_N'=H_N''u_N+H_N' v_N+h_N''\), so
\[
 \|k_N'\|^2\le C_I(\|u_N\|^2+\|v_N\|^2+\|h_N''\|^2).
\]
Apply the same energy estimate to \(v_N,k_N\), absorb \(\|v_N\|^2\) by the positive energy, and use the preceding uniform bound for \(u_N\). Integral Gronwall gives \(\sup_I\|u_N'\|^2\le C_I\|h\|_{H^2}^2\). These differentiations are justified even for \(H^2\) forcing by the finite-dimensional Sobolev ODE regularity or smooth approximation preserving zero near the left endpoint. We have proved the uniform \(H^1\) estimate.

Take a weak \(H^1\) subsequence; the trace \(u(a)=0\) persists by continuous Hilbert-valued Sobolev trace. Since \(P_N\to I\) strongly, testing the original finite equations against any actual smooth compact Hilbert-valued test and using the bounded genuine \(\mathcal B,H(t)\) yields the true \(i\mathcal B u'=H u+h\) identity in ordinary \(L^2(I)\). In this genuine equation uniqueness follows by the same positive energy for the zero-forcing difference \(w\in H^1\), since \(\langle w,H(t)w\rangle'=\langle w,H'(t)w\rangle\) and its initial value is zero. Hilbert-valued \(H^1\) and norm-smooth \(H\) justify this energy identity directly. Thus the solution is independent of subsequence and the uniform estimate passes by weak lower semicontinuity. Linearity and uniqueness also prove stability in \(H^1\) for differences of two \(H^2\) forcings vanishing near the left endpoint.

## 2. Positive actual physical Hilbert output and density on the interval

In particular take \(h=K^*g\), where \(g\in C_c^\infty(I;\mathscr H_{\rm grav})\) is an ordinary original physical Hilbert source. \(K^*\) is the actual bounded geometry map, so the preceding construction applies. For the resulting \(u\in H^1(I)\) set \(f(t)=K u(t)\). It satisfies every necessary weak normalized *mass* form factor on this bounded scalar interval: \(T_1 f=u\), the bounded true even factors \(T_0f=L_0u\), \(Vp f=L_1u\), \(V^{1/3}f=L_2u\), and the true \(C'f=(C'K)u\); the scalar derivative of \(u\) is \(L^2\) and conversion from log variable to the actual \(\phi\) derivative has bounded smooth coefficients on this compact half-line interval. The combined inverse form factor is exactly \(\kappa L_0u-\mu e^{2t}u\), and both original symmetrized odd weak factors are consequently defined. This supplies an actual vector on the normalized mass comparison graph (not automatically the stronger homogeneous-\(G\) graph, which is a separate requirement).

The exact congruence identity of the preceding compact reduction gives
\[
 Lu=K^*g,\qquad
 q_a(\xi,f)=\langle \xi,g\rangle
\]
for every original finite-geometry compact scalar test \(\xi\) inside \(I\), after the actual unitary log scalar change. Thus \(g\) is a bona fide Hilbert output of this original full even+odd normalized mass weak form **locally**. No separated coefficient Hilbert action is required. The nonzero result is immediate: if \(g\ne0\), the genuine injectivity of \(K^*\), the equation, and injectivity of \(K\) ensure \(u,f\ne0\). All volume modes are present in this limit. There was no frozen scalar approximation.

Moreover these actual local-output vectors are dense in the physical Hilbert space \(L^2(I;\mathscr H_{\rm grav})\), with its **original** Hilbert norm, not the auxiliary inverse-congruence norm. Take an arbitrary auxiliary \(u_0\in C_c^\infty(I;\mathscr H_{\rm grav})\). Its true \(h_0=i\mathcal B u_0'+\mathcal C(t)u_0\) is a smooth compact Hilbert-valued forcing in \(H^2\) supported away from the left endpoint, and its true initial-value solution is \(u_0\) by uniqueness. As \(K^*\) has dense range, choose increasing finite-dimensional subspaces spanned by vectors of that range with dense union, and their orthogonal projectors \(E_j\to I\) strongly. Then \(h_j=E_j h_0\to h_0\) in \(H^2(I)\) (differentiate the fixed bounded geometry projections, and use dominated convergence). Each \(h_j=K^*g_j\) for an actual smooth compact physical source \(g_j\): for a finite chosen basis of \(E_j\) select its fixed geometric preimages under \(K^*\), and apply to the smooth scalar coefficients of \(E_jh_0\). This is finite geometry span only for the chosen physical *source*, never a geometry truncation of the resulting solution.

The uniform solution stability just proved gives \(u_j\to u_0\) in \(H^1\), and thus \(f_j=K u_j\to K u_0\) in the physical Hilbert norm. Each \(f_j\) has the actual joint mass weak output \(g_j\) on \(I\). The vectors \(K u_0\) as \(u_0\) varies over this compact smooth class are dense in the true physical \(L^2(I)\) by the dense range of \(K\). Hence this construction establishes a genuine dense local-output domain with zero left initial datum in the transformed coordinate. The \(g_j\) need not remain Hilbert-norm bounded, so this is a norm-density conclusion, not a full physical graph-core theorem.

## 3. Precise endpoint and global limitations

The finite interval is a tool for solving the true local differential equation. The constructed \(u\) has \(u(a)=0\), but generally \(u(b)\ne0\). If one extends \(u\) (and therefore \(f\)) by zero across the right endpoint, the distributional weak mass row contains the genuine term \(-i\mathcal B u(b)\delta_b\) in the transformed equation. Injectivity of the true \(\mathcal B\) means it vanishes only for the additional exact terminal condition \(u(b)=0\). The proof does not impose or solve that condition. In particular it gives neither a compact-scalar **global** joint-output domain by zero extension, nor selfadjointness of the local one-sided domain (its endpoint boundary form need not vanish at \(b\)), nor equality of global physical deficiency indices. Approximation of a compact auxiliary profile by these solutions gives \(u_j(b)\to0\) by the \(H^1\) estimate, but that is not the exact boundary condition for an actual global Hilbert weak row, and the physical sources can have growing norm. Treating these endpoint errors as exact zero would improperly infer the desired global operator domain.

This is a constructive local advance for the original fully joint normalized mass coefficient, including its nonfinite geometry and singular nonlocal inverse form. The next missing positive step is to realize enough domain vectors with genuine global scalar boundary compatibility, e.g. by exact terminal control or actual matching into solutions of the original neighboring scalar regions, in a way that retains a Hilbert source and the physical weighted domain. Only then could one attempt a densely defined global symmetric mass operator and its extension theory; the subsequent unbounded joint homogeneous/perturbation realization remains another distinct task.
