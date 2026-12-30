[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual scalar-multiplied odd MS coefficient: selfadjoint extensions exist, and original sign symmetries do not select one

For the original massive gauge-invariant hybrid quantization [arXiv:1503.03907v2, Eq. (61a)](https://arxiv.org/html/1503.03907v2#S6), the geometric volume sandwich \(A=V^{2/3}Q^{-1/2}\Lambda_0 Q^{-1/2}V^{2/3}\) on its full literal domain was proved [densely defined and symmetric](hybrid-gauge-invariant-odd-dense-domain.md), [dense-range and non-ESA](hybrid-gauge-invariant-odd-not-essentially-selfadjoint.md), with a genuine nonzero imaginary-part adjoint witness from its inverse. Its own deficiency indices remain unclassified. The *actual published coefficient*, however, includes the signed scalar multiplier \(\phi\), and the original constraint symmetrizes it with \(\pi_\phi\). These two facts make a genuine difference to extension existence. We now prove selfadjoint extension existence, nonuniqueness, and failure of the original scalar parity/reality sign symmetries alone to select an extension for the literal scalar-multiplied coefficient. We also establish selfadjoint extension existence and ambiguity for the actual symmetrized odd scalar-differential term when considered separately. No full signed interacting constraint extension is inferred.

## 1. True adjoint witness from the geometry inverse

Let \(B=A^{-1}\) on the dense original range of \(A\). The preceding non-ESA proof derived for every finite output \(b\) an explicit \(B_{\rm diss}^{\rm fin}b\) with
\[
 \langle g,B_{\rm diss}^{\rm fin}b\rangle=\langle B g,b\rangle
 \quad(g\in D(B)),\qquad
 \Im\langle b,B_{\rm diss}^{\rm fin}b\rangle=-\sqrt c\,|L(b)|^2 .
\]
Here the lower-volume parity functional \(L\) is nonzero at each odd finite site, by the true positive resolvent bound. This cross identity on the entire literal inverse domain proves directly that \(b\in D(B^*)\), \(B^*b=B_{\rm diss}^{\rm fin}b\). For one such odd site choose \(b\) with nonzero \(L(b)\), and put \(u=B^*b\). The original \(A\) is dense-range and injective, so the swap of the two coordinates in its graph and the adjoint graph identity show that \(B^*=(A^*)^{-1}\) (equivalently their adjoint relations are inverses; both relevant adjoint inverse kernels are zero by density). Thus \(u\in D(A^*)\) and \(A^*u=b\). In particular
\[
 \Im\langle u,A^*u\rangle
 =-\Im\langle b,B^*b\rangle=\sqrt c\,|L(b)|^2>0 .
\]
This is a true witness of the original maximal adjoint, not a finite-matrix imaginary eigenvalue or an assumed deficiency state.

## 2. The original \(\phi A\) coefficient includes a sign-changing scalar sector

Work on the true homogeneous Hilbert space \(\mathcal H_{\rm grav}\otimes L^2(\mathbb R,d\phi)\) of the paper. Its actual odd coefficient is
\[
 \theta_o=d_o \phi A,\qquad d_o=4\sqrt{12\pi G}\gamma m^2/l_0>0
\]
for the specified \(m>0\) and standard positive Barbero–Immirzi parameter. Use the literal ordered domain, where the geometry \(A\) and the final scalar multiplier act, or the maximal pointwise multiplication variant with Hilbert output; the following argument applies to either. The operator is dense by the earlier actual dense-domain proof for \(A\) and tensoring with scalar Schwartz functions. It is symmetric by the direct-integral fiber pairing with a real multiplier. No density of the even/odd joint domain is assumed; this is this coefficient in isolation.

Take \(u\) from §1 and a normalized real smooth scalar bump \(\psi\) compactly supported in \(\phi>0\). The vector \(U=u\otimes\psi\) belongs to \(D(\theta_o^*)\), with \(\theta_o^* U=d_o (A^*u)\otimes(\phi\psi)\). Indeed for any vector in the full literal domain, its almost-everywhere geometry fiber belongs to \(D(A)\); pairing against \(u\) moves the true adjoint \(A^*\) on the fiber and the scalar multiplier can be moved to the compact \(\psi\). The resulting functional has the genuine Hilbert vector just displayed as representative and is bounded by its ordinary norm. The same proof works for the pointwise domain when \(A\) is only multiplied jointly by \(\phi\). Thus
\[
 \Im\langle U,\theta_o^* U\rangle
 =d_o\Big(\int\phi|\psi(\phi)|^2d\phi\Big)
             \Im\langle u,A^*u\rangle>0.
\]
Therefore the original scalar coefficient is **not ESA**, as its entire adjoint is not symmetric.

Nevertheless it has equal deficiency indices. The scalar parity \(P_\phi\) acts unitarily by \((P_\phi F)(\phi)=F(-\phi)\); the full ordinary complex conjugation \(C\) is antiunitary. The geometry \(Q,V\) have real rows/functions and the true \(\Lambda_0\) imaginary row changes sign under the geometric conjugation. These properties extend to the original literal domain, including the actual scalar multiplier. Consequently
\[
 P_\phi\theta_o P_\phi=-\theta_o,\qquad
 C\theta_o C=-\theta_o,\qquad CP_\phi=P_\phi C .
\]
These are exact on the literal coefficient's whole domain and extend to its closure and adjoint by bounded conjugation. Unlike geometry conjugation alone, the first relation is **linear**: it maps the positive deficiency space \(\mathcal K_+=\ker(\theta_o^*-i)\) onto the negative space \(\mathcal K_-=\ker(\theta_o^*+i)\) unitarily. Equivalently, the antiunitary involution \(P_\phi C\) commutes with \(\theta_o\). Thus the deficiency indices are equal. By the non-ESA witness above both are nonzero. The actual scalar-multiplied coefficient therefore admits selfadjoint extensions and is not uniquely determined by its literal ordering.

The original sign symmetries alone cannot select one. The von Neumann domain formula gives at least the two different selfadjoint extensions corresponding to the two unitaries
\[
 U_\pm:\mathcal K_+\longrightarrow\mathcal K_-,
 \qquad U_\pm=\pm P_\phi|_{\mathcal K_+}.
\]
Their domains are \(D(\overline{\theta_o})\dotplus\{u\pm P_\phi u:u\in\mathcal K_+\}\), with adjoint action \(\overline{\theta_o}\) on the common closure core and \(i u\mp iP_\phi u\) on these graph vectors. They are distinct because the deficiency space is nonzero. For either sign, \(P_\phi\) maps the graph vector back to the same graph (with \(u\) replaced by \(\pm u\)) and the extended generator remains anticommuting with \(P_\phi\). Complex conjugation \(C\) preserves each deficiency space individually, because it is antiunitary and anticommutes with the operator; it commutes with \(P_\phi\), and the graph sign is real. Thus each extension also retains the original anticommutation with \(C\). These are two different selfadjoint realizations retaining both original sign symmetries, not merely arbitrary symmetry-breaking extensions.

**Important physical limitation:** these explicit deficiency identifications can mix the positive and negative scalar half-lines. We have not shown that either realization strongly commutes with \(\phi\) multiplication, or admits a pointwise decomposition over the scalar observable. If one demands such a scalar-local realization of the coefficient, one still needs the geometry operator \(A\)'s own extension data. In fact a genuinely decomposable selfadjoint extension of \(\phi A\) would require a selfadjoint realization extending \(A\) in almost every nonzero scalar fiber. Equality of the full scalar-tensor deficiency indices does not prove that stronger statement. We also do not select either extension as physical.

## 3. The true symmetrized odd scalar term of the constraint has the same existence/ambiguity

The actual signed global constraint of Eqs. (42)–(43) uses 
\[
 T_o=(\theta_o\pi_\phi+\pi_\phi\theta_o)/2,\qquad \pi_\phi=i\partial_\phi
\]
before its other geometric/Fock factors. On the intersection of the two literal product domains, \(T_o\) is a densely defined symmetric operator: true \(A\)-domain geometry vectors tensored with scalar Schwartz functions are included. The symmetric order is essential. Formally this is \(d_o A D_\phi\), with \(D_\phi=i(\phi\partial_\phi+1/2)\), but we do not replace its original literal product-intersection domain by a larger formal tensor domain in this argument.

Complex conjugation \(C\) anticommutes with both actual \(\theta_o\) and \(\pi_\phi\), preserves both product domains, and hence commutes with their symmetric sum. It is an antiunitary involution, so the deficiency indices of \(T_o\) are equal. To see they are nonzero, take the same \(u\in D(A^*)\) from §1. For a normalized scalar profile
\[
 \psi_\tau(\phi)=e^{-i\tau\log\phi}\chi(\phi),\qquad
 \chi\in C_c^\infty((0,\infty),\mathbb R),\quad \|\chi\|=1,\quad \tau>0,
\]
the actual scalar dilation expectation is \(\langle\psi_\tau,D_\phi\psi_\tau\rangle=\tau\); the remaining derivative contribution vanishes by integration by parts of \(\phi|\chi|^2/2\). The vector \(U_\tau=u\otimes\psi_\tau\) belongs to the adjoint of the **actual product sum**. Indeed \(U_\tau\in D(\theta_o^*)\) with \(\theta_o^*U_\tau\in D(\pi_\phi)\), and \(U_\tau\in D(\pi_\phi)\) with \(\pi_\phi U_\tau\in D(\theta_o^*)\). Pairing against the literal two products therefore gives
\[
 T_o^* U_\tau=d_o(A^*u)\otimes D_\phi\psi_\tau,
 \quad
 \Im\langle U_\tau,T_o^* U_\tau\rangle
 =d_o \tau\,\Im\langle u,A^*u\rangle>0.
\]
This is a true adjoint domain check even if the original products' stated domain is smaller than the maximal tensor one. Hence \(T_o\) is non-ESA but has two equal nonzero deficiency spaces and admits multiple selfadjoint extensions. For any antiunitary intertwining these two deficiency spaces, choosing bases and mapping same-index basis vectors with any fixed unit phase gives symmetry-preserving selfadjoint extensions; therefore even the ordinary real-conjugation symmetry does not fix an extension for this term alone. With a finite genuine set of perturbative MS modes, its additional real multiplication factor \(X=\sum q_k^2\) (or its normal ordered version) retains the same conjugation argument and one can choose a Schwartz Fock factor with nonzero \(X\) expectation to retain the adjoint witness. The infinite-mode joint operator domain is not inferred by this finite-factor observation.

These are separate operator statements about actual published odd background factors. The complete signed interacting constraint was already proved not to have a finite-geometry joint Hilbert operator core, even at finite MS cutoff, and a common positive comparison graph gives only an all-mode weak form. Selfadjoint extension selection, a compatible genuinely scalar-local/full coupled constraint realization and its physical spectral density/rigging remain open. In particular the above two explicit extensions of \(\theta_o\) cannot be inserted into other factors and presumed to restore the empty literal common domain. The Lean companion documents the sign algebra of the two parity choices and their exact imaginary witness scaling; the Hilbert-space deficiency and operator-domain arguments are analytic.
