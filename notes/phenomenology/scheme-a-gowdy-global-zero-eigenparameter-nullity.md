[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original all-mode scheme-A Gowdy: global nullity of actual zero-eigenparameter set, including all neutral kernels

The original full source has complete absolutely continuous scattering and no singular continuous fibre spectrum at each fixed \(s=|S|>0\). Its ordinary unweighted local rigging is proved uniformly on every compact set avoiding actual threshold eigenparameters. The previously unresolved issue was whether neutral \(K_s\)-zero kernels at large transverse \(s\) could occur on a set of positive Lebesgue measure, leaving a genuine degenerate-clock sector. We now prove **for the full original unmodified source** that
\[
 \boxed{\quad |\{s>0:\ker K_s\ne0\}|_{\rm Leb}=0.\quad}
\]
This includes all genuinely neutral kernels, without assuming definite pencil slope, differentiability of an embedded eigenbranch, or joint absolute continuity. The proof combines the actual finite-defect holomorphic congruence with the true small-\(s\) definite pencil at one interior reference point, a finite-dimensional bounded analytic determinant, and Fatou on the exact original atomic resolvent. It never assumes complex-domain essential selfadjointness of an unbounded operator, since passage to the full operator occurs only at real \(s\) and nonreal energy.

## 1. A single actual finite-defect pencil spanning small and arbitrary finite positive transverse parameters

Use exactly the true source, its unique selfadjoint all-mode scheme-A closure, and original cutoff retaining free spectators:
\[
 K_s=sT+H_A+s^2 D_0,\quad H_A=\operatorname{diag}(A_nH_0),\quad
 D_0=\operatorname{diag}(B_{0,n}H_{\rm int})-c_0 I,\quad c_0=1/(2\gamma^2)>0 .
\]
Here \(K_{s,M}\) denotes the actual interaction-tail-only cutoff and the same notation \(K_s\) below may refer to any fixed such cutoff where explicitly indicated. Its exact coefficients and the original small-transverse positivity interval \((0,s_{\rm sm})\) were proved in [the genuine ordinary spectral average](scheme-a-gowdy-ordinary-spectral-average.md); that proof gives
\[
 H_A/|z|^2-D_0\ge c_0/2
 \quad (0<|z|<s_{\rm sm})
\]
as a true form on the common core, uniformly for every actual UV cutoff. Moreover [the large-transverse finite-defect proof](scheme-a-gowdy-large-transverse-finite-defect.md) confined the failure of this slope to finite rank by a piecewise volume rescaling.

Fix *any* compact interval \(J\subset(0,\infty)\). Choose \(0<l<r<\infty\) such that \(J\subset(l,r)\), and \(l\) is sufficiently small that \((l,\min(r,s_{\rm sm}))\) contains a nonempty small-transverse interval. Choose \(0<h<l/2\) sufficiently small so that the open rectangle
\[
 \mathcal R=\{z=u+iv:l<u<r,\ 0<v<h\}
\]
contains a fixed interior reference \(z_{\rm ref}\) with \(|z_{\rm ref}|<s_{\rm sm}\). This is possible no matter how large \(r\) is; choose an interior reference real part in that small interval and then \(h\) and its imaginary part small. Throughout the closed rectangle \(u\ge l\), \(|z|\) is bounded below and above, and \(v<u/2\). Choose one real \(s_0\in(l,r)\). On this **single connected rectangle**, not unrelated local discs, use the actual finite-site complex rescaling of the previous proof:
\[
 W(z)_n=\begin{cases}
 z^{-1},&n\le N\\
 z^{-1/2},&n>N ,
 \end{cases}
 \qquad
 L(z)=W(z)(zT+H_A+z^2D_0-i\epsilon I)W(z)
\]
on temporary finite original volume times bare-occupation core subspaces, containing the fixed low sites and later fixed finite defect. Both factors are \(W(z)\), not its adjoint, for holomorphy. The same exact high/low diagonal and hopping calculation of the finite-defect proof applies on this rectangle: its inequalities used only \(u\ge l\), a fixed upper bound on \(|z|\), and \(0<v<u/2\); the shape of a half-disc was not used in any coefficient estimates. At high \(n\) the imaginary diagonal is
\[
 -v[A_nH_0/|z|^2-B_{0,n}H_{\rm int}+c_0]
       -\epsilon u/|z|^2,
\]
with strictly negative margin in \(H_0\) and a constant for sufficiently large \(N\). At low \(n\) the exact diagonal imaginary part is \(-2uv A_nH_0/|z|^4-\epsilon(u^2-v^2)/|z|^4\): the whole \(D_0\) term is real including all modes. The low-low and single boundary hopping imaginary coefficients are \(O(v)\), supported at \(n\le N+1\); on high-high links they have zero imaginary part. The true interaction upper quadratic-form bound and growing \(A_n\) imply the same uniform finite defect estimate
\[
 \Im L(z)\le -c v I-c'\epsilon I+C v P,\qquad
 P=1_{n\le N+1}\otimes1_{H_0\le T_0},
\]
for one finite \(T_0\) and fixed \(c,c',C>0\), uniformly in the temporary core compression and every original cutoff. Indeed the positive low \(H_0\) coefficient dominates the finite low hopping bound at sufficiently large \(H_0\), and the high diagonal uniformly dominates the actual \(H_{\rm int}\) form. The actual bare Fock occupation partition counting makes \(P\) finite rank. All inequalities hold up to the boundary by continuity. These are the same real source operators, no artificial change to the original physical quantization.

Write \(d(z)=C(z-s_0)\) and correct only the proof pencil,
\[
 \widehat L(z)=L(z)-d(z)P .
\]
Then \(\Im\widehat L(z)\le-cv I-c'\epsilon I\). Hence \(\widehat L(z)^{-1}\) exists holomorphically throughout \(\mathcal R\) and continuously on its closure at every \(\epsilon>0\) (norm \(\le(cv+c'\epsilon)^{-1}\)). Its actual finite defect matrix
\[
 F(z)=P\widehat L(z)^{-1}P\big|_{P\mathscr H}
\]
is analytic with \(\Im F(z)\ge0\), by the exact inverse-imaginary-part identity, including every true finite proof compression containing \(P\). Define
\[
 D(z)=I_P+d(z)F(z),\qquad
 B(z)=D(z)(F(z)+iI_P)^{-1}.
\]
This uses the actual Schur block of the original finite-defect congruence. The \(D(z)\) need not be invertible at every complex \(z\): its possible complex zeros are not ignored. But \(B(z)\) is analytic and **uniformly bounded throughout the rectangle**, independently of the original UV cutoff, \(\epsilon>0\), and compression size. Indeed \(\Im F\ge0\) gives \(\|(F+iI)^{-1}\|\le1\), and \(F(F+iI)^{-1}=I-i(F+iI)^{-1}\) has norm at most 2. Thus \(\|B(z)\|\le1+2|d(z)|\le C_{\mathcal R}\).

## 2. The genuine small-transverse reference prevents identically vanishing determinant

At \(z_{\rm ref}\) with \(|z_{\rm ref}|<s_{\rm sm}\) and fixed \(\Im z_{\rm ref}>0\), the original *unmodified* uniform-rescaling pencil
\[
 L^{\rm small}(z)=
 T+(H_A-i\epsilon I)/z+zD_0
\]
is invertible with norm of its inverse bounded by \(2/(c_0\Im z_{\rm ref})\), by the actual small-transverse definite-slope inequality. This is true on every original finite proof compression, with its genuine cutoff. The piecewise pencil \(L(z_{\rm ref})\) is exactly its bounded invertible congruence:
\[
 L(z)=U(z)L^{\rm small}(z)U(z),\qquad
 U(z)=z^{1/2}W(z).
\]
On the rectangle \(U,U^{-1}\) are bounded, so \(L(z_{\rm ref})^{-1}\) is uniformly bounded too. The corrected \(\widehat L(z_{\rm ref})^{-1}\) is already uniformly bounded by the imaginary estimate. Therefore the genuine finite-dimensional inverse identity at that reference gives
\[
 D(z_{\rm ref})^{-1}
     =I_P-d(z_{\rm ref})P L(z_{\rm ref})^{-1}P ,
\]
with uniformly bounded norm. This is the usual exact finite Schur identity for \(L=\widehat L+dP\); it also follows by projecting the resolvent identity \(L^{-1}=\widehat L^{-1}-d\widehat L^{-1}P L^{-1}\). Since \(B^{-1}=(F+iI)D^{-1}\), the two uniform bounds at reference give \(\|B(z_{\rm ref})^{-1}\|\le C\). In particular, with the fixed finite dimension \(m=\operatorname{rank}P\),
\[
 |\det B(z_{\rm ref})|\ge C^{-m}>0 .
\]
This lower bound is not based on guessing a good large-\(s\) parameter or on analytic continuation across an embedded eigenvalue. It uses a single interior point where the actual original definite-slope estimate is known.

## 3. Uniform logarithmic inverse-denominator bound on the entire desired real interval

The scalar function \(\log|\det B(z)|\) is subharmonic on the rectangle, bounded above by a fixed constant. The reference lower bound and harmonic measure on the rectangle give
\[
 \int_J \log^-|\det B(s)|\,ds\le C_J
\]
uniformly in every true compression, UV cutoff and \(\epsilon>0\). Here \(\log^-x=\max(0,-\log x)\). To justify the statement even at complex zeros, apply the subharmonic maximum principle to \(\max(\log|\det B|,-L)\), which is continuous up to the boundary (log singularities truncated) and uniformly bounded above. Its value at reference is bounded below uniformly, hence its harmonic boundary average is bounded below. Equivalently the nonnegative difference from a common upper bound has bounded harmonic boundary integral. The reference harmonic measure on the interior real bottom segment \(J\) has a strictly positive continuous density, bounded below on \(J\) (standard Poisson kernel of the rectangle, or conformal mapping and reflection across its interior straight edge). Let \(L\to\infty\) by monotone convergence. Since \(B\) is uniformly bounded the contribution elsewhere cannot cancel arbitrarily negative logarithms. This is exactly an integrated subharmonic estimate, not a claim that the denominator has a uniform positive lower bound everywhere.

At real \(s\) and \(\epsilon>0\), the original and corrected congruences are invertible. Both are real \(W(s)\) congruences of selfadjoint matrices at nonreal energy, with the correction corresponding to the real bounded finite-rank perturbation
\[
 \widehat K_s=K_s-d(s)W(s)^{-2}P .
\]
Thus \(D(s)^{-1}\) exists, and
\[
 D(s)^{-1}=(F(s)+iI)^{-1}B(s)^{-1}.
\]
The first factor has norm \(\le1\); the adjugate bound on the inverse of the fixed-dimensional, uniformly bounded \(B\) then gives
\[
 \log^+\|D(s)^{-1}\|\le C_m+\log^-|\det B(s)|.
\]
Therefore
\[
 \boxed{\quad
 \int_J\log^+\|I_P-d(s)P L(s)^{-1}P\|\,ds\le C_J .
 \quad}                                                       \tag{1}
\]
Here \(L\) on the real axis is exactly the original congruence at spectral parameter \(i\epsilon\). This is a uniform estimate on the actual unmodified-source defect response, not an artificial corrected-only spectral estimate. It is only logarithmic: it does not imply an ordinary first or inverse-square-root clock density bound on its own.

To pass to the real full operator, fix \(s\) and \(\epsilon>0\). The actual selfadjoint \(K_s\) and its bounded finite-rank correction have the original common graph core, and the finite proof compressions converge strongly in resolvent by that core. The finite \(P\) matrix of the real congruence inverse converges in norm since \(W(s)^{-1}\) is bounded and preserves \(P\), and the full resolvent converges strongly. The matrix \(I_P-d(s)P L(s)^{-1}P\) in (1) therefore converges in norm for each fixed \(s,\epsilon\). The integrand is nonnegative and measurable by the actual common-core construction. Fatou gives (1) for the true original operator, at each \(\epsilon>0\), with the same constant. The argument applies unchanged to each actual UV cutoff and to the full operator. No complex-domain limit of the unbounded \(L(z)\) is invoked.

## 4. True zero eigenstates imply a divergent denominator inverse, unless they belong to the corrected null set

On the real axis the actual finite block is
\[
 P L(s)^{-1}P=
 P W(s)^{-1}(K_s-i\epsilon I)^{-1}W(s)^{-1}P ,
\]
with \(P,W(s)\) commuting. Suppose \(K_s\) has an actual zero eigenvector with nonzero \(P\)-component, equivalently \(P E_{K_s}(\{0\})P\ne0\). This also makes \(P W(s)^{-1} E_{K_s}(\{0\}) W(s)^{-1}P\) a nonzero positive matrix, because \(W(s)\) is invertible on the finite \(P\) space. The exact positive imaginary part of the spectral resolvent contains that matrix times \(1/\epsilon\), all other spectral contributions being nonnegative. At this fixed \(s\), if \(d(s)\ne0\),
\[
 \|I_P-d(s) P L(s)^{-1}P\|\ge c_s/\epsilon-1
 \longrightarrow\infty,\qquad c_s>0 .
\]
Indeed its imaginary matrix norm alone is at least \(|d(s)|\) times the atom's positive norm divided by \(\epsilon\); the harmless displayed \(-1\) can even be dropped. This uses the **actual point eigenprojection** of the full original operator and no presumed spectral density. Take a sequence \(\epsilon_j\downarrow0\) in (1) and use Fatou. The set of such parameters has Lebesgue measure zero in \(J\): otherwise the nonnegative log integrand would have infinite integral of its lower limit. Remove \(s=s_0\), a singleton.

If an original zero eigenvector instead satisfies \(P\psi=0\), the exact finite-rank correction annihilates it. Thus \(\widehat K_s\psi=0\) for the real corrected operator. The original finite-defect proof's corrected positive-pencil ordinary spectral average holds on the rectangle as well: at real \(s\) the inverse is the bounded \(W(s)\) congruence of the actual \(\widehat K_s-i\epsilon\), and for any fixed Hilbert probe the compressed corrected inverse has nonnegative harmonic imaginary part with uniformly bounded reference value. Harmonic measure on this same rectangle gives the earlier ordinary spectral average for \(\widehat K_s\), uniform \(\epsilon>0\), by precisely the real common-core passage already established. Alternatively cover \(J\) by smaller half-discs with exactly these same rescaling constants and \(s_0\). For each fixed probe \(f\) the corrected averaged estimate implies that the parameters with nonzero \(\langle f,E_{\widehat K_s}(\{0\})f\rangle\) are null, by its true \(\epsilon^{-1}\) atomic contribution and Fatou. Countable dense fixed Hilbert probes therefore imply the set of parameters with *any* actual corrected zero eigenstate is null. Hence original zero eigenstates orthogonal to \(P\) occur only on this null set. These are exhaustive alternatives, even if the original fibre has several eigenvectors.

Thus \(\{s\in J:\ker K_s\ne0\}\) is null. Since \(J\) was an arbitrary compact positive interval, a countable exhaustion proves the boxed global result. The argument distinguishes no neutral, positive or negative slope case: **all** true zero eigenparameters are covered. The earlier compact eigenstate localization proves this exceptional set is also closed locally in \((0,\infty)\). It follows in particular that the actual good set is open dense and full measure there. At any fixed true UV cutoff, exactly the same proof gives nullity of its own true zero-eigenparameter set; it does not identify exceptional values between cutoffs.

## 5. Physical implication: the entire genuine flux-normalized regular negative space, all transverse parameters, arbitrary joint cutoff/window

The original signed constraint with physical transverse clock \(D\) has actual source \(K_{|S|}+D^2/(2\gamma^2)\) and ordinary transverse measure \(\frac12\,dS\,dD\). In the already constructed genuine flux-normalized zero rigging on each sign branch, the endpoint \(D=0\) contributes a half-weight of the true \(K_s=0\) projection, in addition to the true regular negative constraint spectral factor. Our global nullity theorem now eliminates the endpoint sector **identically in the source's Lebesgue direct integral** for every square integrable nonzero transverse section. No small-s support restriction or assumed positivity of the large-s eigenslope is needed. Thus the entire selected scheme-A flux-normalized group-averaged Hilbert space is the regular negative spectral space with the genuine positive/negative square-root clock, including its actual negative-energy point components when present. The complete regular-clock scattering theorem describes the whole AC part; the current result does not remove negative-energy point states.

For the physical cutoff/window limit, recall the exact flux-normalized test multiplier of an even normalized approximate identity:
\[
 F_\eta(\lambda)=\int_0^\infty b(y)r_\eta(\lambda+y)dy,\qquad
 F(\lambda)=1_{\lambda<0}b(-\lambda)+\tfrac12 b(0)1_{\lambda=0},
 \qquad b=\bar h k
\]
for compact smooth half-line clock profiles \(h,k\); \(|F_\eta|\le\|b\|_\infty\). The previous threshold convergence proof established uniform approximation of \(F_\eta\) to \(F\) outside any fixed neighborhood of zero, and ordinary strong resolvent convergence of the true \(K_{s,M}\to K_s\) on each fixed nonzero \(s\). Now for almost every \(s\), the full spectral projection at zero vanishes. Along **any** \(M_j\to\infty,\eta_j\downarrow0\), the near-zero spectral mass of a fixed probe for \(K_{s,M_j}\) becomes uniformly small after shrinking that neighborhood: dominate by a continuous cutoff and use strong resolvent convergence to the atom-free full fibre. Combining with the uniform outside-neighborhood multiplier convergence gives the same true pointwise physical pairing limit for almost every \(s\). The uniform bounded flux multiplier permits dominated integration of square integrable transverse probes (Cauchy–Schwarz). The result extends from finite tensor flux-clock profiles by the same uniform norm bounds and density. Thus the actual UV/threshold simultaneous or either sequential order agrees on the entire original nonzero transverse flux class, without exceptional support deletion.

## Scope

The exceptional true zero-eigenparameter set has been proved closed locally and Lebesgue null for the full original scheme-A family, including the neutral possibility. This solves its degenerate-clock sector in the original direct-integral flux rigging, and eliminates a positive-measure flat zero branch without assuming analytic eigenbranches. It does **not** prove this set empty or discrete, and the logarithmic denominator bound (1) is insufficient by itself for ordinary unweighted clock probes near arbitrary exceptional points, which require integrability of a genuine \(|\lambda|^{-1/2}\) coarea factor. The separate compact-good-set ordinary density theorem remains valid, and now its supporting parameter set is open dense and full measure. We have not inferred full joint Lebesgue spectral measure or completeness of bare reality-condition Fock norms. The analytic determinant argument is an actual finite-defect reduction of an unbounded full-source resolvent, not a finite Cayley approximation of the physical spectrum. All statements use actual original coefficients and the verified analytic spectral estimates.
