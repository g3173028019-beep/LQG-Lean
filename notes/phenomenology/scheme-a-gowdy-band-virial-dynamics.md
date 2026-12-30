[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original scheme-A all-mode Gowdy operator: positive exterior virial, finite point spectrum on compact bands, and vanishing weighted Fock density in long physical-clock mean

Use the exact full original hybrid scheme-A semilattice operator K=K_S of arXiv:1005.5654 and notes/canonical-gowdy-hybrid-constraint.md, with actual fixed nonzero transverse S and entire net-momentum-zero Fock space. The previous genuine graph estimate controls (n+1)^−1/3 H0 uniformly on every finite K-energy band, and its exponent is sharp for real large-volume preparations. Complete all-mode finite-clock-window decoupling on continuous physical bands was also proved but without control of asymptotic occupation-density averages or the possible point spectrum. Here obtain two genuinely full-band results using an exact volume-current commutator with the original 2/3 triad power. In particular no product H0Hint or HintH0 is used (the actual domain obstruction to those products remains). All relations below use exact original rows; asymptotic coefficient expansions only control compact errors.

## 1. Actual rows and compact-error class on a fixed band

The true operator acts by
```
(Kψ)_n = a_n ψ_(n+1)+a_(n−1)ψ_(n−1)+(A_n H0+B_n Hint+c_S)ψ_n,
a_n=a n+a0+O(n^-1),  a>0,  A_n=A_*(ε+2n)^(2/3),
B_n≥0, B_n=O((n+1)^−2/3).
```
Use the exact source formulas in the canonical note. Their asymptotic expansions are differentiable on the positive large-label real extension, so a_n−a_(n−1)=a+O(n^-2), ΔA_n=(2/3)A_n/(n+1)+O((n+1)^−4/3), ΔB_n=O((n+1)^−5/3). All finite exceptions have their genuine values, including a_-1=0. Fix a compact real constraint-energy interval I and P=1_I(K). The established all-Fock graph estimate gives ||(n+1)^−1/3 H0 P||≤C_I. Also ||Hint f||≤C(||H0 f||+||f||) on D(H0).

The prior exact onsite row proof gives compactness of E_nP, H0 E_nP, Hint E_nP at every fixed n, with E_n original volume extraction. Thus a fixed finite-shift coefficient operator whose ordinary scalar coefficients tend to zero at infinity, or whose coefficients multiplying H0/Hint are o((n+1)^−1/3), is compact after P. Indeed the finite original volume part is compact by these actual local graph maps, and the tail goes to zero in operator norm by the weighted full-mode bound and neighboring shift comparison. We will repeatedly use the stronger error statement that multiplication by X=1+log(n+1) of such a source remainder is also compact after P, verified by its displayed decaying powers. These facts are about the actual compact spectral band, not the entire K resolvent without an energy restriction.

Use the ordinary unilateral shift (Lψ)_n=ψ_(n+1), Y=L+L*, J0=i(L−L*) on the entire geometry/Fock Hilbert space. Define the actual nonnegative scaled Fock-energy multiplication M_n=A_n H0/(n+1). Then M P is bounded by the proven graph estimate. Divide the exact row by n+1 on the left to get
```
(M+aY)P = R_b,   X R_b compact.
```
For clarity the discarded terms are (n+1)^−1 K P, difference between a_n/(n+1), a_(n−1)/(n+1) and a on the two shifts (all O(1/n)), and (B_n Hint+c_S)/(n+1) on P. With X multiplication their tails vanish by the graph estimate; their finite original row parts are compact by the preceding true local theorem. Thus the actual band energy compensation M≈−aY is controlled even with a logarithmic weight and no assumption of fixed Fock occupation.

## 2. Exact bounded original log-volume current and its commutator

Define the actual b_n=a_n(X_(n+1)−X_n), b_-1=0, U=b_n L, and
```
J_v=i(U−U*)=i[K,X] on original finite core.
```
This is a bounded self-adjoint current (b_n=a+O(n^-1), Δb_n=O(n^-2)) and J_v−aJ0 is compact after P. It is a finite-shift operator and preserves the original core's finite volume support/Fock domain. Its exact second commutator C_v=i[K,J_v] on that core has the following actual nonzero row coefficients:
```
diagonal: 2(a_n b_n−a_(n−1)b_(n−1)),
upper second shift: a_(n+1)b_n−a_n b_(n+1),
upper first shift: b_n [(A_(n+1)−A_n)H0+(B_(n+1)−B_n)Hint],
```
with adjoint lower shifts; c_S disappears. These follow by multiplying the original shifts T=a_nL and U=b_nL in −[T+T*+A H0+B Hint,U−U*]. The diagonal and second shifts are 2a²+O(n^-1) and a²+O(n^-1). The first H0 coefficient differs from (a/3)(M_n+M_(n+1)) by an O(n^-4/3) coefficient times H0, while the Hint coefficient is O(n^-5/3). Therefore the exact domain identity is
```
C_v = a² Y² + (a/3)(M Y+Y M)+R_0,    X R_0 P compact.
```
The finite n=0 boundary difference of Y² is included in R_0. The error compactness follows from the original band graph estimate and the finite-row graph compactness just stated. Similarly X[M,Y]P is compact because Δ(A_n/(n+1))=O(n^-4/3). All quantities involving M and Y act on P H because neighboring shifts preserve the weighted H0 graph; their required products are only volume multiplications/shifts of H0, not competing Fock products.

These exact commutator formulas also give a graph bound ||C_v f||≤C(||Kf||+||f||) on the actual core using the same globally weighted graph estimate. Since J_v bounded and maps core into its volume×Fock graph domain, closure of K applied to K J_v f=J_v Kf−i C_v f implies J_v preserves D(K). In particular the first row algebra above is legitimate for all band vectors, and yields their actual bounded commutator compression. Combining with M P=−aY P+R_b and the compact [M,Y]P gives directly
```
P i[K,J_v] P = (a²/3) P Y² P + compact on P H.
```
The positive coefficient 1/3 is the exact original volume power correction: the matter effect subtracts 2/3 of the hopping contribution. Dropping it would give a wrong virial for the full Fock model with excitations allowed to grow like n^(1/3).

## 3. Positive exterior virial with controlled logarithmic truncation

For cut R≥1 let X_R=min(X,R), J_R=i[K,X_R] and the bounded self-adjoint
```
A_R=(X_R J_v+J_v X_R)/2.
```
The clipped X_R preserving D(K) was proved in the earlier physical velocity note; J_R is a bounded current, uniformly bounded and converging strongly to J_v as R→∞ by finite shift coefficients. Hence A_R preserves the actual source graph domain, with on-domain commutator
```
i[K,A_R]=(J_R J_v+J_v J_R)/2 + (X_R C_v+C_v X_R)/2.
```
On true band vectors the second expression is interpreted as its actual graph-controlled quadratic form; each fixed R is bounded on the band.

The previous log-weighted compact identities give the following exact decomposition for ψ∈P H:
```
⟨ψ,i[K,A_R]ψ⟩
 = ⟨ψ,(J_R J_v+J_v J_R)ψ/2⟩
   +(a²/3)||X_R^(1/2)Yψ||² + ⟨ψ,L_R ψ⟩,
```
where L_R is compact on the actual band and converges in operator norm to a compact L_∞ as R→∞. Here are explicit error checks. The symmetric R_0 term costs Re⟨ψ,X_R R_0ψ⟩; X_R R_0P→X R_0P in norm because X_R/X converges strongly to one and X R_0P is compact. Commute M past Y inside the mixed term at cost X_R[M,Y]P, compact and norm-convergent for the same reason. Commute Y past X_R when moving it across an inner product; [Y,X_R]P is compact and norm-converges to [Y,X]P by bounded finite shift coefficients decaying O(1/n), uniformly in R. Its pairing with M P or Y P remains compact and converges in norm. Finally the replacement of Mψ by −aYψ+R_bψ in Re⟨Yψ,X_R Mψ⟩ costs the compact norm-convergent X_R R_b. The principal form is a²⟨Yψ,X_R Yψ⟩−(2a²/3)⟨Yψ,X_R Yψ⟩, yielding exactly the asserted positive 1/3. These checks require no assumption that a band vector has X-weighted norm; X_R is bounded until the final virial limit.

Now let ψ be any normalizable eigenvector of the original K with eigenvalue inside I. Because A_R preserves its actual graph domain, ⟨ψ,i[K,A_R]ψ⟩=0 exactly. Pass R→∞: J_R converges strongly, L_R in norm, and X_R increases monotonically. Therefore
```
||J_vψ||²+(a²/3)||X^(1/2)Yψ||² = −⟨ψ,L_∞ψ⟩,
```
including finiteness of the log-weighted term. In particular the corresponding true scaled Fock observable X^(1/2)Mψ is finite, using Mψ=−aYψ+R_bψ and the proved stronger X R_b compactness.

Since X≥1, J_v−aJ0 is compact after P, and the shift identity gives
```
Y²+J0² = 2(LL*+L*L)=4I−2E_0*E_0,
```
we conclude that every such eigenvector obeys
```
(4a²/3)||ψ||² ≤ ⟨ψ,L_c ψ⟩
```
for a fixed compact self-adjoint operator L_c on P H (absorb the actual boundary E_0P compactness and compact current differences). Any infinite orthonormal collection of actual eigenvectors with eigenvalues in this same compact I contradicts the inequality, since compact expectations on a weakly null sequence go to zero. Thus the total point-spectral subspace of the full original K in **any fixed compact energy interval is finite dimensional**. This excludes infinite multiplicity and finite-energy accumulation of its eigenvalues; it does not assert a particular interval has no eigenvalue, or exclude singular continuous spectrum. In particular the potential K=0 fibre at fixed nonzero S is finite dimensional if nonzero, an actual spectral restriction on the earlier degenerate clock question. It is not assumed zero.

## 4. Actual regular physical clock: long-mean dilution of the sharp weighted Fock density

Now take a compact regular negative band I⊂(−∞,0), positive physical generator H=√(−2γ²K)|_P, and normalized ψ in the continuous spectral subspace of this true band (absolutely or singular continuous). It lies in the genuine regular physical Hilbert identification described previously. Let ψ_T=exp(−iTH)ψ. The clock spectrum remains continuous because H is an injective smooth function of K on I. Denote the bounded compressed current by J_P=P J_v P. The exact Sylvester equation on the band is
```
H i[H,J_P]+i[H,J_P] H
 = i[H²,J_P] = −2γ² P i[K,J_v]P .
```
Since H is uniformly positive, its unique bounded solution is the exponentially convergent integral with e^(−sH) on both sides, as in the earlier physical velocity estimate. Importantly the compact remainder gives a compact solution contribution (norm-continuous compact integrand, integrable tail). Applying the exact positive commutator result from section 2 yields
```
i[H,J_P]
 = −(2γ² a²/3) ∫_0^∞ e^(−sH) P Y² P e^(−sH) ds + compact.
```
The actual expectation of i[H,J_P] is the derivative of the bounded physical expectation of J_P; its long-time signed mean is zero. The compact remainder mean is zero for every continuous physical state by compact RAGE (or for AC states by weak convergence). As the displayed integrand is nonnegative after the minus sign, Tonelli gives
```
lim_(T→∞) (1/T)∫_0^T dt ∫_0^∞ ds ||Y e^(−sH)ψ_t||²=0.
```
For any δ>0 and 0<s<δ, bounded H gives ||Yψ_t||²≤2||Y e^(−sH)ψ_t||²+Cδ² uniformly on unit states. Integrate first s∈[0,δ], then t, take the limit and let δ→0; the mean of ||Yψ_t||² is therefore zero. By the true band relation M≈−aY modulo compact R_b and RAGE once more,
```
lim_(T→∞) (1/T)∫_0^T ||M ψ_t||² dt = 0.
```
Since A_n/(n+1) is bounded above and below by positive constants times (n+1)^−1/3, this gives the physical full-mode result
```
lim_(T→∞) (1/T)∫_0^T || (n+1)^−1/3 H0 ψ_t ||² dt = 0.
```
The opposite physical clock sign is equally valid, with the opposite derivative sign and the same positive mean conclusion. Equivalently every fixed positive threshold event H0≥M_*(n+1)^(1/3) has physical probability whose time average vanishes, by Chebyshev. This is the actual sharp scale previously proven for real states on regular bands: it remains attainable in prepared distant-volume states, but even on the whole continuous physical sector it cannot persist over a long fraction of clock time. No asymptotic channel completeness, limit of individual occupations, or pointwise decay rather than Cesàro is being asserted. The result is complementary to prior finite-window decoupling and uses the actual nonlinear square-root clock, not lapse-time substitution.

## Scope

These are full original scheme-A interacting geometry×all-mode spectral and physical-clock statements at fixed S≠0, not a finite-background model. The compact-band finite-eigenvector conclusion controls possible point spectral components; the genuine continuous negative-energy physical sector has long-time dilution at its previously sharp weighted Fock scale. They do not solve the degenerate D=K=0 raw zero threshold, prove absence of singular continuous or equality of incoming/outgoing scattering ranges, or imply the same estimate for scheme B without its original domain analysis. The use of a truncated conjugate operator avoids assuming standard global Mourre C¹ regularity of the unbounded logarithmic product. Lean checks exact finite shift commutator and leading 2/3 cancellation arithmetic; compactness, graph domain, actual virial and Sylvester/RAGE proof are analytical.
