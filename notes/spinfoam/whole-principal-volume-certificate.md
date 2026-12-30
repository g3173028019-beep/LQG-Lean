[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A finite, quantitative criterion for genuine WHOLE-pressure principal volume occupation in the original EPRL map

Use the original pointwise-mirror full EPRL transfer Phi=F T_h F, compact self-adjoint CP on its genuine half-HS algebra, true pressure rho>0. The specified physical local volume event P is its true compact tag spectral projector in the half cap, such as |Q_signed|>=cJ or cJ³ at the selected tetra. It commutes with the true half color-budget projectors but is NOT asserted to reduce the original dynamics. We give an exact sufficient criterion for the actual WHOLE positive principal state to occupy this event, and a strictly quantitative lower on its physical volume probability. It is based on a new application of the sharper real finite CP pressure regulator, not on observed apparent positivity of an isolated radial history.

## 1. Original pressure versus exact complement pressure: no irreducibility assumption

Write Q=I-P on the genuine underlying half Hilbert space and B_Q(X)=Q X Q for the HS orthogonal compression. Let

    Phi_Q=B_Q Phi B_Q,     rho_Q=||Phi_Q||.

Regard it as a compact self-adjoint CP map on its actual complement half algebra for this diagnostic, without inserting B_Q into the original powers. Its positive top equals its norm when nonzero and 0<=rho_Q<=rho. No comparison Phi>=Phi_Q as Hilbert quadratic forms or physical channels is assumed.

For ANY unit positive true principal Y of the entire Phi, Phi Y=rho Y, its stationary actual half density is D=Y². Put delta=Tr(PD), the physical event probability, and d²=||Y-QYQ||²_2. In the exact half block decomposition, write A=PYP, B=PYQ, C=QYQ. Since Y is Hermitian,

    d²=||A||²_2+2||B||²_2,    delta=||A||²_2+||B||²_2,
    d²<=2 delta.

If C!=0, the normalized trial W=C/||C|| has overlap <Y,W>=sqrt(1-d²) because B_Q is the actual HS orthogonal projection. The true complete S=Phi/rho is a self-adjoint contraction, Y an exact +1 eigenvector; hence its actual Rayleigh pairing obeys <W,S W>>=1-2d² by splitting along Y and its orthogonal complement and using the true lower spectral endpoint >=-1. W lies in the actual complement, so rho_Q/rho>=1-2d². If C=0 the same inequality is trivial because d²=1. We obtain

    rho-rho_Q <= 2rho d² <= 4rho delta,
    Tr(P Y²) >= (1-rho_Q/rho)/4.                            (1)

This is a linear quantitative lower on actual physical principal volume probability from a genuine pressure separation, NOT merely existence of a nonzero abstract component. It holds for ALL normalized PSD whole-principal states irrespective of gap, simplicity, or metric shape.

There is also an exact relation. If some PSD whole-principal Y has zero volume probability then PY=YP=0 and Y belongs to the Q corner, so rho_Q=rho. Conversely if rho_Q=rho>0, the true compact CP complement map has a PSD unit top Z at rho. Its full original Phi Rayleigh pairing equals rho since Z is supported on Q. Saturation of the true whole self-adjoint norm forces Phi Z=rho Z. It is therefore an actual full positive principal with Tr(PZ²)=0. Thus

    rho_Q<rho iff EVERY positive whole-principal state has positive P weight.

Equality may leave other principal directions with P weight; it does not imply the canonical event-visible pressure of volume-visible-pressure.md is below rho. The strict inequality gives a sufficient criterion for its equality to the global rho, and (1) makes the result quantitative. This is stronger than requiring one positive principal to occupy P and is useful without any conjectured uniqueness.

As a genuine already established example, use P_nonbiv detecting departure from the unique actual bivalent half line. Then rho_Q is exactly the bivalent self return b_h since its complement half algebra is one dimensional. The actual positive spin-decoration comparison gave rho>=(1+kappa)b_h, so (1) reproduces the true principal area/flux event probability bound kappa/[4(1+kappa)]. For the actual local-volume event P, its complement is MUCH larger; we have not yet established the strict pressure inequality. The point of the following finite regulator is to state a valid, verifiable route to resolving it, not assume it.

## 2. A smaller genuine finite CP regulator for the complement pressure too

Let P_L be the true full cap projection onto total physical slice log-budget M<=L and tau_L the already proved original full omitted-norm estimate ||(I-P_L)Phi||<=tau_L. For comparable macro h,

    tau_L <= C J^-3 (1+H+L)^B 2^(-L/9),  H=floor(log2 J).

Let Q_L be the true weighted half cap color projection K=2I+C<=L used in PositiveHalfPressureRegulator (I=15 actual interior dimension logs, C=6 actual common seam dimension logs). The actual full color budget of the corresponding left/right HS matrix entry is exactly (K_left+K_right)/2. Physical local volume acts entirely within actual color/tag blocks; hence Q commutes with Q_L on the half space, and B_Q commutes with P_L on the full cap HS space. Use the real finite half projection Q Q_L and its CP sandwich B_(Q Q_L).

If rho_Q>0, take its genuine positive unit top Z on the Q half algebra, Phi_Q Z=rho_Q Z. Then

    ||(I-P_L) Z||_2
     = ||(I-P_L) B_Q Phi Z||_2/rho_Q
     <= tau_L/rho_Q,

using the exact color commutation. This uses the original complete tail bound, not a conjectured new one for the event complement. Decompose Z in the Q half space relative to the smaller finite half cap Q Q_L. Its double-high half matrix corner (both K>L) has original full M>L, so its HS norm c is <=min(1,tau_L/rho_Q). Positive-block factorization gives the off-diagonal squared norm <=ca with a<=1 on the retained corner. As in the original improved finite CP pressure regulator, its genuine squared HS projection error d²<=c²+2ca<=3c. The Rayleigh test of the normalized retained vector against the FULL complement Phi_Q then proves

    0 <= rho_Q - rho_(Q,L) <= 6 tau_L,                       (2)

where rho_(Q,L) is the positive top of the exact finite CP compression by Q Q_L. If that retained vector vanishes, or rho_Q=0, the same bound is immediate. The important point is that (2) uses the original full omitted tail at L, not L/2. The volume complement need not commute with Phi or itself be a reducing physical sector for this pressure estimate.

Likewise the same original regulator already proves 0<=rho-rho_L<=6 tau_L for the full finite CP half cap Q_L. Their actual ranges are within the true full P_L, whose genuine orthonormal cap rank is at most C J^24 (1+L)^36 2^L; no exterior tag/color count is duplicated.

## 3. An exact finite numerical certificate, with ordinary radial errors retained

One may optionally apply an ordinary genuine total-radial spin regulator to the retained finite cap matrix. Its established original full operator error is tau_R with

    tau_R <= C J^(-11/5) poly(H,R) 2^(-4R/15).

The radial regulator is self-adjoint for the symmetric physical ordering, but we do NOT assume it is CP for all joint radial cuts. Its projected finite complement matrix and full matrix therefore need only their largest self-adjoint eigenvalues, denoted ell_Q and ell respectively. Perturbation from the true finite CP cap matrices is <=tau_R, giving

    rho_Q <= ell_Q+tau_R+6 tau_L,
    rho   >= ell-tau_R.

In particular an ACTUAL verified finite gap ell-ell_Q>2 tau_R+6 tau_L certifies the original whole-principal volume event. More generally let L0>0 be any rigorous lower on rho (e.g. the actual bivalent comparison, a stronger physical Rayleigh trial, or ell-tau_R), and U0>=rho_Q be a certified complement upper (e.g. ell_Q+tau_R+6tau_L). If U0<L0, then (1) gives for every PSD true whole principal

    Tr(P Y²) >= (1-U0/L0)/4 >0.

By the exact previous VolumeVisiblePressure criterion, its canonical physical volume-visible pressure equals the whole rho in that case. This statement is about the actual original full map, with no event-complement propagation replacing it.

For a concrete sufficient regulator size, use the actual positive lower L_b>=cJ^-48. To ensure cap and radial error allowance 6tau_L+2tau_R<=epsilon L_b, take, apart from fixed family constants and the logarithmic allowances large enough to absorb all polynomials,

    L = ceil(405H + 9 log2(1/epsilon) + O(log(2+H+log2(1/epsilon)))),
    R = ceil((15/4)[46H + log2(1/epsilon)
                       + O(log(2+H+log2(1/epsilon)))]).

The cap exponent 405 comes from (48-3)*9, the raw radial exponent 46H safely covers (48-11/5)H. Thus a sufficient finite cap rank is bounded by J^429 epsilon^-9 times logarithmic factors. This is an explicit theoretical certificate scale, not a statement that the required large matrix has already been evaluated or is presently computationally cheap. In particular no positive numerical gap has been reported here for the growing local-volume event.

If finite matrix values are produced with certified analytic/numeric Lorentz-integral interval errors, a robust arithmetic upper test can avoid an uncontrolled floating-point largest-eigenvalue claim. Work in the actual orthonormal finite cap/complement basis (or its realification for complex matrices), or against rigorously bounded basis-transform errors if needed. Let M_Q be a rational symmetric center matrix with rigorous operator error e_Q enclosing the actual regulated complement operator. A symmetric entrywise error envelope yields such an e_Q by an ordinary row-sum bound; no eigenvalue perturbation heuristic is necessary. A rational Gram-factor identity

    mu_Q Id - M_Q = C^T C

(or a rational LDL certificate with nonnegative diagonal, after exact clearing) proves M_Q's largest eigenvalue <=mu_Q, hence ell_Q<=mu_Q+e_Q. The full lower can use a certified rational Rayleigh vector for its centered matrix M_F and subtract its rigorous operator interval error and tau_R, or use an already proven true physical lower. The final scalar test is then exactly U0=mu_Q+e_Q+tau_R+6tau_L < L0. This is a checkable sufficient certificate involving the actual finite matrices and rigorous errors rather than a proposed change to EPRL.

WholePrincipalVolumeCertificate.lean proves the finite Gram-Rayleigh upper mechanism and the cleared quantitative principal event lower from such certified upper/lower bounds in stock Lean. The analytic support equivalence, positive Rayleigh comparison, and application of the improved original tail to the exact physical complement carry the true infinite-spin statement. The interval/Gram test is a specified future evaluation interface and is NOT claimed numerically completed. The prior actual positive volume-visible sector construction remains valid independently of whether this sufficient whole-pressure comparison is ever established. No full rebuild, projected-as-full dynamics, or paper-correction detour is involved.
