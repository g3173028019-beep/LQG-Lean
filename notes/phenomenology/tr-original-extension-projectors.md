[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Two spectral cuts of a fixed pair of nearest-neighbor operators give the actual extension projectors

These are the **gravitational positive spectral projections**, not the sign of the separate matter-density observable. Work on the common original n≥1, |v|=4n tape at γ>0, with ξ=(γ²−1)/(1+γ²), r=(1+γ²)⁻¹. For the horizontal/vertical separated boundary conditions β=0,π/2 of [the original model](https://arxiv.org/pdf/1906.05315v1) let P_h,P_v be their actual positive subspaces. With respect to the same normalized volume kets, define bounded Jacobi matrices B_−,B_+ by
```
 (B_±)_(n,n+1)=√(n(n+1))/(2n+1),      (B_±)_nn=±1/(4n²−1).
 P_h(γ)=1_(ξ,1](B_−),                 P_v(γ)=1_(ξ,1](B_+).
```
Each B has simple a.c. spectrum [−1,1]. Changing γ for fixed endpoint really is a nested family of projections. B is an auxiliary label of this family, **not** the original scalar energy or density. For a fixed pair m,n, original sign projection entries are polynomials in ξ up to the fixed √(mn) normalization.

For the original finite window 1≤n≤M:
```
 tr₍M₎(P_v−P_h) = [1−P_M(ξ)²]/2 → 1/2,
 det₍M₎ P_h = r^[M(M+1)],       det₍M₎ P_v = r^[M(M+1)] P_M(1+2γ²),
```
where P_M on the right denotes the **ordinary Legendre polynomial**. The determinant is the product of all M principal capture probabilities, equivalently an antisymmetric M-copy preparation overlap, not the probability of M sequential single-universe inspections. Despite the small trace excess, distinct coherent original preparations arbitrarily far out in volume have P_v success →1, P_h success →0, and vice versa.

## The scalar kernel which simultaneously diagonalizes every horizontal cutoff

[The physical horizontal space](tr-horizontal-exact-spectrum.md) is the isometric composition range of H↦H(y_t(z)) on zero-constant analytic Dirichlet space. Let t=log(1+γ²), r=exp(−t), Z=((1+z)/(1−z))²−1=4z/(1−z)². The normalized squared half-plane coordinate after the map is 1+rZ; hence y_s∘y_t=y_(s+t). The kernel of the physical projection in the ambient Dirichlet space is the reproducing kernel of its range:
```
 K_t(z,w)=−log(1−y_t(z)conj(y_t(w)))=log[(a+1)(b+1)/(2(a+b))],
 a=√(1+rZ(z)), b=conj(√(1+rZ(w))).
 −∂_t K_t = ½(1−1/a)(1−1/b).
```
K_∞=0; K_0=−log(1−z conj(w)). The derivative is a generalized rank-one density; the displayed factors themselves need not be normalizable vectors. From the usual Legendre generating function at x=1−2exp(−t), the coefficient for e_n=zⁿ/√n is √(n/2)[P_(n−1)(x)−P_n(x)]. Since dt=dx/(1−x) and P_(n−1)−P_n=(1−x)P_(n−1)^(1,0), this identifies the entire original Hilbert space with L²([−1,1],(1−x)dx) by e_n↦√(n/2)P_(n−1)^(1,0)(x). Orthonormality follows either from K_0 or Jacobi norms, and onto from polynomial density. Integrating the rank-one derivative from t to ∞ now proves the stated horizontal spectral cut. The standard [Jacobi recurrence](https://dlmf.nist.gov/18.9) gives precisely the B_− entries above.

For the vertical result, the positive subspace has real angular trace constant on the forbidden arc (subtracting it, only the outer support contributes). Its orthogonal complement has *imaginary* trace of its analytic completion identically zero on the outer arc, for real-coefficient tapes. Indeed every smooth raw outer trace compactly supported away from GR and wall endpoints is in P_v by direct normalized [sine inversion](tr-vertical-complete-density.md); testing gives ∂θ Im h=0 in the open arc. Real-coefficient reflection and the H^(1/2) norm prohibit a jump across θ=0, hence the constant is zero on both halves. Conversely, such traces are orthogonal to the dense projected finite vertical tapes by approximation of their zero-inner profiles in the Dirichlet pairing. Specifically those profiles, minus their common constant, vanish like a square root at the wall; cutting off an ε-neighborhood there gives H^(1/2) error O(√ε) by rescaling the square-root profile. The GR-center is interior to the outer support. Equivalently apply the horizontal characterization after rotation: for β=0, Im h=0 on its forbidden arc is also sufficient, by pairing with the negative modes supported on that arc; these vanish like a square root at the two walls and admit precisely the same compact-support approximation.

The unitary J:e_n↦(−1)ⁿe_n rotates the disk by π. The outer arc for γ becomes the inner arc for 1/γ since ξ_(1/γ)=−ξ_γ. Consequently I−P_v(γ)=J P_h(1/γ) J. This intertwines **projections**, not scalar-time dynamics: the latter sectors have different underlying energy spectra. B_+=−J B_− J now gives the vertical formula with the same orientation; no endpoint point mass was discarded. Its spectral basis is √(n/2)P_(n−1)^(0,1)(x) with weight (1+x)dx. The conventions can be checked already at n=1: success probabilities r² and (1+2γ²)r², respectively.

## Exact finite tape comparisons

By the two Jacobi bases, each projection matrix element integrates a degree m+n−1 polynomial over [ξ,1]. In ordinary Legendre variables use (1±x)P_(n−1)^(0,1) or ^(1,0)=P_(n−1)±P_n with the corresponding sign. The two standard adjacent-degree derivative identities give the model-specific cancellation
```
 (P_v−P_h)_mn = √(mn)/(m+n) ·
       [P_(m−1)(ξ)P_(n−1)(ξ)−P_m(ξ)P_n(ξ)].
```
Indeed (1−x²)P_n′=n(P_(n−1)−xP_n), (1−x²)P_(n−1)′=n(xP_(n−1)−P_n). They turn the difference of the two normalized integrands into √(mn)/(m+n) times ∂x[P_mP_n−P_(m−1)P_(n−1)]. At the upper end both factors are 1. Summing the true diagonal telescopes to the finite trace stated above. Interior Legendre asymptotics give convergence with bounded O_γ(1/M) error. This is a statement about the specified increasing original volume cutoff, not a claim that the infinite difference is trace class.

Each finite Gram determinant is the Jacobi-weight Vandermonde-square integral on [ξ,1]^M, divided by that on [−1,1]^M, by expanding both determinants. Rescale x=1−r+r u. The Jacobians and squared Vandermonde supply r^[M²]. The horizontal product 1−x supplies r^M and an otherwise unchanged weight. In the vertical numerator the extra product is r^M ∏(1+2γ²+u_j). Under the neutral unweighted Vandermonde-square integral, its normalized average at argument c is the degree-M *monic Legendre polynomial* at c: expand the Vandermonde with the final point c appended; by reflection the plus/minus sign is equivalent. Alternatively its orthogonality against every degree <M follows by antisymmetrization in the M+1 variables. Dividing by the same average at c=1 cancels the leading coefficient. This proves the displayed determinants for every M. E.g. their ratio grows like (√(1+γ²)+γ)^(2M) up to an explicit γ-dependent M^(−1/2) prefactor, though their common leading log cost is order M².

## Operationally distinguishable at high original volumes, despite the half-state trace

Write ξ=cosθ, 0<θ<π. The [interior Legendre asymptotics](https://dlmf.nist.gov/14.15#iii) at fixed θ in the exact boundary matrix yield
```
 (P_v−P_h)_mn = −2 cos((m+n)θ)/[π(m+n)]
                  + O_γ((1/m+1/n)/(m+n)).
```
In particular its M×M squared Hilbert–Schmidt norm grows (2/π²) log M+O_γ(1): squared errors and the mixed term give a convergent double sum, while summation over m+n averages cos² to 1/2 (also at θ=π/2). Thus the finite trace limit cannot be naively substituted for an ordinary infinite projection trace.

Let X_n be the positive unit vector proportional to n^(−1/2) on [N,N exp(L)], zero elsewhere, and u_n^±=e^(±inθ)X_n. First send N→∞ at fixed L, then L→∞; a diagonal sequence suffices. Their cross overlap tends to zero by summation by parts. In the off-diagonal quadratic pairing ⟨u^−,(P_v−P_h)u^+⟩ the leading negative-frequency term contributes
```
 −1/(πL) ∫_0^L ∫_0^L [2cosh((s−s′)/2)]^(−1) ds ds′  → −1 .
```
This is the ordinary Riemann-sum limit after n=N exp(s). The other carrier e^(2i(m+n)θ) vanishes by summation by parts at fixed L (the one-index weight varies by O_L(1/N)); the Legendre remainder is bounded by O_γ(1/N) times the absolute nonoscillatory sum. The limiting integral of 1/(2cosh(s/2)) on the full line is π. As an orthogonal projection difference is a self-adjoint contraction, the cross overlap tending to −1 forces (P_v−P_h)u^±+u^∓→0 in norm. The normalized real cosine and sine combinations therefore have difference expectations respectively →−1 and +1. Each individual positive-projector probability lies in [0,1], forcing the stated opposite yes/no limits. These are deliberately broad coherent volume windows, not single large-volume kets, a fixed finite-relative-width packet, or a prediction of an experiment on nature.

**Verification scope.** Stock Lean 4.37.1 ThiemannExtensionJacobiProjectors 48dc6660f0a5 checks the exact slit flow, rank-one kernel derivative, reciprocal cut, original two-label Jacobi boundary identity, arbitrary M trace telescope, determinant scaling, first normalized probabilities and contraction estimate. The actual Hilbert/projector identifications, Jacobi and Dirichlet asymptotics, and limiting preparation statement are analytic, not reported as fully mechanized.

**All-degree source binding.** ThiemannAllSiteSignKernels a61fd34b3ac2 now constructs each Legendre value and formal derivative together from its true P₀=1, P₁=x initial data by product-rule recursion. For every index pair and arbitrary rational threshold, induction proves both adjacent derivative relations (not free hypotheses), the full two-label boundary-density identity and the trace primitive for every cutoff. Together with the analytic original Hilbert map this supplies an executable exact kernel for all original rows at rational γ, including 19/80.

**Source-row normalization, independently mechanized for arbitrary pairs.** ThiemannCompactJacobiGram 85b2f9da5d99 constructs R_m(t)=m! P_m^(1,0)(1−2t) by the actual shifted Rodrigues differential step. With compact beta moments a!h!/(a+h+1)! the kernel evaluates the complete overlapping-row Gram G of any two such rows and proves 2(m+1)G_mn=δ_mn(m!)². In particular lower moments are derived, not stipulated, and the n-dependent physical normalization is fixed. Reflection supplies the other weight. This is an independent native checkpoint for the Jacobi sign transform, though analytic onto/physical-domain identification remains as distinguished above.
