[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A true zero-energy Schur-slope lower certificate for a finite-volume common physical atom

CP18 canonical. Unlike an upper Christoffel polynomial estimate, this criterion supplies an explicit **positive lower bound** and an actual normalizable exact shared zero construction if the needed finite trial sequence can be certified. It works with the original bounded resolvents of the HLL positive local roots and no ordinary common operator core or self-adjointness of the underlying signed radicands is assumed. A vanishing shorted action alone is NOT sufficient: the complement's genuine threshold resolvent moment is decisive. For the unresolved nondegenerate fixed-volume HLL kernel no qualifying numerical or analytical zero-slope sequence is claimed here.

## 1. Positive bounded diagnostic and chosen real geometric detector

Keep fixed graph, microscopic Planck and all original positive represented local roots h_j at the vertices for Gaussian and Brown. On the actual Gauss Hilbert space set
  K=I−Σ_j w_j(I+h_j/E_j)^(-1),   w_j>0, Σ w_j=1, E_j>0 fixed.
By the true positive form-sum characterization and the scalar resolvent spectral theorem, 0≤K≤I and ker K=ker H_G ∩ ker H_B exactly (canonical-original-bounded-krylov-physical-kernel.md). This remains true without identifying any unrestricted signed minimal/maximal domain or evaluating a common product of different h_j. It is a diagnostic, never a replacement physical Hamiltonian.

Let R be any genuine finite-rank projection onto chosen Gauss states with positive AL volume and finite spin/color support (one can take an exact regular geometry/volume window). Q=I−R is the full complement, including every unmeasured singular or large-spin state, not a spin cutoff on intermediate images. Decompose the actual bounded K as
  A=RKR,  C=QKR,  D=QKQ on Ran Q,
  K=[[A,C*],[C,D]].
All blocks are bounded, A,D≥0. From positivity of the real whole K, for v in Ran R and w in Ran Q the exact Schwarz inequality is
  |<w,Cv>|²≤<v,Av><w,Dw>.
Thus Cv is orthogonal to ker D. The bounded functional on Ran sqrt(D), defined by sqrt(D)w↦<w,Cv>, has unique Riesz representative Uv∈closure Ran D with ||Uv||²≤<v,Av>. The actual spectral theorem identifies U=D^(-1/2) C, with inverse on the strictly positive D spectrum and zero on its kernel; this is a genuine bounded finite-input map, not an assumed bounded inverse of D. In particular the finite shorted matrix
  S=A−U*U
is nonnegative. The exact completion of the square is
  <v+w,K(v+w)>=<v,Sv>+||sqrt(D)w+Uv||² .
Hence a small full original K energy with fixed R component is a real variational statement about the actual complement, including arbitrary mixed parity.

## 2. Necessary and sufficient normalizable condition and exact atom Gram

Define T=D^(-1) C on those v∈Ran R for which the actual inverse vector exists, i.e.
  ∫_(λ>0) λ^-2 d<Cv,E_D(λ)Cv><∞.
There is no hidden zero-atom term here, since Cv⊥ker D as proved above. Let
  E=ker S ∩ Dom T ⊂ Ran R .
This is a linear subspace of the finite-dimensional Ran R and therefore closed. On E the finite-input map T is bounded, though its norm could be arbitrarily large as the graph or chosen R changes.

For a prescribed R component v, there is an actual Hilbert vector ψ with Kψ=0 and Rψ=v **if and only if** v∈E. Indeed the two nonnegative terms in the completed square must vanish. The second has a solution w exactly when Uv belongs to the range of sqrt(D), equivalent by spectral calculus to Cv∈Dom D^-1. One solution is w=−Tv; all others differ by w_0∈ker D. Then positivity of K implies Kψ=0, which is the actual original common kernel. Conversely any true zero satisfies both conditions. A zero eigenvector of S alone might fail the threshold integrability condition even at one fixed finite-volume detector.

The actual kernel therefore decomposes orthogonally into the graph of −T over E and the purely complementary ker D. The latter is genuinely a zero sector of K since positivity also makes C* annihilate ker D. The natural graph map J_E:v↦v−Tv has Gram I_E+T* T and is orthogonal to ker D. Therefore the common atom projector P_0=1_{0}(K) has exactly the following finite compression:
  R P_0 R = ι_E (I_E+T* T)^(-1) ι_E*,
with ι_E:E↪Ran R. This is an ordinary normalizable Hilbert projection formula, not a spectral weight assigned by hand to the threshold. In particular if v≠0 satisfies the two conditions,
  ||P_0 v||² ≥ ||v||⁴/(||v||²+||Tv||²)>0,
since ψ=v−Tv is a true zero and <ψ,v>=||v||². The normalized such ψ has actual R probability ||v||²/(||v||²+||Tv||²)>0. Both are genuine finite-volume/noncollapsed *weights*. They do not assert sharp finite-volume support of every component in the complementary correction.

## 3. A directly sufficient quantitative slope, including a finite trial-vector test

For ε>0 define the actual finite shifted Schur matrix
  S_ε=A−C*(D+ε I)^(-1) C .
It is PSD, decreases to S in finite norm, and its exact spectral difference on v is
  <v,(S_ε−S)v>/ε = ∫_(λ>0) d<Cv,E_D(λ)Cv>/[λ(λ+ε)].
As ε decreases this increases to ||Tv||², possibly infinity. Consequently for any fixed nonzero v the **single uniform estimate**
  <v,S_ε v> ≤ L ε
as ε→0 is necessary and sufficient for v∈E with ||Tv||²≤L. Necessity uses the preceding finite threshold moment and S v=0; sufficiency follows first by the zero limit and positivity of S, then monotone convergence in the actual complementary spectral measure. This is the slope rather than only the intercept: an O(ε^α) with α<1 does not certify a physical atom.

Equivalently the exact bounded block resolvent of the original diagnostic satisfies
  R(K+ε I)^(-1)R=(S_ε+ε I_R)^(-1).
This follows by eliminating the genuinely invertible complementary D+ε, not finite numerical truncation. For unit v with the uniform Schur slope bound, Cauchy-Schwarz in the positive finite inverse gives
  ε <v,(S_ε+ε I)^(-1)v> ≥ 1/(1+L).
The actual spectral limit ε(K+ε)^(-1)→P_0 strongly rederives the same explicit nonzero atom lower bound. For a whole subspace E_0⊂Ran R with uniform quadratic slope L||v||² the same bound holds for every vector in E_0, hence the true atomic Gram has rank at least dim E_0 and its compression there is bounded below by 1/(1+L).

This slope has a genuine **finite trial certification** using only the actual original local resolvents, without guessing D's spectral density. Completing the positive shifted complementary square gives the ordinary variational formula
  <v,S_ε v>=inf_(w∈Ran Q)[<v+w,K(v+w)>+ε||w||²].
Since K is bounded, one may restrict trial vectors to the exact finite-spin Gauss core in the complement (the physical finite geometry projection R preserves its finite spin blocks). Thus a **sufficient constructive certificate** is a sequence ε_k↓0 and true finite w_k∈Ran Q with a uniform physical correction norm ||w_k||≤M and
  <v+w_k,K(v+w_k)>≤L_1 ε_k.
At these ε_k the Schur slope is bounded by L_1+M². Monotonicity of the threshold integral in the exact formula then gives the same bound for ||Tv||²; a subsequence is sufficient, not a continuum of externally prescribed ε tests. For unit v the resulting exact physical point vector has R weight ≥1/(1+L_1+M²). In fact the mere existence of one fixed detector component v plus bounded complement vectors with K-energy tending to zero already gives true kernel existence by weak compactness and bounded positive energy: a subsequence has nonzero weak limit with R component v, and K^1/2 kills it. No *strong spin tightness* of the entire apparatus is required for such an atom certificate; the fixed finite geometric amplitude prevents weak escape. The exact Schur formula additionally identifies the minimal-norm complementary correction and sharper attainable positive weight.

This can be validated using the earlier genuine finite/local resolvent variational estimates. On a true finite trial f=v+w_k,
  <f,Kf>=||f||²−Σ_j w_j <f,(I+h_j/E_j)^(-1) f>.
Every finite certified LOWER bound on the actual individual positive resolvent quadratic form gives a rigorous UPPER bound on the true K-energy of f. Such bounds do not need the full root action on f to be approximated in operator norm. This is the opposite direction from the finite Krylov/Christoffel upper test of the atomic Gram, and makes the simple variational minimization on bounded complement norm a possible practical route to a positive finite-volume point certificate. A tail sequence with only small energy but R component approaching zero (the existing large-volume weak-null preparations) does not satisfy it. A diverging complement correction can give S=0 without any normalizable solution. No finite trial arithmetic certificate by itself establishes the required arbitrarily small-energy limit.

## Source and limitation

This is the exact finite-block resolvent alternative to the formal chain approach of Guedes et al. arXiv:2412.20272v2 §X and the original HLL bounded Krylov atom diagnostic. The chosen local roots remain the true actual represented operators; the common positive kernel test is independent of whether their signed nonclosed parents are essentially self-adjoint. The formula can equally be used on the positive original graph-changing Master by using K=I−(I+M/E_*)^-1; the previously established native QSD regular atom supplies test sectors there. For the full fixed-volume HLL vacuum, neither the vanishing shorted matrix nor its linear slope on any specified nonzero regular v has yet been proved. This is a genuine necessary/sufficient quantitative lower-test interface, not a claim that an untested threshold is a point eigenstate.

**Verification boundary:** the separate finite Lean certificate checks the completion/minimum and positive atom lower scalar inequalities. Riesz, actual spectral limits, block resolvent identity and weak compactness are analytic arguments on the defined original bounded operator.
