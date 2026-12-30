[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact quantum rim blocking and genuine four-half-spin tetrahedral angular covariance

CP16 continuum #346. Supplement the exact metric-level rim subdivision of #345 by an original **quantum** blocking identity on the complete positive zero-exterior tree-disk coefficient. The actual normalized Gauss matrices are multiplied, not replaced by a classical metric action. At a genuine degree-three center with all four spins half, its actual integrated Lorentzian Gram transfer is scalar on the full two-dimensional invariant space by exact middle-node permutation symmetry. Thus the true conditional intrinsic angular state and its ordinary regular-tetrahedron mean angles, nonzero angular covariances and noncommuting fluctuations survive every such rim blocking exactly at fixed physical Planck normalization. This is a conditional genuine quantum-geometry statement, with its exact sector weight known positive for the fixed small gamma witnesses; not a claim that the full distribution of physical labels is invariant, or that its shape observables become simultaneously classical under refinement.

## Exact original normalized Gauss transfer under actual rim blocking

Retain the full true zero-exterior tree-disk coefficient from #340, with the true actual diagonal labels j_d, base labels p_t, and all normalized Gauss spaces Inv(V_p⊗∏V_j). At fixed such labels the actual local normalized Gram matrix is V_t(p,j); every one of the m original four-simplex factors around the rim is that matrix with opposite dual basis contractions on neighboring actual t*rim_vertex tetrahedra. Split the ordinary original diagonal face weight as equal halves across its actual two neighboring base triangles. The genuine one-rim-segment kernel on the actual normalized Gauss space of t is then
\[
 K_t(p,j)=\left(\prod_{d\sim t}d_{j_d}^{1/2}\right)V_t(p,j).
\]
Consequently the complete original zero-exterior coefficient on D*C_m is
\[
 Z_m=\sum_{\{p_t,j_d\}}
   \left(\prod_t d_{p_t}\right)\prod_t
     \operatorname{tr}\big(K_t(p,j)^m\big).
\]
Each physical base triangle spin p_t is one actual face and counted once; diagonal j labels m actual rim faces, accounted exactly by the two neighboring half factors. The bivalent normalization factors are already in V_t. Full original spin sums and traces are justified by #338; positivity in this boundary coefficient is #340.

If a fine rim has r m segments and we group every r consecutive ones, the coarse kernel obtained by **exactly integrating every actual internal intervening Gauss index** is K_t^r. Since the diagonal labels are tied around the entire rim only by the actual bivalent constraints, and base labels are already global physical labels, no additional label constraint is introduced in this grouping. The complete fine normalized coefficient equals the sum using m actual coarse blocks of the matrices K_t^r:
\[
 Z_{rm}=\sum_{p,j}\prod_t d_{p_t}\prod_t
               \operatorname{tr}\big((K_t^r)^m\big).
\]
This is an exact quantum transfer-blocking relation on this positive boundary coefficient. It preserves the genuine normalized Hilbert contraction even if K_t has more than one eigenvalue; it does not assert original single-segment EPRL K_t equals its blocked matrix K_t^r. The label weights in the full sum can change. In contrast to using the metric equality of #345 to assume quantum invariance, this identity specifies the actual effective matrix after summing the true intermediate physical tensor indices. It is also valid for keeping a true cut operator insertion at one retained t*rim_vertex position: at fixed labels its conditional Gauss density is K_t^(rm)/tr(K_t^(rm)), exactly the same matrix whether evaluated via r m fine or m grouped blocks.

## The genuine four-half-spin degree-three center is isotropic on its Gauss space

At a true degree-three base triangle t take all three actual diagonal labels j1=j2=j3=1/2 and its actual base face p=1/2. This is a positive-probability label tuple in the complete original coefficient at the fixed small positive gamma of #340, including the genuine three-arm/comb state where its other neighboring labels are summed. The actual Gauss invariant space is the two-dimensional singlet space of four spin-1/2 irreps (pair channels 0,1). Here all three middle bivalent physical paths in the original K5 graph have the same spin j. The original vertex Gram construction is symmetric under arbitrary permutation of those three paths: each carries the same normalized bivalent factor, every link among the three paths is the same true exterior trivial spherical transfer, all middle hyperbolic coordinates are integrated with the same gauge-invariant Haar, and the projection product is permuted unitarily in the actual invariant space. One may choose any actual middle node as common gauge, because the original contracted graph and the invariant middle integration admit that Lorentz gauge fixing; this does not break the true integrated permutation symmetry. The true direct p path remains fixed. Therefore the actual Gram matrix V_t commutes with the representation of S3 permuting the three genuine equal diagonal legs.

This representation is irreducible on the two-dimensional singlet space, and it is useful to check it explicitly rather than assume degeneracy. In real four-spin bit order write scaled invariant vectors
\[
 \begin{split}
 A={}&|0101\rangle-|0110\rangle-|1001\rangle+|1010\rangle,\\
 B={}&2|0011\rangle+2|1100\rangle
       -|0101\rangle-|0110\rangle-|1001\rangle-|1010\rangle .
 \end{split}
\]
They are respectively the singlet-singlet and triplet-triplet-to-singlet pair tensors: A has norm 2, B norm sqrt(12), and their inner product is zero. The four-spin invariant is two-dimensional, so these span it. The genuine exchange operators on middle legs 1,2,3, in this scaled basis, have exact rational matrices
\[
 P_{12}=\begin{pmatrix}-1&0\\0&1\end{pmatrix},\quad
 P_{23}=\begin{pmatrix}1/2&3/2\\1/2&-1/2\end{pmatrix},\quad
 P_{13}=\begin{pmatrix}1/2&-3/2\\-1/2&-1/2\end{pmatrix}.
\]
They are selfadjoint for the true Gram diag(4,12). Lean independently checks all 16 components of the exchanged vectors and their exact Gram, and the matrix commutation consequence. A matrix commuting with P12 must be diagonal; commutation with P23, whose two offdiagonal entries are nonzero, forces its two diagonal entries equal. Thus the original Lorentz Gram transfer V_t=v_t I_2 is exactly scalar on this actual space, not just approximately diagonal. At the fixed small positive gamma of the actual half-spin witness it is positive definite, so v_t>0. Hence for any finite rim length for which the sector weight is nonzero,
\[
 \rho_t=V_t^m/\operatorname{tr}(V_t^m)=I_2/2.
\]
Under actual rim blocking V_t^r remains scalar, so the same true local conditional density is exactly unchanged. The result does not require selecting a singlet basis vector, pure coherent tetra shape, or hidden classical shape. It arises from the original normalized identity trace and permutation symmetry of the actual group integral.

## Actual angle correlations at fixed physical Planck area

For two distinct spin-half flux legs i,j, the ordinary spin exchange operator satisfies
\(J_i\cdot J_j=P_{ij}/2-I/4\).
The intrinsic unit-normal cosine on this fixed-spin four-valent tetra is therefore
\[
 C_{ij}=\frac{J_i\cdot J_j}{j(j+1)}
         =\frac23 P_{ij}-\frac13 I
\]
with two actual eigenvalues −1 and +1/3. No commuting joint angle geometry is assumed. In the genuine conditional normalized state I/2, each exchange has trace zero, and its two eigenvalues ±1 each have probability one half; hence each intrinsic angle cosine mean is −1/3, the outward-normal cosine of the classical regular tetrahedron, despite large quantum variance. The actual ordinary intrinsic flux angles (opposite pair representatives agree on the Gauss space by total closure) have three distinct pair types represented by P12,P23,P13. Their centered operators are \(Z_{ij}=C_{ij}+\frac13 I=\frac23P_{ij}\).

The exact symmetrized covariance in this true conditional state is
\[
 \frac12\operatorname{tr}\!\left[\rho_t(Z_iZ_j+Z_jZ_i)\right]
 =\begin{cases}
 4/9&i=j,\\ -2/9&i\ne j,
 \end{cases}
 \qquad \rho_t=I/2 .
\]
This follows by exact rational matrix trace; each exchange squares to I, and the normalized trace of the product of any two different listed exchanges is −1/2. The covariance matrix has eigenvalues 0,2/3,2/3, with the zero along the sum of the three centered operators (actual Gauss closure). Therefore the genuine conditional local state has the regular-tetrahedron mean but two independent fluctuating local angle combinations. This is measurable quantum intrinsic angular geometry of the actual spacelike cut tetrahedron, not an inferred classical Regge angle from its area alone.

Noncommutation is also quantitative:
\[
 -\operatorname{tr}\!\big(\rho_t[Z_{12},Z_{23}]^2\big)
       =16/27>0 .
\]
This is the actual mean squared Hermitian commutator \(i[Z_{12},Z_{23}]\), not an expectation-value Robertson bound (the linear commutator expectation of the maximally mixed state is zero). The trace arithmetic is exact in the scaled real singlet basis; traces are basis-independent even though that basis is not orthonormal. One can also see the intrinsic scale of simultaneous angular uncertainties for any state on this two-dimensional Gauss space: in the orthonormal scaled basis the three exchanges are Pauli contractions with three unit Bloch axes separated by 120 degrees and summing to zero; their three outer products sum to 3/2 times their common plane projector. For a density Bloch vector r with |r|<=1, sum_i Var(C_i)=(4/9)(3-sum_i(n_i·r)^2)>=2/3. The actual unmeasured conditional state here has sum_i Var=4/3. This explains the physical angular fluctuations quantitatively without asking the angle operators to be simultaneously sharply diagonalizable.

In this same true four-half-spin Gauss space the earlier intrinsic triple-flux square calculation (Q²=3/16 in the cubic normalization of #340) gives a strictly positive scalar volume; that exact volume witness coexists with the nontrivial angular fluctuations. All are local genuine conditional readings of the original positive trace, at fixed positive G,gamma and unchanged area unit. Under exact rim grouping K_t^r they remain precisely as given at fixed physical spin tuple, not because the metric equations force a classical regular tetrahedron, but because the actual integrated quantum Gram matrix is scalar on the irreducible equal-leg invariant representation. The positive conditional event need not have a uniform probability as the entire rim is enlarged; the unrestricted whole-label distribution is not asserted invariant or classical. This result therefore combines the geometric refinement interface of #345 with a genuine finite quantum transfer and local shape readout, while respecting the unresolved full metric-dynamical continuum problem.

Lean EPRLTreeDiskShapeRefinement checks the exact physical scaled basis Gram and all three actual middle-leg swaps, their scalar commutant and the rational intrinsic cosine means, covariances and commutator norm. The original group-integral symmetry, exact quantum blocking and physical conditional trace argument are analytic consequences of the full original unmeasured positive tree-disk amplitudes already proved.
