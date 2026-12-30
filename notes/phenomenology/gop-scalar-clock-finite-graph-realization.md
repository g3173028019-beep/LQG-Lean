[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Existence of a self-adjoint realization of the actual finite-graph scalar-clock vacuum gravity Hamiltonian

CP13 analytic result, not an essential-self-adjointness theorem and not the matter-coupled Hamiltonian. The finite companion checks exact recurrence algebra only. Uses original Gambini–Olmedo–Pullin 2023 arXiv:2311.05766 Eq.10,12,23. It closes the previous dense-domain issue in the actual macroscopic finite graph, including exact zero-gradient atomic sectors, without replacing the symmetrized operator by a diagonal function of C.

## Original operator and conclusion

Use a finite radial graph, fixed radial area labels, fixed mass, deficit and polymer rho, and a fixed full countable Bohr shift lattice at each vertex. The previous two packets describe the original bounded operators
```
J_i=a(S_i+S_i*−2)+V_i,
a=1/(4rho²), V_i=R_i² v_rho(epsilon_i+d_i n),
C_i=r_S-b_i c+b_i J_i,
D_i=(C_{i+1}-C_i)/Delta,
B_i=sqrt(|D_i|), Q_i=|E_i^phi|=ell_Pl |mu_i|.
```
Here V_i is the exact positive Thiemann regularization, with inverse-square leading tail. The original Eq.23 vacuum gravitational expression is
```
H_grav=(F Delta/(2 sqrt(2))) sum_i (Q_i B_i+B_i Q_i).
```
We assume each vertex is macroscopic enough that g_i=R_i²/(a d_i²)>1/4. This is uniform in any fixed polymer and shift-label convention at sufficiently large radius. No restriction on equality/coincidence of the actual atomic C_i eigenvalues is needed.

We prove:
* There is a dense conjugation-invariant common domain in which every original ordered product Q_i B_i and B_i Q_i is well defined.
* The displayed finite sum is symmetric and real on that domain. Its closure has equal deficiency indices; hence at least one self-adjoint extension exists and generates a unitary finite-graph vacuum scalar-clock evolution.
* The result covers all exact zero-gradient spectral subspaces, so there is no need to exclude exceptional deficit values or assume away degeneracy. It does not prove essential self-adjointness, characterize all extensions, select a unique physical evolution, or establish stability of the negative-gradient branch under that evolution.

This is complementary to the previously proved failure of the whole finite-support Bohr domain: we do not quietly use that invalid core.

## Absence of threshold atoms and localization of all atomic eigenvectors

We recall J_i has essential band [-4a,0], with open-band absolutely continuous matrix spectral measure proved via the two cyclic Jost solutions in gop-scalar-clock-sqrt-domain.md. Positivity of V_i implies there is no spectrum below -4a. Nor is -4a an eigenvalue: J_i+4a=a(2+S+S*)+V_i>=0. Its zero-eigenstate would have ||(S+1)psi||²=0, impossible for a nonzero square-summable full-line sequence.

At the upper threshold 0, on either tail the exact recurrence is
```
psi_{n+1}-2psi_n+psi_{n-1} = -q_n psi_n,
q_n=V_i(n)/a = g_i/n² + O(n^-3).
```
We include a direct regular-singular proof for the supercritical g_i>1/4 case. On the positive tail put v_n=n(psi_n-psi_{n-1}) and u_n=(psi_n,v_n)^T. Then
```
psi_{n+1}=(1-q_n)psi_n+v_n/n,
v_{n+1}=-(n+1)q_n psi_n+(1+1/n)v_n,
u_{n+1}=[I+A/n+O(n^-2)]u_n,
A=[[0,1],[-g_i,1]].
```
The exact transfer matrix is invertible (determinant (n+1)/n). Its indicial matrix A has eigenvalues 1/2±i tau, tau=sqrt(g_i-1/4)>0. Therefore ||n^A||≤C n^1/2 and ||n^-A||≤C n^-1/2. Set w_n=n^-A u_n, defining these powers by the finite matrix exponential. The recurrence becomes
```
w_{n+1}=(I+O(n^-2))w_n.
```
Indeed (1+1/n)^A=I+A/n+O(n^-2), and the product of norms of (n+1)^-A and n^A is bounded. The tail product converges to an invertible matrix since the perturbation norms are summable and every factor is eventually invertible with inverse I+O(n^-2). Thus for any nonzero solution w_n→w_infty≠0, with error O(n^-1). Consequently
```
psi_n=n^1/2 (A_0 cos(tau log n)+B_0 sin(tau log n)) + O(n^-1/2).
```
A_0 and B_0 cannot both vanish because their values are the first-component coefficients of w_infty and (A-I/2)w_infty/tau, and the first row of A is (0,1). The nontrivial trigonometric combination has absolute magnitude bounded away from zero on infinitely many logarithmic intervals of fixed positive length. Their site intervals contain arbitrarily many integers tending to infinity. Thus psi is not square summable. The upper threshold has no atom.

Every remaining atom is an isolated eigenvalue lambda>0 above the essential band of J_i. Its eigenfunctions decay exponentially on both tails. One direct proof: choose a sufficiently far half-chain where ||V_i||≤lambda/2 and impose Dirichlet at its endpoint. The tail operator has supremum at most lambda/2 because free kinetic is nonpositive, so the gap of lambda from that tail spectrum is at least lambda/2. The eigenfunction restricted there is its tail resolvent at lambda applied to a single endpoint source given by the preceding site. Conjugate the tail by exp(theta n) for theta sufficiently small, using bounded truncated exponential weights initially. The hopping changes by norm O(theta) uniformly in truncation, so the conjugated resolvent remains bounded via the Neumann inverse estimate. The source has bounded weighted norm. Monotone convergence then gives exponential l² decay. The reflected tail is the same. Hence all atomic eigenfunctions are in Dom(|mu_i|^p) for every finite p. In particular there is no residual upper-threshold atom with an unknown radial-position domain.

## Actual joint zero-gradient sectors

All D_i are defined by the tensor-product commuting C_i spectral resolutions. A joint spectral condition D_i=0 means equality of the two neighboring C eigenvalues. In a product spectral measure, the energy diagonal has no mass if at least one of the two measures is nonatomic, by Fubini. Thus every such zero-gradient event is supported on common discrete atoms of C_i and C_{i+1}, and both factors are their corresponding localized eigenvectors. There are at most countably many such pairs. (No assumption that different radial vertices' sets of atoms are disjoint.)

The Hilbert space is the finite orthogonal sum over subsets Z of gradient edges of the joint spectral projections
```
P_Z= product_{i in Z} 1_{0}(D_i) product_{i notin Z} (1-1_{0}(D_i)).
```
Within a given sector with Z nonempty, resolve the vertices incident to its zero edges into the countable joint choices of atomic eigenvalues consistent with those equalities. Each fixed choice is a closed tensor subspace obtained by fixing those vertices' finite-multiplicity real eigenspaces and leaving the remaining vertices arbitrary. The product spectral projection for the nonzero edges then selects the corresponding portion of this subspace. If Z is empty no vertices need to be fixed.

For each such fixed-atom tensor subspace, start with finite linear combinations of tensors phi of the localized fixed-atom eigenvectors at the specified vertices times ordinary finite-support states at all remaining vertices. These are dense in that tensor subspace before the nonzero-edge restrictions, and belong to Dom Q_i for every vertex. Eigenvectors can be chosen real since each C_i is real. Each phi is already in the kernel of every D_i for i in Z.

For i notin Z, choose real C-infinity cutoffs F_{epsilon,i}(t), zero for |t|≤epsilon, approaching 1 for every t≠0 as epsilon↓0 and with compact support large enough to cover the bounded spectrum up to a common cutoff identically one there. Set
```
psi_epsilon = (product_{i notin Z} F_{epsilon,i}(D_i)) phi.
```
Their strong limits are exactly the desired nonzero-edge projections of phi. They are still in the kernel of the zero edges, because all gradient operators commute.

## Domain of the actual ordered products and dense realization

We use the bounded commutator fact established in the preceding packet. At every vertex and for every gradient edge, [Q_i,D_k] is bounded: either the vertex is not incident and commutator is zero, or the diagonal potentials commute and the shift changes |mu| by at most d. The bounded finite-band D_k preserves Dom Q_i. Therefore for a smooth compactly supported function f, f(D_k) preserves Dom Q_i, by the Fourier representation and ||[Q_i,e^(it D_k)]||≤|t| ||[Q_i,D_k]||, with integrable weighted Fourier transform. This also applies to the compact smooth function sqrt(|t|) F_{epsilon,i}(t) because the cutoff vanishes on a neighborhood of the cusp.

Thus each psi_epsilon lies in Dom Q_i. For i in Z, B_i psi_epsilon=0, so Q_i B_i psi_epsilon exists. For i notin Z, combine the B_i factor with its smooth cutoff F_{epsilon,i}(D_i). All gradient factors commute, and every resulting function preserves Dom Q_i. Hence B_i psi_epsilon lies in Dom Q_i for every edge. The other ordering B_i Q_i exists because B_i is bounded at fixed finite graph. This proves simultaneous membership in the domain of all actual anticommutator summands.

Take the finite complex linear span of these constructed states over every Z, every compatible fixed-atom choice, every finite-support remainder and every epsilon. It is dense: the orthogonal Z decomposition covers the whole Hilbert space; the countable atom decomposition covers each imposed equality sector; and the smooth nonzero-edge cutoffs converge strongly to the remaining exact-sector projections of the dense tensor set. All states and operations are invariant under complex conjugation, so this domain is conjugation-invariant. The argument is not invoking density of projections of finite-support vectors in the unbounded graph norm; it proves ordinary Hilbert-space density and actual ordered-product domain membership separately.

On this common domain H_grav is symmetric, since <phi,Q_i B_i psi>=<Q_i phi,B_i psi>=<B_i Q_i phi,psi> and the reversed identity follows similarly. Its real coefficients, real shift/potential operators and real spectral functional calculus imply complex conjugation K commutes with H_grav. A densely defined symmetric operator is closable; its closure S is again real. Because K S*=S* K, conjugation maps ker(S*-i) antiunitarily onto ker(S*+i). Thus the deficiency indices coincide. Von Neumann's extension theorem supplies a self-adjoint extension of S (possibly the unique closure if both indices vanish). Its exponential gives a true unitary group on the original finite-graph vacuum gravity Hilbert space, without declaring C_j and E_j diagonal in the same improper basis.

The extension can moreover be selected real: choose an orthonormal basis e_k of the positive deficiency space, and the negative-deficiency basis K e_k. The linear unitary U e_k=K e_k defines a conjugation-invariant extension domain Dom S ⊕ {x+Ux}; conjugation swaps the two components. Such a realization has K exp(-itH) K=exp(+itH). This is a possible physical time-reversal-compatible choice, not a demonstrated unique boundary condition.

## Scope

- We establish actual self-adjoint-extension existence of the original vacuum gravitational finite-graph anticommutator in the macroscopic full-shift sector, including coincidence of atomic C labels, with no need to alter the operator's action on the constructed domain.
- We have not proven essential self-adjointness or that any extension obeys positivity, semiboundedness, selected discrete constraints, physical negative-gradient sector invariance, semiclassical flow, or its full coupling to matter.
- The proof uses g_i>1/4 to exclude unknown threshold atoms. That assumption holds in the macroscopic asymptotic regime discussed by the source. Smaller R or endpoint boundary conditions on a truncated half-lattice require separate threshold analysis.
- The finite Lean companion is only algebra for the exact transfer recurrence, indicial polynomial and lower edge factor. The analytic spectral, domain and extension proofs require a future general-purpose formal spectral theory bridge.
