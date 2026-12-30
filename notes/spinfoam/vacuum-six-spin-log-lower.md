[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Positive-CM vacuum diagonal: candidate logarithmic lower bound
**Analytic proof packet pending independent verification. Not an end-to-end Lean result.**
In the actual sewn diagonal vacuum (b=0, equal orientation normalization), the proposed theorem is that the unrestricted positive sum diverges at least logarithmically, and the finite-spin cutoff on a compact full-dimensional positive-CM comparable strict tetrahedral shape box, e.g. near the regular tetrahedron, is Θ(log K). No full-graph upper bound: flat/hierarchical sectors may dominate. This nondegenerate logarithmic sector agrees with Riello 2013 §§7,9, Eqs. 9.12–9.15 (arXiv:1302.1781), not a claim of new physics. Explicit Hessian and lattice anti-cancellation are the contributions.

## Exact scalar and normalization
For vacuum each admissible trivalent SU₂ intertwiner is unique. Put L=(n1+n2+n3)/2, l_ij=(n_i+n_j−n_k)/2. Normalized spinor polynomial, up to fixed sign:
```
I(u1,u2,u3)=[n1!n2!n3!/((L+1)!∏ l_ij!)]^(1/2) ∏[u_i,u_j]^(l_ij).
```
Schwinger-boson contraction or beta/Kronecker normalization. On balanced triples Σn_i N_i=0, |[u_i,u_j]|²=L l_ij/(n_i n_j). Stirling gives |I|=D^−3/4 m(a)(1+O(D^−1)), m>0 smooth. Normalize out this peak to define complex phase S with Re S≤0, equality iff triples close. Complex tilt yields exp(−cD|F|²), so Re S≤−c∑|F_i|². On a balanced triple the full horizontal derivative of log I vanishes: holomorphic spinor section with vertical coherent connection, modulus stationary kills both horizontal directions. Direct check: u_e north, other azimuths φ,φ+π; l_ef cot(θ_ef/2)=n_e n_f sin θ_ef/(2L) and n_f sin θ_ef=n_g sin θ_eg. Thus d log I=Σ_e n_e ⟨u_e,du_e⟩ as ambient one-form at balanced configurations.

Left covariance separates common H³ center, relative x1=0, weight G(x2,x3,x4)=∫dy ∏φ(d(y,x_i)); smooth near compact relative balls, G(0)=∫φ⁴>0, derivatives dominated by Cφ⁴. Exact scalar V(n) integrates 3 relative H³ boosts (9 dimensions), 6 actual CP¹ rays (12), angular mass, six d_e factors from rank-one T and four normalized polynomials. Directed i→j: input J unit(X_i†z), sink unit(X_j†z), boost phase exp[iγ n_e(log a_j−log a_i)/2], a_i=z†X_iX_i†z. Hopf phases cancel across edges. Diagonal coefficient fixed positive normalization ×∏d_e |V(n)|². Smooth rotation-invariant cutoff to small relative boosts incurs O(e^−cD) from complete-cluster estimate.

## Hessian and two critical orbits
At balanced configuration z-edge derivative of Im S proportional to
```
(Im+γ Re)[ z† (H_j/a_j−H_i/a_i) dz ], H_i=X_iX_i†.
```
The antiunitary source reverses Berry sign; boost log ratio contributes real parts. Vary dz and i dz horizontally: complex covector must vanish, both normalized H images of z agree. Translate i to identity: transported endpoint projectors are axial Cartan eigenrays whenever separated. Force closure then forces whole cluster coincident or negative-CM normal layout, by resolved-edge geometry lemma. For coincident cluster opposite edge directions and exact closure construct complementary Euclidean tetrahedron; nondegeneracy yields two mirror 3D proper-rotation orbits. At these configurations z derivatives cancel pairwise. Normalized Hermitian boost has zero horizontal Berry term; γ term pairs site boost with summed outgoing flux zero. Center G is real positive, no phase.

For 21 real variables at either orbit write relative infinitesimal boosts b_i, b1=0, δH_i=b_i·σ. A real vector in nullspace of negative-semidefinite Re Hessian has δF_i=0. The single-site trivalent closure map is submersive (three tangent planes span R³); each input variation δF=0 extends to balanced curves at that site independently. Differentiate the ambient one-form formula along them to evaluate full z-covector. At identity the z variation terms cancel except boost difference. In Im Hessian nullspace for every actual edge ray z and horizontal dz:
```
(Im+γ Re){ z†[((b_j−b_i)·σ)−(N_e·(b_j−b_i))I] dz }=0.
```
Both horizontal directions imply b_j−b_i parallel to N_e. More directly the complementary tetrahedron 0,p=B23,q=B31,r=B12 has p,q,r linearly independent: κ12 r+κ23 p+κ31 q=(b2−b1)+(b3−b2)+(b1−b3)=0, so b1=b2=b3=0. b4 is parallel to nonparallel B14=q−r, B24=r−p ⇒ b4=0. Remaining δF=0 angular variations only common rotation by Euclidean rigidity. For complex symmetric H=B+iC, B≤0, H(u+iv)=0 implies uᵀBu+vᵀBv=0, hence Bu=Bv=Cu=Cv=0. Complex Hessian invertible in the 18-dimensional normal space; not claiming real negative definiteness.

Use complex stationary phase in compact relative ball. Free common compact orientation; proper stabilizer trivial, SU₂ center parity cancels, positive Jacobian/orbit volume. Away from critical orbits real phase negative or complex gradient nonzero. Bracket zeros exponentially small by strict l_ij/D. Uniformity on compact box from gaps/normal Hessian. Leading amplitude nonzero separately because local measure, G(0), peak factors and determinant numerator nonzero. 18 normals D^−9, four peak factors D^−3, six T dimensions D⁶:
```
V(n)=D^−6 [ C₊(a)e^{iΦ₊(n)}+C₋(a)e^{iΦ₋(n)}+O(D^−1)]
```
|C±| uniformly bounded below, no claim their sum stays away from zero.

## Adjacent admissible shift
Compare all-even n, n′=n+2e (one ordinary spin). Strict triangles and parity preserved. Same old phase at each old saddle; shift inserts at each incident vertex i
```
O_i=[u_e,u_f][u_e,u_g]/[u_f,u_g].
```
Boost phase squared equals 1 at saddle; dimension ratio tends 1. Factorial ratio √[(n_e+1)(n_e+2) l_fg /((L+2)(l_ef+1)(l_eg+1))] smooth positive on patch. Use independently controlled shifted phase away from both saddle neighborhoods, no division by brackets globally. North at endpoint i, other spinors (c_f,e^{iφ}s_f),(c_g,−e^{iφ}s_g): O_i=e^{iφ}s_f s_g/(c_f s_g+s_f c_g) up to fixed sign. South at j, opposite transverse azimuths ψ,ψ+π: O_j=−e^(−iψ)c_h c_k/(c_h s_k+s_h c_k) up to fixed sign. Denominators and factors nonzero. Product phase φ−ψ mod π, planes of distinct faces meeting at edge, sin θ bounded away from zero on nonflat patch. Mirror conjugates spinors, preserving real sign convention, magnitudes (J included). Thus saddle multipliers L₊,L₋ are distinct uniformly: |L₊−L₋|≥c.

With X±=C±e^{iΦ±(n)}, D⁶(V(n),V(n′)) equals [[1,1],[L₊,L₋]](X₊,X₋) + uniform o(1); smallest singular value uniformly positive. So |V(n)|²+|V(n′)|²≥cD^−12, yielding A(n)+A(n′)≥cD^−6 with true ∏d_e. Disjoint dyadic blocks all six even labels in [D,(1+δ)D], pair n_e divisible by 4 with n′_e≡2 mod4, interior ends truncated by 2. ≥cD⁶ pairs per large dyadic D, ≥c per block. Other labels nonnegative in this diagonal normalization. Proposed full cutoff lower bound ≥c log K, combined with O(log K) on this compact patch only. Leading constant and flat/hierarchy unrestricted upper still open.

Core receipt: MelonVacuumAdjacentBranch a015d6450bed009590aec560605b364853f95cde2b6936f275899a2b66309402 checks bracket/neighbor determinant identities, not complex stationary phase.
