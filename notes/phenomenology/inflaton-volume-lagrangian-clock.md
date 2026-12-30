[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original massive inflaton exact volume recurrence: maximal Lagrangian physical data and a coherent unitary scalar clock representation

Follow the original densitized massive homogeneous source recurrence of inflaton-volume-pair-physical-transport.md (arXiv:1307.5222v2 (43)–(46), IV.B). That result gave a closed stable adjacent-volume pair image and an exact positive initial-data norm, with pair POVMs as one legitimate readout. Here establish the **maximal** conserved discrete symplectic structure of this actual image and derive a coherent single scalar Hilbert space unitary clock representation from the true pair transfer, valid even at one-slice resonances. This is not the previously obstructed instantaneous positive-frequency scalar-time ansatz. Volume remains the discrete clock; the scalar Hilbert space carries its quantum readout.

## 1. Exact volume current and boundary-selected isotropic physical image

Use a_n=(n+1/2)√(n(n+1)), a_0=0, true massive scalar B_n=2n²−π²/a−c n²φ², a,c>0, and recurrence
a_n Ψ_(n+1)=B_n Ψ_n−a_(n-1) Ψ_(n-1).
For two true scalar Schwartz slice solutions Ψ,Φ, define the sesquilinear skew current
```
j_n(Ψ,Φ)=a_n[〈Ψ_n,Φ_(n+1)〉−〈Ψ_(n+1),Φ_n〉],
```
with Hilbert inner product conjugate-linear in first entry. Substituting the two exact recurrences and using B_n's actual Schrödinger self-adjoint order on Schwartz cancels B_n terms, leaving j_n=j_(n-1). The same identity holds when one solution is distributional in scalar and the other Schwartz by duality of the symmetric scalar expression. The true first-row a_0=0 gives j_1=0 for any two actual initial-data solutions. Thus the physical solution image at each adjacent pair is isotropic for the exact conserved current, and this current is not the positive physical norm (it vanishes identically on this solution space).

Write T_n for the exact original volume transfer polynomials, S_n=(T_n,T_(n+1)):H_osc^(2n)→H_φ⊕H_φ. The previous proof established it is closed injective, its range L_n is closed, and inverse is bounded from ordinary pair norm into oscillator graph domain. The scalar Schwartz input is graph dense and thus its physical pair image is dense in L_n. With ℑ(u,v)=(v,−u), a bounded unitary skew-adjoint operator on the pair Hilbert space, the current is a_n〈(u,v),ℑ(u',v')〉. Therefore L_n⊂(ℑ L_n)^⊥ by the above conserved current.

## 2. Exact maximality of the boundary-selected solution image

Suppose (u,v)∈H_φ⊕H_φ is current-orthogonal to the range L_n. Use the actual backwards recurrence in scalar distributions, starting at this adjacent pair, and determine all earlier slices Ψ_j down to Ψ_1,Ψ_2 (each B_j is a finite scalar differential operator and a_(j-1)≠0 for j≥2). They belong to some negative scalar oscillator order because the given u,v are L² and only finitely many differential-polynomial actions are made. They solve the exact original rows j≥2 as distributions.

Current conservation by duality against any actual physical Schwartz-initial-data solution Φ then gives j_1(Ψ,Φ)=0. At the first row the physical Schwartz solution has a_1 Φ_2=B_1 Φ_1. Consequently
```
j_1(Ψ,Φ)=〈Ψ_1,B_1 Φ_1〉−a_1〈Ψ_2,Φ_1〉=0
```
for every Schwartz Φ_1. Since B_1 is symmetric as a distributional scalar operator, this says exactly a_1 Ψ_2=B_1 Ψ_1, the missing true boundary condition. Thus the entire pair (u,v) is (T_n Ψ_1,T_(n+1) Ψ_1) distributionally, with both outputs in L² by hypothesis.

The earlier maximal oscillator-domain proof extends from arbitrary negative oscillator order: T_(n+1) is its principal composition of shifted harmonic isomorphisms plus a two-order-lower polynomial. If its distributional application is L² and the input is in some finite negative scale, use the shifted composition inverse to gain two oscillator orders repeatedly (the L² right side gains 2n, lower term gains two). Thus Ψ_1∈H_osc^(2n). This puts the actual pair in L_n. We have proved
```
L_n=(ℑ L_n)^⊥,
L_n^⊥=ℑ L_n.
```
So the true source boundary selects a closed **maximal Lagrangian** subspace of the actual complex pair Hilbert space with its nondegenerate skew-Hermitian current. This is stronger than mere vanishing current on exact solutions and rests on the true massive global ellipticity. It identifies precisely the full compatible pair condition without positing an extra scalar-time boundary.

## 3. Canonical coherent positive representation of actual adjacent-volume physical data

Let S_n=U_n G_n^(1/2) be the closed polar decomposition from the preceding packet, G_n=S_n* S_n≥c_n I. The isometry U_n:L²→L_n is surjective onto the closed range; write U_n=(A_n,B_n') as its bounded scalar Hilbert components (B_n' denotes the component, not the source harmonic matrix B_n).
The exact normalization gives
```
A_n* A_n+B_n'* B_n'=I,
A_n* B_n'=B_n'* A_n
```
where the second relation is current isotropy. Maximality also means [U_n,ℑ U_n] from two copies of initial L² onto the pair Hilbert space is unitary: its column ranges L_n and ℑL_n are orthogonal complements. Its row identities give
```
A_n A_n*+B_n' B_n'^*=I,
A_n B_n'^*=B_n' A_n*.
```
It follows that both coherent combinations V_n,±=A_n ± i B_n' are genuine unitaries of the scalar Hilbert space onto itself, by their left and right products. This is not just an isometry into a potentially proper subspace (maximality was essential).

Equivalently consider the actual complex combination of the true pair transfer,
Z_n,±=T_n ± i T_(n+1), D(Z_n,±)=H_osc^(2n).
Its norm equals that of S_n on this domain by exact zero current; hence it is closed with Z_n,±*Z_n,±=G_n as positive graph form. Its polar factor is precisely V_n,±, therefore Z_n,± is onto L² with bounded inverse into H_osc^(2n) using G_n^-1/2 and the earlier graph estimate. Thus even if a real individual volume slice fails to distinguish initial states, the coherent pair combination gives a genuine scalar Hilbert chart with stable recovery. The normalization is fixed by the actual operator G_n, not by separately renormalizing each solution's pair length. In particular
```
V_n,±= (T_n ± i T_(n+1)) [ (T_n* T_n + T_(n+1)* T_(n+1)) ]^(-1/2)
```
where brackets denote the closed graph positive form, and the product extends to the exact unitary just proved.

For either fixed sign, define the scalar readout at adjacent volume n,n+1 of the initial physical vector f to be V_n,± f. The positive physical norm is exactly preserved, and successive readout representations are related by the genuine explicit unitary V_m,± V_n,±*. It composes exactly on the entire initial-data completion. This is a particular canonical volume-pair representation derived from the actual recurrence and real boundary condition, not the unnormalized recurrence made unitary on ordinary later slice norms, nor a positive/negative scalar-frequency decomposition. At n=1 the underlying initial physical L² already carries the source scalar PVM; the coherent pair representation can be used at every n including n=1.

## 4. Actual scalar observable algebra and the sign-symmetric pair POVM

In the coherent scalar representation, transport the true scalar coordinate and canonical momentum PVMs back to the initial physical Hilbert space by V_n,±:
```
E_(φ,n,±)(B)=V_n,±* E_φ(B) V_n,±,
E_(π,n,±)(B)=V_n,±* E_π(B) V_n,±.
```
These are ordinary positive normalized PVMs, with self-adjoint generators V_n,±* φ V_n,± and V_n,±* π V_n,± on their transported domains. They satisfy the exact Schrödinger Weyl commutation relations by unitary conjugation. This gives a coherent choice of canonical scalar relational readout for the actual volume pair, not a new dynamical equation for φ-clock. The transported state is the normalized coherent superposition of the adjacent recurrence slices, not the bare scalar value at one of them.

The earlier pair POVM (ordinary scalar projection acting on both components and compressed by U_n) now has a precise interpretation. For any scalar bounded effect E,
```
U_n* (E⊕E) U_n
 = A_n* E A_n+B_n'^* E B_n'
 = (V_n,+* E V_n,+ + V_n,-* E V_n,-)/2.
```
So the pair measurement is exactly the equal sign-averaged mixture of the two coherent unitary readout conventions, not an arbitrary replacement of canonical scalar dynamics. The source recurrence is real, so conjugation commutes with T_n, preserves G_n and A_n,B_n' and exchanges V_n,+ and V_n,-. The pair effect is naturally sign-symmetric; either coherent sign gives its own well-defined quantum representation even though no scalar-time positive-frequency choice exists. This is a positive source-dependent derivation of the physical readout alternatives.

## 5. Additional exact high-scalar-energy consequence and scope

T_n G_n^-1/2 is compact: G_n^-1/2 maps boundedly into H_osc^(2n) by the stable two-slice graph estimate, while T_n has order 2(n−1) and the two-order oscillator embedding is compact. Thus A_n is compact, and B_n'^* B_n'=I−A_n* A_n. Along any sequence of normalized initial states weakly escaping to high scalar oscillator energies, the normalized pair representation has first component probability tending to zero and second tending to one. This quantifies the genuine asymmetry of consecutive-volume graph orders and does not assert that the true unnormalized earlier slice amplitude vanishes. It follows from the full original scalar elliptic transfer, not from a large-mass fit.

The maximal Lagrangian condition, exact coherent unitary volume-pair normalization, and canonical positive scalar readout algebra close a well-defined version of the source's physical initial-data clock. They are compatible with the actual homogeneous constraint and its boundary. No claim of equality with the unique undensitized source's lapse spectral rigging or its zero-fibre local dictionary is made; that separate pointwise/mass-weight comparison remains open. Likewise this is not a proof of full inhomogeneous renormalized constraint volume evolution.

Lean boundary: InflatonVolumeLagrangianClock.lean checks the source current cancellation, first boundary, coherent complex norm and sign-mixture identities; maximal distributional Lagrangian proof, closed-range polar unitary and scalar physical readout are analytic proofs.
