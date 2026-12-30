[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original full massive longitudinal hybrid source has exact all-pair angular charge sectors and physical rotation-compatible signed realizations

This is the actual full uncompressed longitudinal source with the established renormalized minimal graph and original densitization, arXiv:1307.5222v2 (51)–(52). Its real sine/cos pairs enter with identical source coefficients, even the noncommuting gradient and derivative corrections. Derive its all-mode conserved angular charges, not merely the usual total torus momentum. They are exact quantum numbers of the retained quadratic perturbation operator with homogeneous quantum coefficients. No full signed extension or zero-shell existence is presumed.

## 1. Circular Fock variables for the genuine T³ modes

Choose the actual representative nonzero wavevectors n∈Z³ with first nonzero component positive; each j has two real modes c,s. Their original dimensionless frequency is w_j=2π|n_j|. The circular oscillators are
```
b_(j,+)=(a_c−i a_s)/√2,   b_(j,−)=(a_c+i a_s)/√2,
L_j=b_+†b_+−b_-†b_-.
```
The transform is a unitary two-mode one-particle basis change, preserving fermion-free bosonic CCR and total number. A real spatial phase rotation of the pair multiplies the circular modes by opposite phases (choose the spatial-momentum sign convention by L_j). Consequently the actual torus translation generator is Σ_j n_j L_j, up to the common spatial frequency factor and simultaneous sign convention; its zero eigenspace is precisely the original residual translation constraint.

Because the source coefficients in Eq. (51) depend on j's frequency but not on c,s, its number, real pair and imaginary pair terms combine exactly as
```
N_c+N_s = N_+ + N_-,
X_c^+ + X_s^+ = 2(b_+†b_-† + b_+ b_-),
X_c^- + X_s^- = 2(b_+†b_-† − b_+ b_-).
```
Check the products without assuming annihilators commute with their adjoints: cross terms cancel by taking equal c/s weights; the creation part (a_c†)²+(a_s†)² equals 2b_+†b_-†, and the annihilation part similarly, using only the different-mode CCR. Each source pair creation adds one to both circular occupation numbers, annihilation removes one from both. Hence every L_j is preserved individually, including the actual full background C₀, the true G_op mixed source, and the specified UV subtraction, which have no circular charge by themselves.

The original regulator profiles depend only on frequency and preserve equal sine/cos weights. The actual controlled high-mode generator for the dense full-source graph uses X_c^-+X_s^- and thus preserves every L_j. The same holds for U_R=exp(i a⊗K_R), its all-mode U, and actual original M^(±1/2). This is exact even though other source coefficients do not commute with a. No background compression or conditional diagonalization is needed.

## 2. Actual infinite Fock direct sum, and full minimal graph reduction

The original noncompact homogeneous Hilbert factor is tensored with the bosonic Fock space over countably many genuine real modes. Its circular occupation basis is indexed by finite-support nonnegative integer sequences of n_(j,±). Thus the joint charge configurations ℓ=(ℓ_j)_j form the countable set of finite-support integer sequences. In a given ℓ sector define r_j=min(n_(j,+),n_(j,−)), the neutral pair occupation. Then
```
n_(j,+)=r_j+max(ℓ_j,0),  n_(j,−)=r_j+max(−ℓ_j,0),
N_j=2r_j+|ℓ_j|.
```
The permitted r configurations are again finite-support nonnegative integers. The corresponding joint Hilbert projectors P_ℓ resolve the identity strongly on the actual Fock Hilbert space. Restricting to the original physical residual translation sector retains exactly ℓ with Σ_j n_j ℓ_j=0 (a finite sum on each configuration). This includes nonzero individual charges: take n₁=(1,0,0), n₂=(0,1,0), n₃=(1,1,0) and ℓ=(1,1,−1), or integer multiples; their minimal circular Fock occupancy is 3|ℓ₁|, without any net momentum. There is no identification of net momentum zero with every pair individually neutral.

Let D be the original dense renormalized test graph (actual Gaussian-analytic background×finite Fock occupation dressed by the full U, with M^-1/2 when unnormalized). Each P_ℓ preserves that D: on a finite bare real occupation polynomial the circular basis change acts in finitely many modes and the same total occupation, so projection preserves finite occupation span. It commutes with the actual full moving U_R,U and all genuine finite renormalized source cutoff actions on D. Their norm graph convergence then gives S P_ℓ f=P_ℓ S f on D for the full minimal closed source S=C_min. Boundedness of P_ℓ and closedness of S extend this through graph closure.

In particular S restricts to the closed densely defined symmetric S_ℓ on H_ℓ=P_ℓH, with its actual projected source test graph a graph core (approximate in the full graph and apply P_ℓ). It has exact decomposition
```
S=⊕_ℓ S_ℓ,
D(S)={f=⊕f_ℓ : f_ℓ∈D(S_ℓ), Σ ||S_ℓ f_ℓ||²<∞}.
```
Indeed necessity follows by applying the bounded reducing projections, and sufficiency by finite partial sums converging simultaneously in Hilbert norm and source action and closedness of S. The same holds for normalized and original unnormalized S. Its adjoint is the direct sum of S_ℓ*, as follows by testing finite support in the definition of adjoint and square-summability of representing action vectors. This is a decomposition of the actual infinite interacting graph, not just a formal commuting polynomial identity.

## 3. Real signed realizations preserving every genuine charge

Let J be the original simultaneous scalar/geometry/Fock conjugation used in the proven global reality of the full graph. In the real occupation basis J exchanges circular + and − modes, hence J P_ℓ J=P_(−ℓ). Alone, this does not show the deficiency indices equal inside a nonzero individual-charge sector.

Define the unitary R of all sine parity reversals, the second quantization of the diagonal one-particle map a_s↦−a_s for all wavevector pairs, a_c↦a_c. Even though infinitely many signs are flipped, this is a well-defined ordinary Fock unitary (its action on each basis occupation is the finite sign product). It exchanges the circular modes too, R P_ℓ R=P_(−ℓ), and commutes with the full source graph including UV dressing: each source monomial uses either the real mode number or its square/pair creation. It preserves the physical translation-zero sector because it sends a simultaneous translation phase rotation to its inverse. It commutes with J (real diagonal signs).

Therefore J_0=R J is an antiunitary involution commuting with S and preserving each separate charge H_ℓ. The genuine deficiency vectors of every S_ℓ at +i and −i are exchanged by J_0. Each S_ℓ admits a self-adjoint extension A_ℓ, specifically a real one obtained by choosing an orthonormal basis of its positive deficiency space and mapping that basis linearly to its J_0 conjugates in the negative deficiency space; standard symmetric extension domain then remains J_0 invariant. The direct sum A=⊕ A_ℓ is a genuine self-adjoint extension of the actual signed minimal S, with the domain defined by the sum of squared actions. It commutes strongly with all joint charge spectral projectors (and hence with every single L_j). This selects existence of a whole family compatible with the actual conserved physical quantum numbers; it does not select a unique such extension or imply all extensions must respect them.

If desired one can preserve the original J and R individually as well: for nonzero ℓ choose a representative of the pair {ℓ,−ℓ}, choose its J_0-real extension and define the other as R A_ℓ R. Then R interchanges the two; from J=R J_0 it follows both symmetries are respected. In the ℓ=0 sector J,R both preserve the subspace and R commutes with S there; split it further into the ±1 R eigenspaces and choose J-real extensions there. This works also for any original finite cutoff where the same charges, R,J preserve its genuine graph.

For the canonical positive minimal-master construction proved earlier, no signed selection is needed at all:
```
M_min=S* S=⊕_ℓ(S_ℓ* S_ℓ),    ker M_min=⊕_ℓ ker S_ℓ.
```
This follows directly from the closed residual forms or the direct sum adjoints. The actual physical translation constraint keeps the same zero total momenta. The source graph Galerkin test spaces can be chosen from charge-pure projected original tests and preserved by their moving cutoff lifts. Then all canonical master readouts are exactly block diagonal already at the finite residual-Gram level, not just asymptotically. For any charge-preserving signed selection A, every bounded positive spectral window r_ε(A) has the same block diagonality, as does any subsequent zero-shell rigging pairing if it exists. In an extant nonzero physical zero sector, L_j is thus a conserved genuine Dirac quantum number, with spectral projections descending to the physical inner product. No nonzero kernel or regular signed zero density is proved solely from the symmetry.

## 4. Actual SU(1,1) radial occupation dynamics retains the charges

At each original pair, within the fixed ℓ_j sector write |r⟩ for its radial neutral pair occupation. On this basis the exact original Fock number and pair operators have actions
```
N_j |r⟩ = (2r+|ℓ|)|r⟩,
E_+ |r⟩ = √[(r+1)(r+|ℓ|+1)] |r+1⟩,
E_- |r⟩ = √[r(r+|ℓ|)] |r−1⟩,
```
where E_+=b_+†b_-†, E_-=b_+b_-, and the last is zero at r=0. The actual commutators on finite occupations are
```
[E_-,E_+]=N_j+1,   [N_j,E_±]=±2E_±,
K₀=(N_j+1)/2,   K_0(K_0-1)-E_+E_-=(ℓ²−1)/4 .
```
Thus the true SU(1,1) pair representation has index (|ℓ|+1)/2, rather than universally the neutral index 1/2. Keep its exact representation on the real angular sectors, rather than identify all net-translation-zero states with same neutral vacuum ladders. All original coefficients a,d,C,G_op multiply these true radial matrices without commuting with one another, and the actual normalized source pair term acts as
```
(w+(2a-d)/w-C/(2w³)) N_j
 +(2a/w-C/(2w³))(E_++E_-)
 +2 i πG G_op(E_+−E_-)/w²
 + 2 a²/w³ · 1_(w>W).
```
The last constant is exactly the previously stated fixed high-tail subtraction convention. The other modes and C₀ remain in the full constrained graph. This is a genuine source equation for every permitted ℓ sector and evaluates all charge-preserving, but radial-occupation-changing transitions, including the original coefficient containing Λ₀π².

## 5. Exact true radial PDE for a finite selected pair in the full source

For this one arbitrary pair remove its two-mode high squeeze from the factor U, as in the previous original mixed-source domain theorem, while keeping all other modes and the same renormalized cutoff/subtraction. Within the pair's angular charge ℓ choose ordinary 2D Schwartz wavefunctions e^(iℓθ)F(r), for example F compact smooth supported strictly inside (0,∞). In the unit angular norm convention u(r)=r^(1/2) F(r) and radial Hilbert norm ∫|u(r)|² dr. On these exact tests,
```
q_c²+q_s² = r²,
p_c²+p_s² = −∂_r² + (ℓ²−1/4)/r²,
{q_c,p_c}+{q_s,p_s} = −2i (r∂_r+1/2).
```
Derive the first two by polar Euclidean coordinate change and ∂_θ e^(iℓθ)=iℓ e^(iℓθ), then conjugation by r^(1/2). For instance
    (∂_r²+r^-1∂_r−ℓ²/r²)(r^-1/2 u)=r^-1/2[u''+(1/4−ℓ²)u/r²].
The dilation follows directly from q·p+p·q=−2i(r∂_r+1) on 2D radial F, and the same unitary. All other true quantum background and Fock degrees remain spectator variables on which the displayed operator coefficients act noncommutatively. By the previously proved compact smooth background-spectral vector-valued section theorem, any such finite selected-pair test tensored with all other genuine dressed finite-occupation tests can be admitted into the actual full C_min domain: undo the omitted pair's finite squeeze in its ξ-dependent bare section. On compact ξ support this finite-dimensional canonical transformation maps Schwartz continuously to Schwartz and its derivatives are polynomial generator applications; all needed finite number and free-energy graph moments are therefore controlled. No altered extension at r=0 is imposed by this test argument.

The radial differential expression of the original combined pair is exactly
```
B_w (−∂_r²+(ℓ²−1/4)/r²)
 + A_w r² −2i D_w (r∂_r+1/2) + E_w,
A_w=w/2+2a/w−d/(2w)−C/(2w³),
B_w=w/2−d/(2w),
D_w=πG G_op/w²,
E_w=−w−2a/w+d/w+C/(2w³)+ (2a²/w³)1_(w>W).
```
All background operators here are the exact uncompressed source coefficients, so neither B_w nor A_w is assumed scalar or semibounded. The centrifugal correction between two angular sectors is genuinely Δ(ℓ²) B_w/r² and need not have fixed sign. The underlying bare finite pair occupation states have regular u(r)=r^(|ℓ|+1/2) times smooth even Gaussian-polynomial functions, including the regular neutral behavior with no log term. These are actual Fock-domain tests, not a proof of the maximal coupled radial differential domain or boundary uniqueness at r=0 when unbounded background coefficients can cancel the kinetic term. In particular the usual scalar radial Laplacian's limit-point property cannot simply be transported to this noncommuting coupled C_min.

This yields a precise full-source sector equation with true source radial potential, physical translation-compatible charges, and all-mode graph/signed-realization symmetry. No claim that all the charge sectors have zero spectral support, unique signed self-adjointness, or a physical radial clock of the full interacting model. The earlier leading commuting radial zero-channel theorem does not account for B_w,D_w and the remaining actual background dynamics; full signed zero density in the radial sectors remains the main gap. The all-pair symmetry is exact for the given quadratic hybrid source and its specified renormalization, not for arbitrary nonlinear higher perturbation interactions.

Lean verifies exact circular coefficient cancellations, occupation changes, radial Casimir and full source radial coefficients; the actual infinite graph decomposition, real sector extensions, master/rigging sector preservation and radial Hilbert identities are analytic.
