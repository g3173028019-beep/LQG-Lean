[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original noncompact scheme-B Gowdy full constraint: extension-independent nonzero physical spectral channel, including the zero threshold

Use the original source arXiv:1006.2369v2, (2.7)–(2.11),(4.1)–(4.3), with its positive rational angular orbit ε=2, λσ*=λδ*=1. Previous scheme-B constructions dealt with actual finite geometry compressions, first-row recurrence or pure vacuum homogeneous riggings. Here no volume or anisotropy projection is made in the Hamiltonian: on the entire original volume×rational-angular×all-mode balanced Fock Hilbert space one obtains true spectral convergence for every self-adjoint realization extending the source finite-support action. In particular 0 and a whole continuous spectral interval belong to its essential spectrum, with an exact independently normalized zero-threshold state scaling.

## 1. Genuine full constraint has real self-adjoint extensions

The dense original domain D0 consists of finite-support geometry vectors tensored with finite occupation vectors in the net θ-momentum-zero Fock subspace, and their finite sums. The interaction acts into the full Fock space (its infinite paired-creation tail is square summable as established earlier), and the exact geometry has finite shifts. On D0
```
C = G⊗1 + A⊗H0 + B⊗Hint
G=−(ΘθΘσ+ΘσΘθ+ΘθΘδ+ΘδΘθ+ΘσΘδ+ΘδΘσ)/(16πG_Nγ²)
A=2π |pθ|,  B=R(Θσ+Θδ)² R/(16πγ²),
R=[1/|pθ|^(1/4)]².
```
All directional Θ have pure imaginary real-shift matrix elements in the positive octant, so the products of two and the R multipliers give real geometry matrices on D0. The Fock operators in this occupation basis are real matrices, preserve the balanced space and are symmetric on finite occupations. Consequently C is symmetric, densely defined and commutes with the original basis complex conjugation J on D0. Its closure has conjugate deficiency spaces of equal dimension (J sends ker(C*−i) bijectively to ker(C*+i)). Thus self-adjoint extensions exist by von Neumann. Real ones can be chosen: take an orthonormal basis e_j of the positive defect and unitary U e_j=J e_j extended linearly; the graph domain v+Uv for positive defect v is invariant under J. No essential self-adjointness or uniqueness is claimed.

Use any such extension, real or not, denoted C_ext. The following comparison estimates are independent of the extension, since only its action on D0 and the universal nonreal resolvent bound are used.

## 2. Exact trivial-character comparison is a square of a known source directional operator

In the source sector use v=2+4n. Temporarily include intermediate shifts v=2m, m≥1, with n'=m−1. At angular Fourier trivial character, every multiplicative rational translation acts as 1 (a comparison character, not an original normalizable angular basis vector). The three original (2.8) operators then coincide: on positive v the signs are + and sin(b)=(T_+−T_-)/(2i), so the off-diagonal magnitude for a +2 shift is πγℓ_Pl² sqrt(v(v+2)) = aθ sqrt((n'+1)(n'+2)), aθ=2πγℓ_Pl². The vanishing v=0 factor supplies the exact left endpoint. A phase gauge i^n' turns the imaginary antisymmetric shifts into real positive Jacobi hopping without changing squared spectral laws, including the spectral law of the initial δ0.

Call this exact self-adjoint one-step Jacobi comparison L. Carleman divergence is immediate; its source coefficients are the SU(1,1) comparison of the earlier canonical note with parameter 2, c=0, a=aθ. Its vacuum δ0 density is
```
ρ_L(t)=|Γ(1+i t/(2 aθ))|²/(π aθ),
ρ_L(0)=1/(π aθ).
```
The trivial-character two-step gravitational comparison is precisely J0=−k L² on the even n' subspace, k=6/(16πG_Nγ²)=3/(8πG_Nγ²), since all six ordered products in G coincide with L². The original v=2+4n is exactly the even n' sector, reducing L² by parity. The gauge for L only changes signs of the two-step hopping by a harmless unitary, and is fixed in the inclusion below to reproduce the original signs. The square is not a square of a truncated volume operator.

Finite support in this even space is a graph core of J0. To see it, δ0 is cyclic for L and its polynomial images are finite support, while the spectral density above has exponential decay. In L²((1+t^4)ρ_L dt), polynomials are dense: if a function is orthogonal to all polynomials, Cauchy–Schwarz against the exponential moments shows its signed measure's Fourier-Laplace transform analytic near the real axis, with all derivatives at zero vanishing; Fourier uniqueness gives zero. By reflection symmetry of ρ_L the even polynomials are dense in the even spectral subspace. Odd/even site parity becomes sign reflection t↦−t (since the real Jacobi operator anticommutes with site parity and leaves δ0 even). Therefore the claimed graph core follows. The squared δ0 spectral probability is the pushforward by E=−k t² and has support the complete negative half-line including zero.

## 3. Actual full noncompact geometry prepares this comparison, with no Hamiltonian truncation

Let f_j be a normalized finite-support angular Følner vector on Q_{>0}²: use both copies of the prime exponent box [−j,j] over the first j primes, and all other prime exponents zero. For every fixed angular rational translation T, ||T f_j−f_j||→0 by the finite-box boundary proportion. Thus for every finite-volume scalar vector u (on the actual v=2+4n semilattice)
```
||G(u⊗f_j)−(J0 u)⊗f_j||→0
```
in the original angular and volume Hilbert space, using only finitely many translations and their finite actual volume coefficients. Include the harmless fixed gauge of §2 consistently in u if using the real Jacobi convention.

For each j choose a small positive rational q_j. The actual anisotropy translation U_q on first rational label is unitary, commutes with each rational translation and with G, and changes both inverse-triad factors by q each and the free coefficient by q^-2, as shown in the preceding exact matrix-rescaling packet. Set
```
I_j u = u⊗U_(q_j) f_j⊗Ω,
```
where Ω is the original balanced Fock vacuum. This is an isometry for the full scalar volume Hilbert space, not just a finite cutoff. For finite-volume u its image belongs to the original D0. The true A H0 action there is exactly zero because H0Ω=0, but B Hint is not zero: its actual norm is q_j² ||B(u⊗f_j)|| sqrt(ζ(2)), using the infinite exact pair-creation vacuum tail. On finite-volume basis vectors through volume index j these are finitely many finite norms, since B has finite volume/angular shifts. Choose q_j so their maximum times q_j² is at most 1/j, and also all first angular labels of U_(q_j)f_j are ≤1/j. Both are possible with positive rational q_j. It follows for every finite-volume u
```
||C_ext I_j u − I_j J0 u||→0,
I_j u ⇀0.
```
The weak escape is due to the support of the actual original first rational label approaching zero with no label equal to zero. It is independent of the size of the angular box. This establishes the true coupled full operator comparison without compressing its action in volume, angles or Fock modes.

## 4. Extension-independent actual spectral convergence and essential spectrum

For z nonreal and any scalar u in the finite-support graph core,
```
||(C_ext−z)^(-1) I_j (J0−z)u − I_j u||
  ≤ |Im z|^-1 || I_j J0 u−C_ext I_j u|| →0.
```
The range (J0−z) of the core is dense by self-adjointness and the graph core result. Uniform bounds on the resolvents and I_j extend this to every scalar h:
```
||(C_ext−z)^(-1) I_j h − I_j (J0−z)^(-1)h|| →0.
```
The estimate is uniform over all actual extensions. The resolvent algebra and uniform approximation on the one-point compactification extend it to continuous functions vanishing at infinity (products via the same isometry argument); for normalized scalar h the actual spectral measures converge weakly, since their total masses are one and the limiting measure has mass one. Thus actual PVM intervals with boundary of zero limiting measure converge, by continuous upper/lower approximations, also uniformly over extensions. Bounded continuous functions, including exp(-it⋅), converge in the induced strong comparison for fixed h by tightness. For t on compact intervals this is uniform, by approximating the bounded equicontinuous family after a large spectral cutoff; this is an actual full physical constraint evolution parameter channel, not yet a deparametrized volume clock.

Additionally every E≤0 is in the essential spectrum of C_ext. The reference J0 has full support there, and approximate eigenvectors can be chosen normalized finite-support u_j with ||(J0−E)u_j||≤1/j by its graph core. After fixing u_j choose a larger angular-box index and sufficiently small rational q in §3 to make the exact coupled residual ≤1/j and angular support first label ≤1/j. The resulting original normalized D0 vectors are weakly zero and have ||(C_ext−E)I_j u_j||→0. Weyl's criterion proves the extension-independent essential half-line, including constraint zero. No conclusion about the full spectral type at a fixed original angular state or about positive energies is implied.

## 5. Exact original zero-threshold spectral scaling in this prepared channel

For the true normalized original vectors I_j δ0, the full C_ext spectral probabilities converge to the exact negative law E=−k t² with t density ρ_L. In particular
```
lim_j 〈I_jδ0,1_{[-r,r]}(C_ext)I_jδ0〉
       = ∫_{|t|≤√(r/k)} ρ_L(t)dt
       = (2/(π aθ √k)) sqrt(r)+o(sqrt(r))  (r↓0).
```
There are no reference atoms at endpoints. Smooth rescaled windows admit the equivalent limit density on the negative side, ρ_L(√(-E/k))/√(k(-E)). Thus the threshold is not a normalizable zero eigenvector of this comparison; the natural limiting spectral normalization is r^-1/2, with the exact coefficient given above. For each r_j↓0 one may choose a sufficiently late actual preparation index from the uniform comparison such that the spectral-probability error is ≤r_j, producing a diagonal sequence with the same true coefficient in the original full operator independently of its selected self-adjoint extension. The physical near-zero states can then be prepared by the actual narrow spectral projection and normalized, with constraint residual at most r_j. This does not exchange limits at a fixed normalizable original geometry probe, and is not a group averaging theorem for all original scheme-B states. It is a genuine near-constraint spectral state construction in the full coupled noncompact geometry, using every Fock mode in the action.

## Scope

The exact symmetric minimum operator and real self-adjoint extensions, essential negative half-line, full-action spectral/dynamical comparison, and explicitly normalized zero-threshold spectral states above are positive constructions. Choice/uniqueness of extension, fixed-geometry zero rigging, and stable volume-clock transfer with full angular/Fock coupling remain separate. The comparison is a prepared geometric limit in tiny λσ and large corresponding λθ; it is neither an assertion that the full Fock vacuum is invariant nor an artificial vacuum truncation.

Lean boundary: SchemeBGowdyFullVacuumSpectralChannel.lean checks the six actual source products, directional-square normalization, exact rational rescaling and square Jacobian/sign. The self-adjoint extension, comparison graph core, all-mode actual resolvent/PVM convergence, and threshold states are analytic proofs.
