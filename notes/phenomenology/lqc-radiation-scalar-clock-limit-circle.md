[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Quantum scalar-clock extension ambiguity induced by any positive conserved radiation diagonal

CP13 analytical theorem for a precisely specified extension of the original Craig epsilon=0 sLQC Jacobi quantization, not an assertion that the complete photon–gravity interaction has already been derived. The original massless-scalar sLQC Jacobi rows and essential self-adjointness have been formally established in this project (SolvableClockVolumeCore.craig_matrix_row, SolvableClockConstraintGraph, SolvableClockConstraintSelfAdjoint). We add the natural diagonal term associated with a fixed positive conserved radiation comoving energy after densitization of the scalar-clock constraint. This is a definite ordering and chosen matter sector for a quantum counterpart of the preceding effective two-fluid scalar-clock horizon, not a claim about all possible quantizations or the actual dynamically created radiation state.

## Exact selected operator

The standard effective radiation matter term is R_c V^-1/3. Multiplying the Hamiltonian constraint by 2V to solve for p_phi² gives the gravitational scalar-clock Θ minus 2 R_c V^(2/3). Since the positive volume operator is diagonal, when the radiation comoving energy is fixed at R_c>0 this suggests the following unambiguous diagonal insertion on the original actual positive-volume Jacobi core. (It is a choice to retain Craig's symmetric gravity ordering and quantize this additional commuting matter coefficient by its diagonal power.)

Let N>=1 be original folded volume in units 4lambda_LQC, and normalize by the gravity coefficient 12pi G. The genuine original entries in this basis are
```
b_N=2 N²,
a_N=(N+1/2) sqrt(N(N+1)), a_0=0,
(J_0 psi)_N=2N² psi_N - a_N psi_(N+1)-a_(N-1) psi_(N-1).
```
Define on c_00(N>=1) in the physical l² volume representation
```
(J_g psi)_N=(2N²-g N^(2/3)) psi_N
           -a_N psi_(N+1)-a_(N-1) psi_(N-1), g>0.
```
The positive coefficient g includes the fixed radiation constant and volume normalization. J_g is a real symmetric Jacobi operator. We prove that the g>0 endpoint at infinity is limit-circle for every g, in contrast to essential self-adjointness of the original g=0 constraint. In particular its deficiency indices are (1,1) and there is a one-parameter family of self-adjoint choices. We also prove the resolvent compactness of each extension. The positive-frequency scalar-clock generator can only be defined after this additional choice and its positive spectral restriction. This is an actual infinite-lattice spectral conclusion for the selected explicit operator, not an effective ODE inference.

## Exact change to difference flux

Consider (J_g-z)psi=0 for any fixed complex z. Put psi_N=u_N/sqrt(N). Multiply by sqrt(N) then divide by N, obtaining the exact equation
```
p_N (u_(N+1)-u_N) - p_(N-1)(u_N-u_(N-1)) + q_N u_N=0,
p_N=N+1/2, q_N=g N^(-1/3)+z/N .
```
The positive-energy sign of g in this oscillatory recurrence is dictated by the *negative* radiation term in the scalar-clock p_phi² operator. Reversing that sign would be a different model.

We now construct an asymptotic fundamental system and prove square summability of all actual tail solutions using only this exact lattice row.

## Controlled discrete WKB basis

Let
```
u_N^±=N^-1/6 exp(± i 3 sqrt(g) N^(1/3)).
```
Treat the expressions as smooth functions u^±(x) for x>0. Their logarithmic derivative is -1/(6x)±i sqrt(g) x^-2/3, so for each fixed derivative order r<=4 their derivatives satisfy |(u^±)^(r)(x)|≤C_r x^(-2r/3)|u^±(x)| on the far tail. A direct second-derivative calculation yields
```
x u''+u'+ g x^-1/3 u = (1/36) x^-1 u .
```
The actual divergence operator can be written
```
N(u_(N+1)+u_(N-1)-2u_N)+(u_(N+1)-u_(N-1))/2 .
```
Taylor estimates on [N-1,N+1] compare it with N u''(N)+u'(N), with remainder bounded by C (N sup|u^(4)|+sup|u^(3)|)=O(N^-5/3 |u_N|). Adding the exact z/N term gives residual
```
r_N^±=p_N (u^±_(N+1)-u^±_N)-p_(N-1)(u^±_N-u^±_(N-1))+q_N u^±_N
     = O(N^-1 |u_N^±|)=O(N^-7/6).
```
This residual is not merely a continuum formal estimate; it is the defect of the exact discrete row.

The approximate weighted Wronskian satisfies
```
p_N (u_N^+ u_(N+1)^- - u_(N+1)^+ u_N^-)
 = -2i (N+1/2)(N(N+1))^-1/6 sin(3sqrt(g)[(N+1)^(1/3)-N^(1/3)])
 -> -2i sqrt(g).
```
This uses the elementary phase increment sqrt(g) N^-2/3 (1+o(1)). It is bounded away from zero at large N.

Define flux v_N=p_(N-1)(u_N-u_(N-1)). For an exact solution Y_N=(u_N,v_N)^T, the transfer matrix is
```
v_(N+1)=v_N-q_N u_N,
u_(N+1)=u_N+v_(N+1)/p_N.
```
It is invertible with determinant one. Set M_N to the two-column approximate fundamental matrix whose columns are (u_N^±, v_N^±). Its first row is O(N^-1/6), second row O(N^1/6), and determinant (up to orientation) is the preceding approximate Wronskian at N-1, bounded away from zero. Let E_N be the exact transfer defect: actual transfer applied to M_N minus M_(N+1) has columns (-r_N^±/p_N,-r_N^±). In the approximate basis the exact coefficient recurrence is therefore
```
c_(N+1)=(I+M_(N+1)^-1 E_N)c_N .
```
Since the inverse matrix has first-column size O(N^1/6) and second-column size O(N^-1/6),
```
||M_(N+1)^-1 E_N||
 <= C [N^1/6 N^-1 N^-7/6 + N^-1/6 N^-7/6]
 = O(N^-4/3).
```
The perturbation sequence is summable. Its ordered product converges to an invertible matrix on the tail (each exact factor is invertible; eventually inverses are I+O(N^-4/3)). Thus coefficient vectors remain bounded and converge for every exact initial datum. It follows that every actual solution of the exact nonreal-energy recurrence has u_N=O(N^-1/6), and
```
psi_N=O(N^-2/3), sum_N |psi_N|²<infty.
```
The proof is uniform for each fixed z and g>0; it is not uniform as g↓0, where the Wronskian limiting magnitude goes to zero. The two normalized actual solutions can in particular be chosen with limiting coefficients equal to the two WKB coordinate vectors.

## Spectral consequences

The half-line Jacobi endpoint at infinity is therefore limit-circle (all solutions of a nonreal-energy row square summable). The finite regular endpoint at N=1 has the original specified left boundary a_0=0. For each z with nonzero imaginary part, its regular left solution is one-dimensional and is automatically square summable at infinity, so the deficiency space on either half-plane has dimension one. A self-adjoint extension requires one additional real phase boundary condition at infinite volume; all extensions agree with J_g on the original finite-support core. This is discontinuous in the radiation parameter at g=0, whose original constraint was essentially self-adjoint.

Each extension has compact resolvent: for fixed nonreal z its Green kernel is, up to a nonzero constant Wronskian, the product of its left regular solution at min(N,M) and its right boundary solution at max(N,M). Both sequences are square summable by the proof. Such a kernel is Hilbert-Schmidt, since the double sum of its absolute squares over N≤M is bounded by the product of the two l² norms, and similarly on the opposite triangle. Hence the self-adjoint spectrum consists of isolated real eigenvalues of finite multiplicity with no finite accumulation. No particular extension or positive-spectrum measure is singled out by the original finite-volume rows. In particular the scalar-clock evolution in the positive sector involves the square root of that extension's positive restriction; it is not determined just by the old g=0 Hilbert transform and clock flow.

This is a real quantum analogue of the preceding effective finite scalar-clock range in the expanding radiation-dominated branch. It identifies the infinite-volume boundary as a new dynamical datum, though it does not prove that a quantum wavepacket reaches that endpoint at the same proper/scalar times as the effective solution.

## Limits

The theorem uses the precise original Craig epsilon=0 symmetric gravity row and the explicitly selected diagonal conserved-radiation insertion. It is not a proof that the true produced quantum radiation stress can be frozen into a constant diagonal comoving energy operator, nor an analysis of full dynamical photons, different relative matter orderings, or other LQC prescriptions. It does not choose an extension by appeal to classical asymptotics. The effective compact scalar-clock interval and this exact limit-circle result are separate conditional constructions, and both require additional physical input before they identify the actual coupled quantum cosmology.
