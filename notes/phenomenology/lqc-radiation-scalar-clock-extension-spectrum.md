[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Physical spectral consequences of the selected radiation scalar-clock limit-circle operator

CP13 analytic sequel to lqc-radiation-scalar-clock-limit-circle.md. Same original Craig epsilon=0 symmetric sLQC gravity row and explicit additional diagonal term -g N^(2/3), g>0 (one precise conserved-radiation ordering), not the full produced-photon quantum theory. Earlier proof established (1,1) deficiency indices via true discrete WKB, with every self-adjoint extension having Hilbert-Schmidt resolvent and hence purely discrete spectrum. We now characterize the occurrence of positive and negative physical energies, the extension choice for any given eigenvalue, and the finite-volume-moment threshold of their normalized exact eigenstates.

## Both signs have infinitely many actual eigenvalues

Recall the exact Jacobi operator on c_00:
```
(J_g psi)_N=(2N²-gN^(2/3))psi_N
 -(N+1/2)sqrt(N(N+1))psi_(N+1)
 -(N-1/2)sqrt(N(N-1))psi_(N-1).
```
Here N>=1, and the missing N=0 state gives the prescribed finite endpoint. Every self-adjoint extension agrees with this core. On a normalized individual site ket e_N the quadratic form is 2N²-g N^(2/3)→+infty. Hence each extension is unbounded above.

For the other sign choose a real nonzero smooth bump chi supported in (1,2), and finite volume vectors psi_N^(R)=u_N^(R)/sqrt(N) with u_N^(R)=chi(N/R). The norm squares sum |chi(N/R)|²/N→int_1^2 |chi(x)|² dx/x>0. The exact gravity part of the quadratic form is
```
<psi,J_0 psi> = sum_(N>=0) (N+1/2)|u_(N+1)-u_N|² ,
u_0=0.
```
This follows by summation of the exact edge difference squares (boundary u_0=0 gives precisely the missing-site diagonal term). In the bump support the weights are O(R), number of terms O(R), and each smooth difference is O(R^-1), so this form is O(1). The radiation part is
```
-g sum_N N^(2/3)|psi_N|²
 = -g sum_N N^(-1/3)|chi(N/R)|²
 ~ -g R^(2/3) int_1^2 x^(-1/3)|chi(x)|² dx .
```
After normalization this tends to minus infinity. Thus every self-adjoint extension is also unbounded below. Since each has compact resolvent, its spectrum has infinitely many positive and infinitely many negative eigenvalues, each of finite multiplicity with no finite accumulation. The scalar-clock positive-frequency space is therefore nontrivial and infinite-dimensional, but excludes the negative spectral sector and depends on the extension.

## Arbitrary real eigenvalue can be selected by the infinite-volume phase

For every real z, the same exact recurrence has a unique (up to scalar) regular solution satisfying the left endpoint row. All its solutions are square summable at infinity by the preceding WKB argument, which was proved for fixed complex z and applies in particular to real z. The regular solution u_z is in the maximal Jacobi operator domain since its row is z times itself.

There is a single real self-adjoint boundary condition at the limit-circle endpoint, parameterized by a one-dimensional Lagrangian line in the real two-dimensional asymptotic boundary data space. We detail why the regular nonzero real solution determines one, rather than lying in all such domains. In divergence-flux variables p_N=N+1/2 the boundary form is the limit of
```
p_N (u_N conjugate(v_(N+1))-u_(N+1) conjugate(v_N)).
```
Take as v a second real linearly independent solution of the tail equation of the same real z, extended through the finite sites using that recurrence except possibly its first row. It is square summable in the physical psi basis; the first-row defect is finite support, so v belongs to the maximal domain. Its Wronskian with the regular u_z is a nonzero constant at all tail sites by the exact recurrence. Therefore u_z does not have zero boundary pairings with every maximal-domain vector, and is not in the minimal closed domain. Its nonzero boundary data line is a real isotropic line (self-pairing of a real solution vanishes). It thus selects exactly one self-adjoint endpoint condition containing u_z, and z is a genuine eigenvalue of that extension. Since the regular solution space at the left endpoint is one-dimensional, that eigenvalue is simple. No distinct self-adjoint condition includes the same real eigenvalue, since it would require the same regular solution's nonzero boundary line.

Thus in this selected operator one can choose an infinite-volume extension to include any prescribed real z, including arbitrary positive scalar momentum squared up to the fixed normalization. This is not a physical prescription for choosing the phase; it identifies concretely how the extension freedom affects actual energy spectra. No two extensions are silently equated in forming the positive-frequency clock Hilbert space.

## Exact eigenstate volume-moment threshold

The exact tail transfer construction in the preceding packet yields more than an upper bound. For every nonzero actual solution there are coefficients c_+,c_- not both zero, not generally the same for different energy levels or boundary conditions, with
```
psi_N = N^(-2/3) [ c_+ exp(3i sqrt(g) N^(1/3))
                       + c_- exp(-3i sqrt(g) N^(1/3)) + o(1) ] .
```
Indeed the error of the coefficient transfer is summable and the limiting coefficient map invertible, so both coefficients cannot vanish for a nonzero solution. The o(1) term tends to zero uniformly along the lattice tail. This applies to every normalized exact eigenstate of every extension, including every positive-energy eigenstate of the physical scalar-clock sector.

The physical volume operator V is diagonal proportional to N. For p<1/3 the expectation <V^p> is finite: |psi_N|²=O(N^-4/3) and the series sum N^(p-4/3) converges. For p>=1/3 it diverges, despite possible oscillatory cancellation between the two phases. To prove the lower bound, write t=N^(1/3), F(t)=c_+ e^(3i sqrt(g)t)+c_- e^(-3i sqrt(g)t). It is a nontrivial continuous periodic combination. There exists a subinterval of its phase period of fixed positive length on which |F|≥2delta>0, repeated in infinitely many disjoint t intervals translated by successive periods. For all sufficiently large such intervals the o(1) error is at most delta, so |psi_N|²≥delta²N^-4/3 on their sites. Each t interval at large integer translate m contains at least positive const*m² lattice values of N, and N is comparable to m³ throughout it. The weighted moment contribution on that interval is therefore bounded below by a positive const times
```
m²*(m³)^(p-4/3)=m^(3p-2).
```
For p>=1/3 this is a nonsummable series (at the threshold harmonic). Hence <V^p>=infty for every p>=1/3. The critical exponent is sharp, and it is smaller than the first volume moment. In particular even <a>=<const V^(1/3)> is divergent in every energy eigenstate of the positive sector. A pure exact energy eigenstate evolves only by a scalar phase under the chosen positive square-root clock generator, so these moment statements are true at every scalar time; the probability measure nevertheless remains normalized.

We make no claim that every superposition or semiclassical state has the same moment threshold, or that no useful bounded physical observable or wavepacket exists. The result is a precise property of the **normalizable actual eigenstates** of all extensions of this explicitly chosen radiation diagonal, and it is nonuniform as g→0. The added radiation quantum model, its boundary extension, and the true dynamically produced matter correlations remain distinct physical inputs.
