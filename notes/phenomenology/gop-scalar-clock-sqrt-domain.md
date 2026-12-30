[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact original scalar-clock square-root anticommutator: a nontrivial Bohr domain obstruction and a repair domain

CP13 analytic theorem and finite algebra companion. Original source: Gambini, Olmedo, Pullin arXiv:2311.05766 Eq.10,12,23; source sequel arXiv:2402.02587 Eq.4–5. This is about the actual original operator with Thiemann inverse and sine term, not the WDW/delta-spectrum approximation. It establishes the failure of one natural operator domain, not nonexistence of all self-adjoint realizations.

## Statement

Freeze a radial graph and two neighboring vertices j,j+1. On each selected full Bohr shift lattice mu=epsilon+d n, the actual C_i has bounded nearest-neighbor form
```
C_i=r_S-b_i c+b_i J_i,
J_i=a(S_i+S_i*−2)+R_i² v_rho(mu_i),
a=1/(4rho²), b_i=i Delta,
v_rho(mu)=729/(4096rho^6)(|mu+rho|^(2/3)−|mu−rho|^(2/3))^6.
```
As in preceding packets, later radius normalization b_i=x_i does not affect this result provided b_{j+1}-b_j=Delta. Write D=(C_{j+1}-C_j)/Delta and B=sqrt(|D|). The exact original gravitational term (2023 Eq.23) contains |E_j^phi| B+B |E_j^phi|, with unbounded |E_j^phi|=ell_Pl |mu_j|.

Assume the two C_i bands overlap in their interiors. This occurs in the asymptotic shell: the intervals are [r_S-b_i(c+rho^-2), r_S-b_i c]; for c>=0 and b_j rho^-2>Delta c the overlap is nonempty, and the other endpoint margin is b_j rho^-2+Delta(c+rho^-2)>0. We prove
```
B (delta_0 tensor delta_0) notin Dom(|mu_j|).
```
The two factors here are the individual Bohr shift-sector basis states at index 0 (not necessarily mu=0), or any product with finite-support spectators. Thus the ordinary anticommutator is not defined on the entire finite-support Bohr core. The other ordering B|E_j^phi| is defined there and cannot fix the undefined first product as an ordinary operator sum. This does not exclude quadratic form definitions, smaller dense domains, special self-adjoint extensions, or an invariant physical sign branch after further analysis.

The issue is a genuine open-band energy diagonal singularity in the square root of the difference. It is not due to an inverse-triad singularity at mu=0.

## One-site exact spectral coordinate regularity

We give the needed detail, because the original v has only O(n^-2) decay and it would be incorrect to assume without proof the finite first moment sum |n| |v_n|<infty.

For one fixed vertex, divide the Jacobi operator by its constant hopping and shift its constant diagonal. The tail potential q_n is real with q_n=O(|n|^-2), q_{n+1}-q_n=O(|n|^-3) on either tail. This follows from the actual real fractional-power regularization at fixed R_i,rho,d. For any compact k interval I subset (0,pi), represent the right Jost solution as f_n(k)=exp(i n k) m_n(k) (or conjugate, depending on the boundary-value sign). Its Volterra equation on the right tail is
```
m_n(k)=1+sum_{m>n} K_{m-n}(k) q_m m_m(k),
K_l(k)= ±(exp(2 i k l)-1)/(2i sin k)
```
with the overall harmless sign determined by the recurrence convention. The two estimates we need are
```
|m_n-1|≤C/n,  Lip_I(m_n)≤C/n, n sufficiently large.
```
Proof with finite truncations q_m 1_{m≤N}: the kernel K is uniformly bounded on I; for n sufficiently large the tail sum of |q_m| is small enough for the Volterra equation to contract in the sup norm, giving |m_n|≤2 and |m_n-1|≤C/n independently of N. In particular |m_{m+1}-m_m|≤C/m.

Differentiate the finite Volterra equation. Its forcing term is the sum of a regular O(1/n) contribution (derivative of the denominator) and a bounded prefactor times
sum_{m>n} (m-n) q_m m_m exp(2 i k (m-n)).
For w_m=(m-n) q_m m_m, the total variation on this tail is O(1/n): expanding w_{m+1}-w_m yields terms bounded by C/m² using q_m=O(m^-2), first difference O(m^-3), |m_m|≤2 and |m_{m+1}-m_m|≤C/m. The cut at N adds at most C/N. Also |w_m|≤C/m and w_m→0. Abel summation using that the partial geometric sums are bounded uniformly on I therefore bounds the oscillatory forcing by C/n. The equation for the differentiated solution has the same small-tail Volterra operator; its sup norm on m≥n is bounded by C/n. This proves a uniform Lipschitz bound for truncated m_n. The Volterra solutions converge uniformly to the infinite solution (kernel bounded and q summable), so the limiting m_n has the same Lipschitz bound. Finite recurrence extends local Lipschitz regularity to every fixed n. The left tail is identical after reflection. In particular the weak derivative of the remainder exp(i n k)(m_n-1) is uniformly O(1) on compact open-band intervals.

For reference, the standard discrete Jost recurrence and Green formula are treated in Egorova, Kopylova, Teschl, J. Spectral Theory 5 (2015), 663–696, DOI 10.4171/JST/110. The local tail-Lipschitz argument above is included specifically to avoid assuming their stronger weighted-tail hypotheses where inapplicable.

## Matrix spectral transform and radial position Sobolev implication

Use the two cyclic site vectors delta_0,delta_1 for each full-line Jacobi operator C. They are cyclic jointly because the nearest-neighbor coefficient is nonzero and the recurrence generates both adjacent basis vectors from them. The spectral theorem gives a two-component spectral transform U with U delta_0=e_0, U delta_1=e_1, and U delta_n=P_n(E), the vector polynomial generated by the actual recurrence. Its norm uses the 2 by 2 matrix spectral measure M(dE). The energies in a compact interval entirely inside the free band correspond diffeomorphically to a compact k interval inside (0,pi).

On each such compact interval the matrix measure has a locally Lipschitz positive-definite density W(E). Here is a direct justification using the original bounded operator. For upper-half-plane z construct left/right decaying Jost solutions using the same Volterra equation, choosing the exponential sign so its kernel is bounded from the upper half plane. Their uniform boundary values on the compact open-band interval follow by dominated convergence and the summable exact potential. The Green matrix is the product of the two Jost solutions divided by their constant nonzero Wronskian and hopping; this follows by matching the unit-source recurrence. The Wronskian cannot vanish at a real open-band energy: proportional purely right-outgoing and purely left-outgoing solutions would have opposite nonzero conserved flux, which is impossible for a real potential. Thus boundary values of the 2x2 resolvent matrix at sites 0,1 exist uniformly and are Lipschitz locally by the preceding Jost estimates. Stieltjes inversion gives the density W=pi^-1 Im G^+ (with the convention (C-z)^-1), with no singular measure on that interval.

To see strict positivity, take a nonzero source vector v supported on sites 0,1 and the outgoing solution u=G^+v. Discrete Green summation over a finite interval containing the source, followed by the Jost tail limits, expresses Im<v,G^+v> as a positive factor times the sum of squared left and right outgoing amplitudes. Both factors are strictly positive away from band edges. If this imaginary part were zero, both amplitudes would vanish. The homogeneous recurrence outside the source then forces u to vanish on both exterior halves. Applying the recurrence at site -1 and site 2 forces u_0=u_1=0, and the source equation forces v=0, contradiction. Thus W(E)>0; by continuity it has a uniformly positive least eigenvalue and bounded norm on each compact interior interval.

Now for n large positive the vector P_n(E) can be expressed in terms of f_n(k), its conjugate, and k-only vector coefficients. The latter are locally Lipschitz: solve the two-by-two recurrence initial-value system at fixed n with Jost Wronskian proportional to nonzero sin k. Similarly on the negative tail. Each P_n(E) is therefore the sum of plane waves exp(± i n k) with bounded Lipschitz coefficients independent of n (separately on each tail) and a remainder of size O(1/|n|) whose k weak derivative is uniformly bounded.

If psi is in Dom(|mu|), then sum_n (1+n²)|psi_n|²<infty. Its principal plane-wave Fourier series belongs to H¹ in k; multiplication by Lipschitz coefficients preserves this on compact I. Its remainder series has absolutely convergent norm and first weak derivative because sum|psi_n|<infty and the derivative bound is uniform. Hence
```
psi in Dom(|mu|) implies U psi in H¹_local(E;C²)
```
inside the open band. The same implication holds with values in an arbitrary spectator Hilbert space: the weighted l² condition implies sum_n ||psi_n||<infty, Plancherel works for Hilbert-valued Fourier series, and the identical uniform remainder estimates apply. This makes it applicable to the two-vertex state, without treating the second vertex as a fixed energy eigenvector.

## Energy-diagonal obstruction

Take the product delta_0 tensor delta_0. Its two cyclic spectral transforms give the constant vector e_0 tensor e_0 in the product matrix measure. Multiplication by the exact B gives the function
```
sqrt(|E_2-E_1|/Delta) (e_0 tensor e_0).
```
Choose the same compact interval of positive length inside the overlapping interiors of the two C bands. Both matrix densities have uniformly positive least eigenvalues there. Locally in this rectangle, partial E_1 differentiation of the scalar square root has absolute value
```
1/(2 sqrt(Delta) sqrt(|E_2-E_1|))
```
away from the diagonal. Its square is not integrable near the diagonal, as integration transverse to it gives int_0^eps dt/t=infty. Thus the transformed state is not partial H¹ in E_1, even after integrating the second spectral measure and retaining only a compact subinterval. By the just-proved Sobolev implication, B applied to the original product is not in Dom(|mu_j|). This proves the claimed domain failure on an actual finite-support Bohr state. No claim that all physical gravitational states encounter this continuum overlap, however: in the positive atomic l_x sector the gradient can have a qualitatively different local measure.

## Constructive domain away from exact zero-gradient subspaces

For a finite graph, let D_i=(C_{i+1}-C_i)/Delta, all mutually commuting bounded self-adjoint operators. Each maps finite-support vertex states to finite-support states and [|mu_i|,D_i] is bounded, because the difference of |mu| across a one-step shift is at most d. Thus D_i preserves Dom(|mu_i|).

One can regularize the cusp without changing the original operator by taking a suitable domain: define psi= (product_i D_i) phi for a finite-support phi. This is still finite support. For any particular i define phi_i=(product_{k != i} D_k) phi, also finite support. Then
```
sqrt(|D_i|) psi = h(D_i) phi_i,
h(t)=t sqrt(|t|).
```
After multiplying h by a smooth compact cutoff identically one on the (bounded) spectrum of D_i, its Fourier transform satisfies int |xi| |hhat(xi)| dxi <infty. To check the singularity, h'' has a local one-sided |t|^-1/2 singularity, with smooth remainder. Splitting at |t|=1/|xi| and integrating by parts outside that interval bounds its Fourier transform by O(|xi|^-1/2); two Fourier derivatives then give hhat=O(|xi|^-5/2). This suffices for the weighted Fourier integral.

For a self-adjoint Q=|mu_i| with bounded [Q,D_i] and D_i preserving its domain, the exponential commutator estimate on Dom Q,
||[Q,exp(i xi D_i)]||≤|xi| ||[Q,D_i]||,
follows by integrating the ordinary Duhamel identity (or first using bounded truncations and the closed graph). The Fourier integral and closedness of Q then show that h(D_i) preserves Dom Q and has bounded commutator. Consequently each of the actual anticommutator terms is defined on psi=(product D_i)phi. We have supplied a simultaneous common domain for all the finite graph terms.

This set is norm-dense in the orthogonal complement of ker(product D_i), since product D_i is a bounded self-adjoint operator and finite-support phi are dense. The omitted kernel consists of joint spectral configurations in which at least one D_i is exactly zero. We do not assume it is absent. Another direct repair is to insert smooth spectral cutoffs supported a positive distance from all D_i=0 before applying to finite-support states; both the cutoffs and their products with the original square roots admit integrable weighted Fourier transforms, giving a dense family of domain states on any strictly separated sign region by approximation. These arguments do not prove that the operator preserves that region, nor essential self-adjointness, lower semiboundedness or uniqueness of form realization.

The earlier mesoscopic negative-gradient sign construction gives normalized physical candidate states in that region, but the strong matter-coupled time evolution remains an important next mathematical step.
