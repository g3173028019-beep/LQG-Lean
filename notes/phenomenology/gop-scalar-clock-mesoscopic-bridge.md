[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Mesoscopic quantum scalar-clock bridge: simultaneous negative-gradient branch and gravitational form limit

CP13 original analytic result with companion finite algebra. Sources arXiv:2311.05766 Eq.10,12,23 and arXiv:2402.02587 Eq.4,13–19. This is a repair of the preceding fixed-Planck-mesh sharp-resolution obstruction, not a claim that the original finite-mesh calculation was already exact. It uses the actual polymer C_j including the sine term and regularized inverse triad.

## Scaling and desired clock profile

Let ell=ell_Pl, L=ell R with R→∞. Take a compact dimensionless radial shell u=x/L in [u_-,u_+] with 0<u_-<u_+, x_0/L=a_0<u_- and r_S/L=m_0 (fixed or convergent with a uniform positive gap). The radial graph has Delta=n_R ell, n_R an integer of order R^alpha, 5/9<alpha<1. Thus Delta/L→0 yet Delta/ell→∞. The original integer radial area labels are available along sequences where x_0/ell and Delta/ell are integers; if the shell endpoints are not grid points, use the first and last interior lattice sites. No continuum replacement of the transverse Bohr sector is made.

Fix a smooth profile g(u), with
```
l_j=L g(u_j), D_j^0=(l_{j+1}-l_j)/Delta, 
lambda_j=c+(l_j-r_S)/b_j in [lambda_min,lambda_max] subset (0,infty), 
g'(u)<=-kappa<0.
```
Here b_j=j Delta as literally displayed in C_j, and b_j/L=u_j-a_0; if the intended factor is x_j use b_j/L=u_j. In either interpretation this is a nonempty regime; e.g. a sufficiently small negative constant-slope g and asymptotic r_S/L small fit the conditions. One can also select a shell of the source's cubic profile g(u)=-u³/(3 pi² (l_0/L)²)+constant where these strict inequalities hold. All labels include the exact midpoint coefficient
R_j=(x_j+Delta/2)/ell, uniformly comparable to R.

For each vertex j use the exact finite-support normalized turning packet of width floor(R_j^(1/3)) from gop-scalar-clock-exact-vertex-band.md, at s_j=lambda_j^-1/2, with a single fixed smooth real envelope and arbitrary fixed transverse offset. Its constants are uniform on the chosen compact lambda range and shell:
```
||(C_j-l_j)psi_j|| <= C ell R^(1/3),
||(E_j^phi/(ell R_j)-s_j)psi_j|| <= C R^-2/3,
||(S_j-1)psi_j||² <= C R^-2/3.
```
The second also holds pointwise on its finite support. Form the normalized product Psi_R over all vertices in the shell. This vector belongs to the actual frozen radial-label reduced quantum graph Hilbert space and has finite support for every R. It is not an improper eigenstate and does not invoke a fictitious Bohr continuous basis.

## Simultaneous exact derivative spectrum and sign

Let D_j=(C_{j+1}-C_j)/Delta. The number M_R of internal bonds in the shell is O(R^(1-alpha)). All the C_j operators commute strongly because they act on distinct vertex factors, hence all D_j do too. The actual product-state joint spectral law is well defined.

By the exact endpoint error identity and triangle inequality,
```
||(D_j-D_j^0)Psi_R|| <= 2C R^(1/3-alpha) =: eta_R.
```
This is a uniform operator residual and does not rely on cancellation of means. Since g'≤-kappa, D_j^0≤-kappa; it uniformly approximates g'(u_j). For every t>0 the spectral Chebyshev and union bound give
```
Prob(max_j |D_j-D_j^0|>t)
 <= M_R eta_R²/t²
 = O(R^(5/3-3alpha)/t²).
```
When alpha>5/9 this tends to zero for every fixed t; choosing a slowly shrinking t_R gives joint uniform sharpness. Explicitly alpha=2/3 and t_R=R^-1/12 gives total error O(R^-1/6), while each site remains a genuine Bohr packet and the relative shell mesh tends to zero.

In particular the exact spectral projection
P_R = product_j 1_{(-infty,-kappa/2]}(D_j)
preserves norm: ||P_R Psi_R||²=1-O(R^(5/3-3alpha)). Thus Phi_R=P_R Psi_R/||P_R Psi_R|| is a true normalized state in the simultaneous negative clock-gradient spectral sector and ||Phi_R-Psi_R||→0. At each R the projection is defined from the exact commuting C_j, not the continuum approximate differential operator. It supplies nonemptiness and semiclassical concentration of a physically relevant sign sector.

The triad multiplication projections commute with each other. Before P_R the product support lies entirely in the shrinking neighborhood of all target s_j, hence this joint event remains probability 1-o(1) after P_R (bounded projection expectation changes by at most twice the state norm difference). The polymer curvature observables T_j=2-S_j-S_j* likewise commute across vertices and are bounded nonnegative. On Psi_R the union probability of any T_j exceeding a fixed t is at most M_R C R^-2/3/t=O(R^(1/3-alpha)/t)→0. This remains true on Phi_R by norm closeness. We are not claiming a joint projection for noncommuting observables of triad, curvature, and gradient together; these are their actual respective probability distributions in the same sequence of states.

Therefore the previous fixed-n uncertainty obstruction has a concrete controlled replacement at the mesoscopic mesh: all actual local clock gradients simultaneously concentrate, radial triads concentrate and polymer curvature vanishes, including in an actual negative-gradient spectral state. The radial graph still refines relative to the macroscopic shell. This is not a proof of fixed-n convergence, nor independent of the described double scaling.

## Gravitational square root and original symmetric form

Return to the finite-support Psi_R. Define B_j=sqrt(|D_j|) by its true bounded spectral calculus on the frozen finite graph. The elementary scalar bound, for D_j^0≤-kappa,
```
|sqrt(|t|)-sqrt(-D_j^0)| <= |t-D_j^0|/sqrt(kappa)
```
follows by dividing the difference of absolute radicands by the sum of their roots. Hence
```
||(B_j-sqrt(-D_j^0))Psi_R|| <= eta_R/sqrt(kappa).
```
There is actual norm convergence of these local clock-energy factors, without making a Taylor expansion of the square root around an improper state. On Phi_R it still holds with an extra factor 1/||P_R Psi_R||, because P_R commutes with B_j. The original negative-branch inverse factor sqrt(-D_j)^-1 is bounded on Phi_R and its difference from (-D_j^0)^-1/2 is bounded there by a constant depending on kappa times the same gradient error: use the identity for inverse roots and the lower bounds on both roots. This gives genuine control of the two scalar spectral factors appearing in the original perturbative gravitational and matter Hamiltonians. It does not control their product with unbounded postprojection triads or matter fields without additional domain estimates.

The 2023 original symmetric gravitational expression (Eq.23) defines on the finite-support states the following quadratic form value:
```
Q_R(Psi_R) = (F Delta/sqrt(2)) sum_j Re < |E_j^phi| Psi_R, B_j Psi_R >,
F=(sqrt(2pi) ell l_0²)^-1.
```
This value is well defined: E_j acts on a finite-support vector, and B_j is bounded for each fixed R. It is the two ordered terms' form pairing; we do not assert that B_j Psi_R itself lies in Dom(E_j), or that the formal symmetric operator is essentially self-adjoint. On the positive supports E_j/ell R_j=mu_j/R_j. With E_j^0=ell R_j s_j and e_j=E_j^0/L, the actual form error satisfies
```
|Re < |E_j^phi|/L Psi_R,B_j Psi_R > - e_j sqrt(-D_j^0)|
 <= C R^-2/3 ||B_j Psi_R|| + |e_j| eta_R/sqrt(kappa)
 = O(R^-2/3 + eta_R)
```
uniformly. The bound uses the actual norm of both vectors, not commutativity of E_j and C_j or diagonalization in l. Since ||B_j Psi_R|| stays bounded uniformly, and sum Delta/L remains bounded over the shell,
```
sqrt(2) Q_R(Psi_R)/(F L²)
 -> int_{u_-}^{u_+} u s(u) sqrt(-g'(u)) du,
s(u)=[c+(g(u)-m_0)/(u-a_0)]^-1/2 .
```
With b=x use u in the denominator of s(u). The expression is precisely the source's local clock gravitational form with the actual quantum operators now evaluated on normalizable states and controlled through a macroscopic limit. This is a form-energy theorem, not an operator-domain or dynamical unitary-propagation theorem. P_R Psi_R need not belong to Dom(E_j); therefore we have deliberately not identified its unbounded form-energy by mere norm closeness.

## Remaining primary issues

* The source chooses Delta=n ell with n small. The present positive bridge requires a different mesoscopic refinement scaling and is complementary to the proven fixed-n obstruction. It does not silently modify that assumption.
* For exact low-energy evolution of the scalar-clock true Hamiltonian, a closed self-adjoint realization of the noncommuting gravity anticommutator and the full matter terms is still necessary, as is a joint time-dependent estimate. The sign-projected negative branch and finite form limit do not establish such evolution.
* At fixed total graph spacing (Planck mesh), derivative coarse observations over increasingly many neighboring sites may get similar bounds; however, obtaining the original local dynamics from such observables would require separate reasoning.
