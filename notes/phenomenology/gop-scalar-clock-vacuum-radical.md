[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual local radial vacuum law and controlled/uncontrolled scalar-clock radical expansion

CP13 analytic theorem. Source: Gambini, Olmedo, Pullin arXiv:2311.05766 Eq.32,39–40,45–46 and 2024 sequel arXiv:2402.02587 Eq.1,7–11. This concerns exactly the frozen asymptotic geometry and ordinary unpolymerized scalar reference vacuum used in the perturbative discussion. The original source explicitly uses the square root of an absolute value for the full theory and acknowledges that the exact gravitating vacuum need not be the ordinary Minkowski one. We are testing the local radical expansion on its own reference state, not asserting that the full joint Hamiltonian fails or that its true vacuum is unchanged.

## Actual discrete radial reference matter Hamiltonian

The positive matter Hamiltonian underlying the negative term in 2023 Eq.39–40 (and 2024 Eq.11) is, apart from a global positive coefficient and a vacuum constant,
```
H_m = (1/(2 Delta)) sum_j [P_j²/x_j² + x_j²(phi_{j+1}-phi_j)²].
```
Its canonical lattice bracket is [phi_j,P_k]=i delta_jk. Work on a finite radial interval with Dirichlet ends as in the source's standing-wave approximation; pick a bulk site whose distance in graph steps from both ends diverges and x_j/Delta→infty. Define the exact canonical rescaling
```
u_j=x_j phi_j, p_j=P_j/x_j, q_j=x_j(phi_{j+1}-phi_j)=r_j u_{j+1}-u_j,
r_j=x_j/x_{j+1}.
```
Then H_m=(1/(2 Delta))(||p||²+||T u||²), with T the real nearest-neighbor operator whose edge row is r_j u_{j+1}-u_j. Dirichlet endpoint rows make T injective, so K=T*T is positive definite at every finite graph. The local pair (Q_j,P_j^loc)=(-q_j,p_j) is exactly canonical, [Q_j,P_j^loc]=i, regardless of r_j. In particular it is important not to treat q_j² and p_j² as commuting classical Gaussian squares.

The actual Gaussian ground state of this positive quadratic Hamiltonian has covariances
```
< p p^T > = (1/2) K^(1/2),
< u u^T > = (1/2) K^(-1/2),
<(u p^T+p u^T)/2>=0
```
(with the obvious transpose convention for mixed entries). The overall positive coefficient 1/Delta does not affect its ground state. From the singular value decomposition of rectangular T,
```
< q q^T > = (1/2) T (T*T)^(-1/2) T*
          = (1/2) (T T*)^(1/2).
```
This identity is useful because it avoids any spurious infrared inverse square-root singularity in the local gradient energy. We do not use the printed mode dispersion in Eq.43 (which appears dimensionally to be a squared frequency) in establishing the vacuum.

For bulk x_j/Delta→infty, the coefficients r_k→1 in every fixed graph neighborhood of j, while K and TT* are uniformly bounded finite-range matrices (T norm≤2). Therefore the diagonal matrix elements of any fixed polynomial in K and in TT* at the selected site converge to those of the bilateral free Laplacian 2-S-S*. Approximate sqrt(t) uniformly by polynomials on [0,4], including t=0; the diagonal norm bound controls the error. It follows that both variances converge:
```
< (P_j^loc)² > -> (1/2) (1/(2pi)) int_{-pi}^pi 2 |sin(k/2)| dk = 2/pi,
< Q_j² > -> 2/pi,
< (Q_j P_j^loc+P_j^loc Q_j)/2 >=0 exactly.
```
Thus the exact finite radial chain, not a falsely uniform model at every site, has the standard bulk local limit. The argument is independent of the Dirichlet endpoint details at diverging graph distance and remains true when Delta/ell_Pl grows while Delta/l_0→0.

## True one-mode probability law

The pair (-q_j,p_j) can be completed to a real linear symplectic basis of the finite oscillator system. Its restricted state is therefore a genuine one-mode centered Gaussian density matrix. Its covariance diagonal tends to (nu,nu) with nu=2/pi>1/2. By one-mode symplectic diagonalization, a diagonal positive covariance (v_Q,v_P) gives a squeezed thermal state with symplectic eigenvalue sqrt(v_Q v_P) and squeezing parameter r=(1/4) log(v_Q/v_P). Here r→0 and the symplectic eigenvalue tends to nu. The state converges in trace norm to the isotropic thermal oscillator density: the thermal geometric probabilities are continuous in the parameter and dominated by a summable geometric bound in this compact parameter neighborhood, while squeezing unitaries are strongly continuous, hence conjugation of a trace-class state is trace-norm continuous. No classical replacement of the noncommuting local observables is involved.

For the actual local positive operator L_j=p_j²+q_j²=2 N_j+1, N_j=(Q_j²+(P_j^loc)²-1)/2, the spectral distribution converges in total variation to
```
Pr(N=n)=(1-rho_0) rho_0^n, n=0,1,...,
nbar=2/pi-1/2,  rho_0=nbar/(1+nbar)=(4-pi)/(4+pi)
       =0.120198... .
< L > -> 4/pi,  Var(L) -> 16/pi²-1.
```
The variance conclusion follows directly from Gaussian Wick moments as well as the limiting geometric law; all fixed moments are uniformly bounded by the converging covariance and CCR. This is not the distribution of a squared two-dimensional commuting Gaussian: the discrete oscillator energies are essential.

## Test of the original unexpanded local radical

The exact displayed asymptotic Hamiltonian before expansion (2023 Eq.32) has radicand, at the frozen source leading branch K_phi=0, E^phi=x/sqrt(c), c=1-2Lambda>0,
```
R_j=-2C'_j+4pi G rho_vac - (8pi G c/Delta²)(p_j²+q_j²).
```
Here we used precisely the radial finite differences and density P=P_j/Delta in Eq.32. Define A_j=-2C'_j>0 on the negative clock-gradient branch, M=8pi G c/Delta². Give the perturbative construction its most favorable possible local vacuum subtraction: choose the constant counterterm to cancel the actual local mean in this radicand, 4pi G rho_vac=M <L_j>. (At leading bulk order the mean is independent of j, so an integrated constant subtraction can achieve it there.) Then
```
R_j = A_j - M (L_j-<L_j>),    lambda_j=A_j/M.
```
This choice tests the exact radical, not the accidentally different vacuum prefactor that may be read from subsequent printed first-order formulas; the conclusion under best centering is stronger than failure caused only by an incorrectly subtracted mean.

In the source's a=1 clock scaling implied by its Eq.39 gravitational term, C'_j≈-x_j²/(pi² l_0²), so, in G=ell_Pl² units,
```
lambda_j≈ (x_j/l_0)² (Delta/ell_Pl)²/(4 pi³ c).
```
For fixed small n=Delta/ell_Pl, x_j/l_0→u>0 and c bounded away from zero, lambda has a finite positive limit. In the actual local reference vacuum,
```
Pr(R_j<0) = Pr(L_j-<L_j> > lambda_j).
```
If lambda is not an oscillator threshold 2m+1-4/pi, the probability thus tends to rho_0^m, where m is the least nonnegative integer with 2m+1>lambda+4/pi. In particular m=1 for 0≤lambda<3-4/pi≈1.727, and the limit is rho_0≈0.1202. At an exact threshold choose the first strictly larger level; the resulting geometric tail is still a positive lower bound on the limiting infimum. Thus for every finite lambda the negative-radical probability fails to vanish in this reference state. A bare expectation subtraction does not produce a uniformly small matter perturbation at fixed Planck mesh.

If one additionally imposes the source parameter definition Lambda=2pi G rho_vac with the favorable unexpanded-radical centering, then at leading bulk
```
rho_vac=(2c/Delta²)(4/pi)=8c/(pi Delta²),
Lambda=16 c/n², c=n²/(n²+32).
```
This is a conditional algebraic consequence of Eq.32 centering, not an assertion that the source's later Eq.39 and its printed mode estimate use exactly the same factor. It gives lambda=(x_j/l_0)²(n²+32)/(4 pi³). For illustration n≤12 and x_j/l_0≤1 guarantee lambda<3-4/pi (using just 3<pi<22/7), so the limiting negative probability is still rho_0>3/25. For n=1 this favorable centering gives c=1/33; one should not silently assume an independently small Lambda under these particular normalizations. No physical conclusion is needed from this extra conditional consistency check; the radicand law holds at any fixed allowed c and finite lambda.

## Exact leading absolute-root expectation; first-order expectation cannot generally substitute

The actual reference expectation of the extended absolute square root, after dividing by sqrt(M), converges to
```
F(lambda)=sum_{n>=0} (1-rho_0)rho_0^n 
             sqrt(|lambda-(2n+1-4/pi)|).
```
For finite lambda, trace norm convergence gives convergence for each bounded truncation; the tail is uniformly integrable since sqrt(L) 1_{L>K}≤L/sqrt(K) and the first moments are bounded. The first-order Taylor expansion around A predicts sqrt(lambda) in expectation after exact centering. These are different functions, with a particularly direct proof at small lambda: F(0)>0 while sqrt(lambda)→0. More quantitatively for every lambda≥0 the n=0 component gives
```
F(lambda) >= (1-rho_0) sqrt(lambda+4/pi-1)
          >= (6/7) sqrt(3/11).
```
Thus in the small-ratio regime (e.g. x_j/l_0 made small while x_j/Delta remains macroscopic), the unexpanded root has a finite reference mean in matter units, while the one-term centered prediction tends to zero. This is a failure of uniform perturbative control on the given frozen reference vacuum, not a declaration about the exact interacting ground state prescribed by the full absolute-root Hamiltonian.

The source explicitly remarks that the gravitating scalar vacuum can have additional matter and gravitational excitations. The present result demonstrates why subtraction of the **mean** alone is insufficient to justify the local radical Taylor series in that state, even before the more difficult gravity-matter correlations are handled. It does not require a statement about the total Hamiltonian's minimum.

## Positive repair at mesoscopic mesh

There is a controlled alternative within the original observables: if n=Delta/ell_Pl→infty, Delta/l_0→0 and x_j/l_0 is bounded away from zero, lambda~const*n²→infty (with c bounded away from zero, including the above conditional centering c→1). Let Y=L_j-<L_j>. The centered vacuum has uniform fixed moments. Then Pr(R_j<0)≤<Y²>/lambda²→0. Furthermore the elementary bound valid for all real y and lambda>0 is
```
|sqrt(|lambda-y|)-sqrt(lambda)+ y/(2 sqrt(lambda))|
 <= C y²/lambda^(3/2).
```
For |y|≤lambda/2 this follows from the second derivative Taylor bound of sqrt; for |y|>lambda/2 use the triangle inequality and sqrt(lambda+|y|), each controlled by the right-hand side times a fixed constant. Taking the expectation and <Y>=0 gives relative error
```
| <sqrt(|R_j|)>/sqrt(A_j)-1 | <= C <Y²>/lambda² = O(n^-4).
```
The analogous norm Taylor remainder is bounded by C sqrt(<Y^4>)/lambda^(3/2) in units sqrt(M), by the same pointwise inequality and spectral calculus. Thus the original reference matter radical has a controlled mesoscopic expansion, complementary to the previous genuine gravitational mesoscopic gradient repair. This still freezes the geometry and does not construct a self-adjoint full matter-gravity Hamiltonian or control its dynamically correlated vacuum.
