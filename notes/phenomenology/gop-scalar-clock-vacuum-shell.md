[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Macroscopic shell law of actual local vacuum radicals: extensive negative branch and nonlinear integrated energy

CP13 analytic theorem following gop-scalar-clock-vacuum-radical.md. Original source 2023 arXiv:2311.05766 Eq.32,39–40,45–46: radial frozen scalar reference vacuum and local absolute square root. This establishes a law at many sites simultaneously, rather than relying on a possibly rare single local fluctuation. It remains a theorem within that frozen reference geometry and vacuum, not a claim about the correlated true matter-gravity ground state.

## Uniform bulk covariance convergence and clustering from the actual radial lattice

Use the exact reference matter Hamiltonian
```
H_m=(1/(2Delta))(||p||²+||T u||²),
u_j=x_j phi_j, p_j=P_j/x_j,
q_j=x_j(phi_{j+1}-phi_j)=r_j u_{j+1}-u_j,
r_j=x_j/x_{j+1}.
```
Denote K=T*T. In its true finite-chain Gaussian ground state Omega,
```
<p_i p_j> = K^(1/2)_{ij}/2,
<q_i q_j> = (T T*)^(1/2)_{ij}/2,
symmetrized mixed p,q covariances = 0.
```
These are exact finite chain identities including the varying radial coefficients. Restrict to sites in a macroscopic interior radial shell x_j/l_0 in [u_-,u_+] contained strictly within the asymptotic reference interval, with u_->0 and Delta/l_0→0. Then all local r_j and any fixed neighboring coefficients tend uniformly to one; both endpoints recede in graph distance. Fixed polynomials of K and TT* have uniformly convergent local diagonal entries there, hence by uniform polynomial approximation of sqrt on [0,4] the earlier one-mode variance limits 2/pi are uniform over this shell.

We also need clustering at widely separated sites, without assuming a false uniform gap for the massless scalar. For every epsilon>0 choose a finite polynomial p_eps approximating sqrt uniformly on [0,4] with error <epsilon. Both K and TT* are uniformly norm-bounded nearest-neighbor matrices. Polynomial p_eps(K) or p_eps(TT*) therefore has finite bandwidth equal to at most its degree; every off-diagonal element at a graph separation beyond this bandwidth vanishes. Consequently
```
|<p_i p_j>|, |<q_i q_j>| <= epsilon/2
```
for all such separations uniformly in N. This proves sufficient uniform clustering of the exact vacuum covariances, without requiring an inverse K^-1/2 clustering property.

For two local canonical pairs (Q_i,P_i)=(-q_i,p_i) and (Q_j,P_j)=(-q_j,p_j) separated by at least two sites, their supports are disjoint and they commute strongly. In particular the two-mode reduced state is a standard Gaussian density matrix on a tensor product of two oscillator spaces. Its cross covariance blocks become uniformly small at graph distances tending to infinity. Its diagonal blocks lie in a compact neighborhood of (2/pi) I, and in this shell the mean local oscillator number is uniformly bounded.

We specify the implied trace-norm clustering, needed for energy-sign projectors rather than just polynomial observables. For covariance matrices V_i,V_j and joint V_ij, the centered Gaussian characteristic functions are exp(-z^T V z/2) in canonical phase coordinates, with the conventional symplectic coordinate exchange if used for Weyl operators. At sufficiently large separation the least covariance eigenvalues are uniformly positive and the cross block is uniformly small; hence these characteristic functions converge uniformly on compact sets to the product's characteristic function, with common Gaussian integrable bound. The Weyl Fourier-Plancherel identity gives Hilbert-Schmidt convergence of the joint two-mode density to the product marginal. To upgrade to trace norm, truncate the two-mode physical number at a fixed finite K with projection P_K. Uniform energy bound gives tail probability O(1/K) for both states. For a density rho,
```
||rho-P_K rho P_K||_1 <= 2 sqrt(Tr rho(1-P_K))
```
by applying the Hilbert-Schmidt Cauchy bound to (1-P)rho and P rho(1-P). On the finite rank subspace trace norm is at most sqrt(rank P_K) times Hilbert-Schmidt norm. First choose K large, then use sufficiently small off-diagonal covariances. It follows that the trace-norm distance of the two-mode state from the product marginals tends to zero uniformly at large graph separations in the shell. In particular any two bounded local projections have covariance tending uniformly to zero, irrespective of their spectral cutoffs.

## Simultaneous negative radical frequency on disjoint measured sites

Use the actual frozen leading geometry of the original Eq.32, with K_phi=0, E=x/sqrt(c), negative C'. Give the local square root its exact vacuum centering as in the preceding packet:
```
R_j=A_j-M (L_j-<L_j>), L_j=p_j²+q_j²=2N_j+1,
M=8pi G c/Delta², lambda_j=A_j/M.
```
At fixed n=Delta/ell_Pl, on the chosen macroscopic shell assume lambda_j→lambda(u_j) uniformly with a finite nonnegative continuous lambda. If e.g. lambda_max<3-4/pi with strict gap (as holds in the explicit source a=1 favorable-centering n≤12 example), then for all large graphs the local negative-radical projection is exactly
```
E_j=1_{R_j<0}=1_{N_j>=1}
```
throughout the shell, by the uniform convergence of <L_j> to 4/pi and the positive gap to the first excited oscillator level. The uniform one-mode reduced state convergence gives <E_j>→rho_0=(4-pi)/(4+pi)>0, the same value at all sites.

Take the disjoint sublattice of every other interior site j (more separated sites work too), so each local pair (-q_j,p_j) is supported on its own disjoint two-site tensor factors. All the chosen E_j commute strongly and therefore admit an ordinary simultaneous measurement with joint state law. If M_s is their number, M_s→infty, define F_s=M_s^-1 sum E_j. Its mean tends to rho_0 uniformly. In its variance, pairs at separation below a fixed distance D are at most (2D+1) M_s and each bounded covariance contributes at most one; after dividing by M_s² these vanish as M_s→infty for fixed D. The far-pair covariance is uniformly arbitrarily small by the Gaussian clustering lemma. Hence Var(F_s)→0, and Chebyshev proves
```
F_s -> rho_0 in probability.
```
In particular a strictly positive fraction (approximately twelve percent) of simultaneously measurable interior negative radical tests occur with probability tending one. The probability that none of the chosen sites has a negative radical tends zero. This is a genuine extensive statement, not merely that an extremely rare high-energy local outcome is mathematically possible.

For a general finite upper bound lambda_max, take an integer m such that 2m+1>lambda_max+4/pi with strict gap. Then projection 1_{N_j>=m} is contained in the negative-radical projection for every shell site for large graphs, and by the same argument its measured density converges to rho_0^m>0. Thus this gives a quantitative positive-density lower bound even if lambda(u) is not confined to one threshold interval. The bound may be very small for large fixed n, but it does not vanish in the macroscopic fixed-n limit.

Only disjoint sites are used for the simultaneous probability statement; we do not silently treat neighboring local energy operators as commuting.

## Integrated exact absolute-root value and concentration

Let
```
G_j=sqrt(|lambda_j-(L_j-<L_j>)|).
```
The local vacuum moment and trace-norm analysis of the preceding note gives uniform convergence of its expectation to F(lambda_j), where
```
F(lambda)=sum_{k>=0}(1-rho_0)rho_0^k sqrt(|lambda-(2k+1-4/pi)|).
```
Uniformity over bounded lambda follows from the scalar root's 1/2 Hölder continuity in lambda and the uniform local Gaussian marginal convergence; its tails are controlled by the bounded moments. The function F is continuous there.

We can also control the summed nonlinear local root in the vacuum as a vector, even though adjacent local roots need not commute. Since G_j grows no faster than a constant times sqrt(1+L_j), and all fixed one-mode Gaussian moments are uniformly bounded, the spectral truncation G_{j,K}=G_j 1_{L_j<=K} satisfies
```
||(G_j-G_{j,K}) Omega||² <= C/K
```
uniformly in the shell (use the second moment of L_j). The same applies to the centered operator vectors. For disjoint far pairs the bounded truncations' covariance is uniformly small by the two-mode trace-norm clustering, with K fixed. The errors from removing truncation are bounded by C K^-1/2 using Cauchy-Schwarz on the original operator vectors; for any neighboring pair Cauchy-Schwarz gives a uniform bound independent of graph size. Therefore for any bounded real site weights w_j,
```
||(1/M_s) sum_j w_j (G_j-<G_j>) Omega|| -> 0
```
when the number of shell sites tends to infinity. Here the sum may include *all* interior sites, not only disjoint ones: it is a finite sum of vector actions on the vacuum, and only the far-pair covariance estimate invokes commuting supports. This establishes genuine concentration of the sum on the reference vacuum in vector residual, without requiring essential self-adjointness of the full nonlinear root sum. If a self-adjoint realization of that sum contains Omega, the same residual controls its spectral probability distribution.

The source's unexpanded local root Hamiltonian at frozen geometry includes the prefactor E^phi/(4 sqrt(pi G) l_0²). Its shell expectation is
```
< H_shell > = sum_j Delta x_j/(4 sqrt(pi G) l_0² sqrt(c)) * sqrt(M) <G_j>.
```
Normalize by 4 sqrt(pi G) sqrt(c)/sqrt(M); then the Riemann weights become (Delta/l_0)(x_j/l_0). Therefore the true reference value and its vector residual converge to
```
int_{u_-}^{u_+} u F(lambda(u)) du
```
with the sum convention above, while the centered first-order expansion's reference value is
```
int_{u_-}^{u_+} u sqrt(lambda(u)) du.
```
There is an explicit strictly positive difference on any compact shell where lambda_max≤1/16: the oscillator ground component gives F(lambda)≥(6/7)sqrt(3/11)>1/4≥sqrt(lambda), as shown previously. A sufficiently inner macroscopic shell with x/l_0 small but x/Delta→infty realizes this for finite n,c. More generally the two integrals need not agree, and the error is not necessarily removed by increasing the macroscopic number of cells.

This is noteworthy because the complete positive reference quadratic matter Hamiltonian H_m has the exact Gaussian vacuum as an eigenstate. Hence its integrated centered energy sum (including the appropriate endpoint rows) has exactly zero variance on Omega. A global vacuum subtraction can indeed cancel the integrated quadratic mean, and the globally centered linear energy annihilates the vacuum. It does not cancel the local centered fluctuations before the original nonlinear, pointwise absolute roots are taken. The previous local negative signs and the present extensive law explicitly distinguish these two operations.

## Scope

The results are within the source's ordinary scalar reference vacuum on frozen leading geometry. They do not imply any negative spectrum of the exact full extended absolute-root Hamiltonian (the extension makes its radical nonnegative after absolute value), do not establish its correlated true vacuum, and do not require that any physical coupled state display these independent reference fluctuations. They identify a concrete limitation of the local perturbative Taylor substitution on that ordinary vacuum, and the integrated nonlinear value it should be compared with.

The mesoscopic spacing n→infty from the previous packet suppresses the local relative radical error at fixed u>0; the present fixed-n extensive statement is not applied in that different scaling. The true coupled matter-gravity operator remains a separate mathematical issue.
