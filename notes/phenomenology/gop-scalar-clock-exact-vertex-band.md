[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Scalar-clock quantum black-hole asymptotics: actual vertex spectral measure and normalizable turning packets

CP13 original analysis. Infinite-dimensional proofs below are analytic, not Lean-kernel claims. The companion finite leaf proves coefficient/normalization identities.

## Original model and conventions

Gambini, Olmedo, Pullin, arXiv:2311.05766 (HTML text, Eq. 8–13, 19–23), introduces the Bohr vertex basis and regularized inverse radial triad. Its sequel arXiv:2402.02587, Eq. 2–5, 13–27, uses the same displayed C_j and improper simultaneous C-label states for the scalar-clock correction. The original source calls its differential equation an asymptotic approximation, and its delta functions an additional large radius approximation. We do not treat those equations as exact quantum identities.

Freeze the radial labels k_j, mass r_S=2GM, deficit c=1-2Lambda and fixed polymer parameter rho>0. Write b=j Delta as the literal prefactor of the displayed quantum C_j (2023 Eq.10, 2024 Eq.4). The radius is x_j=b+x_0, and later formulas use x_j instead of b. We retain b exactly; if x_j was intended in the prefactor instead, all the normalized spectral assertions below are identical after b→x_j. The inverse coefficient uses
A=((x_{j+1}²-x_j²)/(2 Delta ell_Pl))²=(x_j+Delta/2)²/ell_Pl²;
R=sqrt(A). Source Eq.12 instead uses the leading midpoint approximation x_j²/ell_Pl², with the same limit R→∞.

On one countable Bohr shift sector mu_n=epsilon+d n (n in Z; d is the actual positive step of exp(2 i rho K_phi)), C_j can be written exactly on that sector as
```
a=1/(4 rho²),  J_R=(C_j-r_S)/b+c
J_R = -a(2-S-S*) + R² v_rho(mu_n)
v_rho(mu)=729/(4096 rho^6) (|mu+rho|^(2/3)-|mu-rho|^(2/3))^6 .
```
Here S is the unit shift. If the convention is [K_phi,mu]=i, d=2rho, and the small-step derivative coefficient a d² equals one as in source Eq.13. Keeping d explicit also covers label conventions related by rescaling. The absolute values are the real-power extension in the source; the conclusions hold for either sign of mu, and the large-|mu| formula alone suffices except for harmless finite-rank differences. This operator includes the original sine term: it is not the operator obtained by setting curvature to zero. The inverse term has fixed finite supremum for each rho and
```
v_rho(mu)=mu^-2[1+O(rho²/mu²)].
```
The coefficient follows by expanding the difference of the two fractional powers: leading 4rho/3 * |mu|^-1/3 (up to odd sign). It is smooth on either far tail, with v'_rho(mu)=-2mu^-3+O(mu^-5), v''=6mu^-4+O(mu^-6).

## Exact band and atomic sector

J_R is bounded self-adjoint on the entire l²(Z) sector. The bounded diagonal V_R=R²v_rho(mu_n) tends to zero at both ends and is compact (finite diagonal truncations converge in norm). The Fourier representation of the free part -a(2-S-S*) has simple symbol -4a sin²(theta/2), so Weyl's theorem gives
```
sigma_ess(J_R)=[-1/rho²,0].
sigma_ess(C_j)=[r_S-b(c+1/rho²),r_S-b*c].
```
Since V_R≥0, J_R≥-1/rho². Above 0 the spectrum therefore consists only of isolated finite-multiplicity eigenvalues accumulating, if infinitely many, at zero. Each positive eigenvalue is simple on the full chain: the two l² solutions proportional on one tail have vanishing discrete Wronskian (both sequences tend to zero), and invertible nearest-neighbor recurrence propagates the relation. No eigenvalue continuum exists there in a fixed countable shift sector at any finite R. A direct sum over uncountably many offsets is not a Lebesgue direct integral; a normalizable vector has countably many nonzero components and still has purely atomic spectral measure in this open interval. A distinct representation would need to be declared.

This bears directly on the source's normalizable branch: its l_x>0 in Eq.14, after using the same prefactor for C and label, is precisely J_R>0. Even with the displayed b rather than x, the negative f^(0) recursion of 2024 Eq.14 does produce a nonempty open family of this kind. For instance, if x_j≤l_0, f_1^(0)=0, r_S/b<1/4 and c≥1/2, then
-f_j^(0)/b ≤ max_{i<j} x_i²/(pi² l_0²) ≤ 1/pi².
Hence (f_j^(0)-r_S)/b+c≥1/2-1/4-1/pi²>0. A sufficiently small constant f^(1) preserves this. This shows why the positive sector matters to the actual intended gravitational profiles; it does not require replacing b by x.

No statement about absolute continuity inside the band, its thresholds, or the full deparametrized interacting Hamiltonian follows solely from the compact-perturbation argument.

## True semiclassical local level density

Here is a positive replacement for continuous improper states as an exact finite-radius claim. At fixed rho,d,epsilon and fixed lambda>0 let N_R(lambda) count exact eigenvalues of J_R strictly above lambda, with multiplicities. They are finite in number for every R. Then
```
lim_{R→∞} N_R(lambda)/R
 = (2/(d pi)) int_0^pi [lambda+rho^-2 sin²(theta/2)]^-1/2 dtheta
 = (2/(d pi)) int_0^{1/sqrt(lambda)}
       2 arcsin(min(1,rho sqrt(s^-2-lambda))) ds .
```
The second equality is the layer-cake identity on (s,theta) in the positive s half-plane. This is an actual quantitative spectral-counting limit of the original bounded polymer operator; no differential approximation or inverse-square replacement at the core is required.

Proof:
1. Cut at |mu|/R=delta, and at |mu|/R=M>lambda^-1/2 with fixed delta>0 and M chosen strictly larger. Each cut deletes a bond, a rank-two self-adjoint perturbation. By finite-rank interlacing, the difference in eigenvalue counts is bounded by the sum of ranks. On each far tail |mu|/R≥M the original potential is uniformly <lambda for all sufficiently large R. Because the kinetic operator is nonpositive, those tails contribute zero to N_R. The central block |mu|/R<delta contributes at most 2delta R/d+O(1).
2. Partition the remaining two compact s intervals delta≤|s|≤M into finitely many boxes I of length at most eta, independent of R. Cut their boundary bonds and keep the original diagonal -2a. Joining/deleting contributes O(number of boxes) count, negligible after dividing by R. The original potential converges uniformly there to s^-2; by the min-max principle replace it above/below by the supremum/infimum W_I of s^-2 on that interval with an arbitrarily small error.
3. A block with B contiguous sites and constant diagonal potential W has exact eigenvalues W-4a sin²(pi k/(2(B+1))), 1≤k≤B. By diagonalizing the finite path with Dirichlet endpoints, the fraction above lambda tends to
f_lambda(W) = (2/pi) asin(min(1,rho sqrt(max(0,W-lambda)))).
The number of sites divided by R tends to |I|/d. This function is continuous in W, including saturation and zero thresholds; exact equality at isolated finite grid points does not affect the limit.
4. For each fixed delta,M, upper/lower Riemann sums converge to the integral as eta↓0. Central contribution vanishes as delta↓0. Both orientations contribute the same limit (offsets change counts only by O(1) per box). The integrand vanishes beyond s=lambda^-1/2. This proves the limit.

Consequences:
* On any compact interval 0<lambda_1<lambda_2, the count of actual eigenvalues in (lambda_1,lambda_2] grows asymptotically as R times a strictly positive density integral. The limiting tail is strictly decreasing, differentiable at all lambda>0, with derivative -1/(d pi) int_0^pi (lambda+rho^-2 sin²(theta/2))^-3/2 dtheta. This is genuine condensation of discrete levels, not a continuous spectrum at finite radius.
* All positive lambda can be approximated by a sequence of exact eigenvalues along R→∞. This statement by itself gives neither precise adjacent-level spacings nor convergence of individual spectral eigenfunctions.

## True normalizable turning-point states

Fix a positive energy lambda in a compact interval away from zero; choose target s_*=lambda^-1/2, mu_*=R s_*; choose n_* with |epsilon+d n_*-mu_*|≤d/2. Let w=floor(R^(1/3)) and g a smooth, nonzero, compactly supported real envelope on (-1,1). Define the normalized vector
```
psi_R(n)=Z_R^-1/2 g((n-n_*)/w),
Z_R=sum_n |g((n-n_*)/w)|² ~ w int g².
```
The vector is finite-support on the actual lattice with the original polymer shifts. Uniformly on this support V_R=R²v_rho(mu_n)=lambda+O(w/R+R^-2) by the inverse asymptotics and the derivative of s^-2. The discrete centered second difference of g is O(w^-2) per envelope value and its normalized l² bound is O(w^-2) (Taylor's integral remainder and finite width). Therefore
```
||(J_R-lambda)psi_R|| = O(R^-2/3).
||(mu/R-s_*)psi_R|| = O(R^-2/3).
<(2-S-S*)>_psi = ||(S-1)psi_R||² = O(R^-2/3).
```
The first estimate is an actual spectral residual, the second the relative radial-triad error, the third small polymerized curvature. Probability in a fixed energy window [lambda-delta,lambda+delta] tends to 1, by the spectral theorem. Since lambda>0, the window may be chosen entirely in the true atomic sector. Moreover, the nearest spectral value lies within O(R^-2/3) and is necessarily a true positive eigenvalue for large R. No small-rho limit is needed. Reflected envelopes realize both radial-triad orientations.

This supports the physical semiclassical branch underlying the source: in these normalizable wavepackets, E^phi/(ell_Pl R) becomes lambda^-1/2 and the sine curvature tends to zero. In contrast to an improper delta eigenvector, all quantities here are evaluated on an actual Bohr state. For the regular inverse E^phi, the packet stays entirely in a tail away from the origin, so the same local error holds for its appropriately rescaled regular inverse.

Important unresolved joint issue: this gives a normalized vertex error O(R^-2/3), not an absolute C-label error smaller than every graph spacing Delta. In particular if b~ell_Pl R and Delta/ell_Pl is fixed, the bound for C_j is O(ell_Pl R^1/3). It does not establish accuracy of (C_{j+1}-C_j)/Delta for tensor-product packets on a Planck-spaced lattice. Establishing the original clock Hamiltonian's square-root evolution requires correlated vertex states, or a stronger joint approximation, not simply multiplying single-vertex delta functions. The symmetric original multi-vertex operator in 2023 Eq.23 also contains the noncommuting |E^phi|; it is not exactly multiplication by a function of C. Thus we have supplied the exact vertex spectral band, its positive discrete density, and true localized semiclassical quasimodes, while isolating the genuinely quantum multi-vertex clock issue rather than silently identifying the two models.
