[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact all-direction averaged null convergence violation on the actual improved Bianchi-I bounce

## Scope and physical result

Use the genuine standard improved Bianchi-I LQC massless-scalar effective Hamiltonian family constructed and proved global in standard-bianchi-maxwell-axial-scattering.md, from Wilson-Ewing 1711.10943 §III.A Eq.36. Specifically take its open small-trace-free-anisotropy initial-data family whose actual two ends have positive Kasner exponents in (0,1). We compute an invariant physical light-propagation quantity over each complete ray: the averaged Ricci null convergence \int R_{\mu\nu}\ell^\mu\ell^\nu dλ. It is strictly negative for **every nonzero conserved spatial covector**, including all oblique directions, via an exact positive screen-shear identity. This does not introduce an arbitrary fluid energy definition; the geometric Ricci tensor of the actual effective Bianchi-I metric is the observable. If one defines an effective Einstein stress tensor from it, the corresponding averaged null energy is negative by the same identity, but the fundamental original massless scalar itself has the usual positive stress. This is a result on the actual effective spacetime, not full LQG quantum operator energy conditions or an assertion about all mLQC-I sectors.

The exact metric is ds²=−dt²+Σ a_i²(t)dx_i², with physical directional H_i=\dot a_i/a_i and v=a_1a_2a_3. The previous global Hamiltonian proof gives positive a_i for every t∈ℝ and
\[
 a_i(t)=A_i^\pm |t|^{k_i^\pm}(1+O(|t|^{-1})),\quad
 H_i(t)=k_i^\pm/t+O(|t|^{-2}),\quad
 \sum k_i^\pm=1,\quad 0<k_i^\pm<1 .
\]
The asymptotic expansions and their derivatives arise from its genuine mean-phase/volume quadrature, not assumed independently here. It also provides smooth parameter dependence for small trace-free initial offsets and can fix all a_i(0)=a_B by an initial coordinate normalization.

## 1. Complete actual null rays and global physical optical screen

For any nonzero conserved spatial covector k=(k_i), define E(t)=√Σ k_i²/a_i² and unit physical observed direction n_i=k_i/(a_i E). The eikonal
\[
 S(t,x)=\sum k_i x_i-\int_0^t E(u)du
\]
has exact null gradient \ell_\mu=(-E,k_i). Its raised vector \ell=E∂t+Σ k_i a_i^{-2}∂_i is affinely geodesic because the covector is exact and null (gradient symmetry gives \ell^\nu ∇_\nu\ell_\mu=\tfrac12∂_\mu(\ell²)=0), with affine time dλ=dt/E. The same eikonal defines a hypersurface-orthogonal congruence, hence zero twist. Translation Killing vectors provide Jacobi fields for nearby rays with the same conserved k.

Choose two constant coordinate spatial vectors U_1,U_2 Euclidean-orthonormal in the plane k⊥. Their physical spatial tetrad components at t are a_i U_{A,i}. Since n_i a_i U_{A,i}=k_iU_{A,i}/E summed over i equals zero, these fields lie precisely in the screen orthogonal to the local energy direction, and are orthogonal to \ell in the spacetime. They are transported as connecting fields by the ray flow (all metric/flow coefficients only depend on t, and the constant spatial translations commute with it). Their Gram matrix is
\[
 G_{AB}=\sum_i a_i²U_{A,i}U_{B,i},
\]
positive definite for all finite t because a_i>0 and the two independent constant vectors never lose rank. The exact area determinant identity for a restriction of the diagonal metric to a plane yields
\[
 \mathscr A=\sqrt{\det G}=\frac{v E}{|k|}.
\]
Indeed, by the cross-product identity det G=|D U_1×D U_2|² with D=diag(a_i)>0; D U_1×D U_2=v D^{-1}(U_1×U_2), and U_1×U_2=±k/|k|. There is thus a smooth nonvanishing optical area for this genuine entire congruence; we do not pass through conjugate singularities of this particular translation screen or assume zero shear in an anisotropic model.

Since each asymptotic k_i^\pm is positive and each ray has at least one nonzero component, at both ends E(t)=Θ(|t|^{-k_{\min}^\pm}), where the minimum is taken among the active ray components. The affine time integral ∫ dt/E diverges at both ends. Spatial translation coordinates can be solved globally after t, so each of these actual metric null rays is complete in both affine directions.

## 2. Exact screen curvature identity and sign

Put H=diag(H_i) in the comoving orthonormal spatial tetrad, H_n=n^T H n, and P=I−n n^T the Euclidean projection onto the physical screen. Because ∇_{e_i}e_0=H_i e_i and ∇_{e_i}e_i=H_i e_0 while ∇_{e_0}e_i=0 for diagonal Bianchi I, the screen-projected optical tensor of \ell is exactly \mathcal B=E P H P restricted to the two-dimensional screen. Equivalently, differentiating the Gram matrix with respect to λ gives its symmetric bilinear form \frac12 G'=E U_A^T D H D U_B in the translated screen basis. Since the congruence has zero twist, the expansion and shear decompose \mathcal B symmetrically. The area law gives \theta=(\log\mathscr A)'_\lambda=E(\Theta-H_n); it also equals the trace of E P H P.

The square norm of this true screen tensor is
\[
 \operatorname{Tr}(\mathcal B²)=E²
      [\operatorname{Tr}(H²)-2n^T H²n+H_n²]
      =\tfrac12\theta²+\sigma_{\mu\nu}\sigma^{\mu\nu}\ge0 .
\]
It is the squared norm of a real symmetric restriction, not a potentially signed algebraic replacement. The identity follows by expanding the rank-one P projection or by the finite screen trace algebra in the sibling Lean file.

The affine null Raychaudhuri equation in four spacetime dimensions for the stated curvature convention is
\[
 d\theta/dλ=-\frac12\theta²-\sigma_{\mu\nu}\sigma^{\mu\nu}
           -R_{\mu\nu}\ell^\mu\ell^\nu .
\]
Since H_i=O(1/|t|) and E=O(|t|^{-k_\min}), the screen expansion tends to zero at both ends. The nonnegative screen-square integral converges, since dλ=dt/E and its integrand there is O(E/|t|²); Ricci null contraction is similarly integrable by H_i and \dot H_i estimates on both ultimate Kasner branches. All intermediate finite intervals are regular. Integrating over the entire complete ray gives the exact identity
\[
 \int_{-\infty}^{+\infty} R_{\mu\nu}\ell^\mu\ell^\nu\,dλ
 =
 -\int_{-\infty}^{+\infty} E(t)
   [\,\sum_i H_i²-2\sum_i n_i²H_i²+(\sum_i n_i²H_i)^2\,]dt <0 .
\]
Strict negativity holds for every direction: at each sufficiently distant end all H_i have the same strict sign, and the screen trace is asymptotically E(1−k_\min)/t (the weights n_i² concentrate among the slowest-decaying active Kasner directions). Since 0<k_\min<1, this is nonzero on an open tail interval; the squared screen norm cannot vanish there. Equivalently on either end the two-dimensional restriction of H is definite. No averaged NEC assumption was inserted. This is a concrete invariant realization of the geometric averaged null convergence violation needed by the effective complete bounce. The normalized combination of expansion and shear contains the shear physics which an isotropic H substitution would miss.

For a quantitative robust statement, normalize each ray by E(0)=1 (initial equal scales a_B). On any fixed compact proper-time interval away from the bounce center on which the isotropic H is nonzero, the exact screen-square integrand tends uniformly over the sphere of directions to its isotropic positive value as small anisotropy q→0; this follows from actual Hamiltonian parameter continuity and compactness. Thus a uniform strict negative upper bound on the full affinely averaged Ricci null convergence holds for all ray directions throughout a sufficiently small open neighborhood of the actual isotropic solution. It is not merely a separate negative example for each coordinate axis.

## 3. Exact isotropic calibration and timelike comparison

At q=0 the original massless-scalar standard-LQC isotropic solution is a=a_B(1+x²)^{1/6}, x=t/t_B, t_B=γλ/3, H=x/[3t_B(1+x²)]. The screen norm is exactly 2E²H². Therefore for any conserved nonzero k the full average is
\[
 -2\int E H²dt =-\frac{2|k|}{9a_B t_B}
       \int_{-\infty}^\infty \frac{x²}{(1+x²)^{13/6}}dx
 =-\frac{2|k|}{9a_B t_B}\,\mathrm B(3/2,2/3).
\]
Here B is the Euler beta integral. This is an exact finite signed curvature average on the genuine proper-time normalized background. With E(0)=1 the scale is −2 B(3/2,2/3)/(9t_B). In particular no affine rescaling changes the sign; physical normalization fixes the magnitude.

An analogous direct timelike invariant is also available for the geodesic comoving observer congruence u=∂t. Its expansion is Θ=Σ H_i, shear square Σ H_i²−Θ²/3, twist and acceleration zero. Raychaudhuri gives R_{00}=−\dot Θ−Σ H_i². Since Θ→0 at both Kasner ends and each H_i² integrable, \int_\mathbb R R_{00}dt=−∫_\mathbb RΣ H_i²dt<0. This is a distinct proper-time contraction, not confused with the affine null averaging expression or a particular matter-energy foliation. If desired define the geometric effective stress T_eff=G/(8πG); along null rays R_{\ell\ell}=8πG T_eff(\ell,\ell), so the negative averaged convergence is an actual necessary effective averaged-energy violation, whereas the minimally coupled classical massless scalar stress alone remains nonnegative.

## Verification boundary

StandardBianchiAveragedNullConvergence.lean checks finite rational physical screen trace/square, Gram area identities, expansion/shear decomposition, exact isotropic calibration algebra. Global null completeness for this particular actual Hamiltonian family, optical geometry, Raychaudhuri integration and the strict all-direction inequality above are analytic derivations, not claimed kernel-checked by the finite algebra. No claim of all-LQG averaged energy operator violation, no full build or paper correction.