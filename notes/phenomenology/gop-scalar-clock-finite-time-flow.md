[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Finite-time semiclassical propagation in the original macroscopic finite-graph scalar-clock vacuum Hamiltonian

CP13 analytical theorem. The companion finite Lean checks only exact symbol/commutator/residual coefficient algebra. This uses the actual original vacuum gravity operator (Gambini, Olmedo, Pullin, arXiv:2311.05766 Eq.10,12,23) and its existing self-adjoint realizations built in gop-scalar-clock-finite-graph-realization.md. It supplies a real finite-time dynamical bridge, beyond a first derivative or an effective Hamiltonian substitution. Scope: fixed finite number of radial sites in a macroscopic shell; the original Planck-spaced/growing graph limit, matter coupling and extension uniqueness are not implied.

## Scaling and original principal symbol

Let L/ell_Pl=1/h→infty, and keep the number of radial vertices fixed. At site i let x_i/L=u_i>0 and Delta/L=delta>0 fixed (one may take rational u_i,delta and a compatible integer subsequence of L/ell_Pl to meet the source radial area labels). Let r_i=u_i+delta/2, beta_i=b_i/L (using b_i=i Delta as literally displayed in C_i; if b_i=x_i is intended, beta_i=u_i). The asymptotic shell is away from the inner endpoint, so beta_i>0. Set r_S/L=m_0 fixed. On the original full transverse shift lattice mu_i=epsilon_i+d_i n_i define
```
s_i=h mu_i, S_i psi(n)=psi(n+e_i), a=1/(4rho²),
V_{i,h}(s_i)=(r_i/h)² v_rho(s_i/h),
c_{i,h}=C_i/L=m_0-beta_i c+beta_i [a(S_i+S_i*−2)+V_{i,h}],
D_{i,h}=(c_{i+1,h}-c_{i,h})/delta, B_{i,h}=sqrt(|D_{i,h}|),
Q_i=|E_i^phi|/L=|s_i|.
```
The exact Thiemann potential is uniformly bounded by C h^-2 globally. On compact positive s intervals its expansion and all derivatives have uniform asymptotic expansions, leading V_{i,h}=r_i²/s_i²+O(h²), by expanding the two real fractional powers on that tail. The original normalized Hamiltonian, on the common domain,
```
A_h = H_grav/(F Delta L)
 = (1/(2sqrt(2))) sum_i (Q_i B_{i,h}+B_{i,h} Q_i).
```
The actual self-adjoint extensions of the original H supplied earlier give self-adjoint extensions of A_h by scalar rescaling. Their physical time t corresponds to tau=h F Delta L t in the equation i h d_tau psi=A_h psi. If l_0 is proportional to L, this is a macroscopic physical time scale proportional to L.

The principal symbol on the real phase coordinates (s_i,theta_i) is
```
c_i(s,theta)=m_0-beta_i c+beta_i[-4a sin²(theta_i/2)+r_i²/s_i²],
D_i(s,theta)=(c_{i+1}-c_i)/delta,
H_0(s,theta)=1/sqrt(2) sum_i s_i sqrt(-D_i(s,theta))
```
on the positive orientation and strictly negative gradient region. The exact lattice step gives Poisson bracket
```
{f,g}=sum_i d_i(∂_{s_i}f ∂_{theta_i}g - ∂_{theta_i}f ∂_{s_i}g).
```
In particular this retains the full sine curvature phase; it is not the source's simultaneous delta label approximation.

Fix an initial point z_0 in the open region s_i>0 and D_i<0. Assume its H_0 classical trajectory z(tau) for |tau|≤T stays in a compact interior subset of s_i>0, D_i≤-kappa for a kappa>0. Such an interval always exists locally for any such point. An example class comes from the earlier chosen decreasing l-profile with positive normalized lambda_i and small nonzero phase, solved for s_i through the exact lattice symbol. There is no assertion about reaching D_i=0 or s_i=0.

## Theorem

For every fixed T satisfying this trajectory condition there exist normalized actual Bohr lattice states Phi_h in the simultaneous negative-gradient spectral sector and the dense common operator domain of the previous construction such that, for every self-adjoint extension A_h^ext agreeing with that domain,
```
exp(-i tau A_h^ext/h) Phi_h
```
has the semiclassical distributions of z(tau), uniformly for |tau|≤T. More precisely, it is norm-close to all algebraic orders in h to a bounded smooth auxiliary propagation of a standard initially localized coherent packet. The auxiliary operator is used only inside the proof and its classical principal flow agrees with H_0 near the entire trajectory. The assertion applies to bounded semiclassical observables there, and to each actual normalized C_i/L and D_i (their global norms only grow polynomially in h^-1), and to bounded radial-triad position projections. It does not infer unbounded triad moments from mere norm convergence.

We prove the theorem with enough detail to address the original singular potential/core and square-root domain. All estimates below are for fixed finite graph dimension.

## Lemma 1: smooth spectral functions are microlocally local in the original lattice position

Choose nested compactly supported position cutoffs in a positive-s neighborhood of the compact trajectory. Replace V_{i,h} outside a slightly larger such neighborhood by a uniformly smooth bounded real potential V_{i,h}^loc which equals the actual V there; use a smooth cutoff away from zero, where the explicit regularization is uniformly smooth to all orders. Use the same constant hopping. Then D_{i,h}^loc and D_{i,h}^orig have the same hopping and differ by a diagonal of norm O(h^-2) supported a fixed positive position distance away from the inner cutoff.

For any f in C_c^infty(R) and position cutoff chi supported strictly inside the agreement region,
```
||(f(D_orig)-f(D_loc))chi||=O(h^N)
```
for every N. The statement remains true after multiplication on the left by any fixed polynomial position weight (1+|s|)^p, and extends to finite products of such smooth spectral functions by nesting cutoffs. Here is a proof that does not require globally bounded derivatives of the original singular diagonal.

Write D=T(s)+K with real diagonal T and uniformly bounded finite-range hopping K (one or a few lattice steps, fixed finite graph). In the interaction picture for e^{itT}, K(t) is still the same finite-range hopping with unchanged norm bound. Its Dyson series shows that the operator norm from a region to a region requiring at least m lattice steps is bounded by sum_{k>=m}(C|t|)^k/k!. For a fixed positive position separation, m>=const/h. For |t|≤h^-1/2, that tail is O(h^N) for every N, uniformly; a polynomial position weight only gives a polynomial factor in the number of shift steps and does not alter superalgebraic decay. Long-time weighted propagation has the bound C_p(1+h|t|)^p for states initially in a bounded position support: commute the weight w(s)^p through the hopping, whose differences are O(h w^{p-1}), and integrate inductively using that all diagonals commute with multiplication. Bounded truncated weights give the same estimate uniformly and pass by closedness/monotone convergence. This proof is independent of how large T is.

Now express f(D) via the Fourier integral of unitary e^{itD}. For short times |t|≤h^-1/2 use the Duhamel difference of the two D propagators: D_orig-D_loc is supported away from chi, its norm is O(h^-2), and the localized propagator must cross at least m steps before seeing it. The preceding weighted tail thus gives O(h^N) for all N after integrating in t. For long times use sufficiently rapid decay of fhat, weighted propagation polynomial in h|t|, and the norm bound for both unitary propagators. This proves the lemma. The same argument for one D gives superalgebraic off-position tails of f(D)chi, and uniform boundedness on fixed weighted l² spaces. Consequently products can be compared by inserting nested support cutoffs after each factor, telescoping, and controlling the complementary tails by these weighted estimates. This applies to functions of the commuting finite-family gradients, even though one comparison is made at a time.

## Lemma 2: regular bounded Hamiltonian and lattice semiclassical calculus

Choose for each i a smooth compactly supported real F_i which equals one on a neighborhood of the compact set of classical D_i values along z(tau), and is supported strictly in D_i<0. Choose a smooth compactly supported root function b_i(t) equal to sqrt(-t) on a neighborhood of supp F_i. Choose smooth bounded real q_i(s) equal to s_i in the position agreement region. Define
```
Pi_h^o=product_i F_i(D_{i,h}^orig),
Pi_h^l=product_i F_i(D_{i,h}^loc),
A_h^l = (1/(2sqrt(2))) sum_i(q_i b_i(D_{i,h}^loc)+b_i(D_{i,h}^loc) q_i).
```
A_h^l is bounded self-adjoint. D_i within each family commute exactly, because each vertex C_i acts on its own factor. The localized functions preserve Dom Q_i by the weighted Fourier commutator estimates established in the previous domain packets.

We record the elementary lattice symbol calculus used here. A smooth symbol a(s,theta), periodic in theta with uniformly bounded derivatives and rapidly decaying theta Fourier coefficients a_m(s), is quantized by Op_h(a)=sum_m a_m(s) S^m. Its operator norm is bounded by sum_m ||a_m||_infty. The exact product multiplies a_m(s) by b_n(s+h d*m), with d*m denoting the vector of d_i m_i. Taylor expansion to order N, with all Fourier moments summable by smoothness, yields complete uniform h-asymptotic product and adjoint expansions. In particular
```
[Op_h(a),Op_h(b)] = i h Op_h({a,b})+O(h²).
```
For real bounded self-adjoint D_h of this class, smooth f(D_h) belongs to the same symbol calculus to arbitrary finite asymptotic order, with principal symbol f(d_0). One direct justification is to use the almost-analytic extension formula. Extend f(x) to a compactly supported smooth ftilde(x+iy) with partial-bar derivative O(|y|^M), obtained by a finite Taylor expansion in iy with cutoff (M chosen arbitrarily large). Cauchy-Green gives f(D_h) as the resolvent integral by the scalar spectral theorem. The resolvent leading symbol (d_0-z)^-1 and successive product corrections give a parametrix whose finite-order residual is O(h^N |Im z|^-K) for finite K, by the Taylor product formulas above. The true resolvent norm ≤|Im z|^-1 then controls the error, integrable after choosing M sufficiently large. Higher symbol terms involve derivatives of f at d_0, obtained by the integrals of higher resolvent powers; in particular if f is constant on an open phase neighborhood, the full symbol equals that constant there to every displayed order. This local statement also follows inductively because all corrections involve at least one derivative of f or of the localized principal/expansion functions. Thus Pi_h^l is microlocally the identity near z(tau), with all higher symbol corrections zero, not merely its leading symbol equal to one. A_h^l has principal H_0 on that neighborhood and is smooth/bounded globally.

## Lemma 3: actual smooth auxiliary propagation is microlocalized along the classical flow

Let psi_h^0 be a normalized lattice coherent state at z_0: a Gaussian in s with width sqrt(h), times the phase exp(i n dot theta_0), and optional fixed compact position cutoff equal to one near s_0. Its position tails and the periodic Fourier momentum tails outside any fixed neighborhood of theta_0 are O(h^N) for all N (Gaussian estimates and Poisson summation). For any symbol vanishing in a phase neighborhood of z_0 to all orders of its h expansion, the corresponding operator applied to psi_h^0 is O(h^N) for all N. To see it, insert position and Fourier momentum cutoffs whose product is one on the state to superalgebraic error, and whose phase support lies inside the vanishing region. The lattice Taylor product expansions show every product coefficient vanishes, giving the desired estimate.

Propagate psi_h^l(tau)=e^{-i tau A_h^l/h}psi_h^0. For fixed |tau|≤T, lattice Egorov follows by differentiating U_l^-1 Op(a) U_l and using the above commutator product expansion. The leading transport is the Hamiltonian flow of the principal symbol. Recursively solve the finitely many linear transport equations along the smooth flow to cancel successive h powers; their residual O(h^N) is controlled by integrating conjugation by the unitary propagator. The higher equations have sources built from derivatives of lower symbol coefficients and Hamiltonian coefficients, so a symbol vanishing on an open neighborhood of the trajectory remains microlocally zero after pulling it back along the flow to the initial point. This gives uniformly in |tau|≤T the superalgebraic norm localization near z(tau) for all such observables. For time-dependent cutoff estimates, the trajectory is compact and neighborhoods can be chosen uniform over the interval. Classical principal values of smooth bounded observables follow by the same leading transport and the initial Gaussian localization.

In particular choose a fixed compact position cutoff chi=1 on a neighborhood of the projected trajectory, with support strictly inside the true V agreement region. Then
```
||(Pi_h^l chi-1) psi_h^l(tau)||=O(h^N)
```
for every N, uniformly in time, and the commutator [Pi_h^l chi,A_h^l] applied to psi_h^l(tau) has the same estimate. All coefficients of the operator localized away from the trajectory vanish, including the higher coefficients of the F spectral functions by the preceding lemma.

## Lemma 4: lift the auxiliary evolution into the real original ordered-product domain

Define the time-dependent genuine-domain vector
```
Psi_h^app(tau)=Pi_h^o chi psi_h^l(tau).
```
For each h, the compact position factor chi is finite rank on the fixed finite lattice dimension and its image consists of finite-support Bohr states. The smooth spectral cutoff Pi_h^o gives nonzero negative gradient support and is exactly of the previous common-domain construction. Thus Psi_h^app is in the original common domain, and its time derivative is defined there as a finite-rank input followed by the bounded cutoffs. It is differentiable in graph norm for each fixed h, since applying the original ordered products to the finite-dimensional cutoff image is a bounded linear map for that h. Lemma 1 and Lemma 3 show
```
||Psi_h^app(tau)-psi_h^l(tau)||=O(h^N) for every N.
```
We must also control the actual unbounded Hamiltonian on Psi_h^app, not only its norm. The first ordering Q_i B_i^o Pi_h^o chi equals Q_i b_i(D_i^o) Pi_h^o chi exactly by spectral cutoff. Lemma 1 with a position weight, and the equality of Q_i=q_i on the larger agreement region, replaces it by q_i b_i(D_i^loc) Pi_h^l chi modulo O(h^N) operator norm: any weight outside the agreement region sees superalgebraically small tails.

For the other ordering,
```
B_i^o Q_i Pi_h^o chi
 = b_i(D_i^o) Q_i Pi_h^o chi
   + (B_i^o-b_i(D_i^o)) [Q_i,Pi_h^o] chi.
```
Indeed (B_i^o-b_i(D_i^o))Pi_h^o=0, so the discarded right-order term is identically zero. The first term again agrees with its smooth local counterpart by the weighted locality estimates (insert nested position cutoff between the factors; the discarded complement is superalgebraically small). The second term is not estimated by an unjustified operator bound on the nonsmooth root commutator. Instead replace [Q_i,Pi_h^o]chi by [q_i,Pi_h^l]chi using the weighted locality lemma. Its full smooth symbol vanishes near the classical trajectory because Pi_h^l is microlocally one there. Applied to psi_h^l(tau) it is O(h^N) for every N by Lemma 3. Multiplication by B_i^o-b_i(D_i^o), whose norm is at most O(h^-1) from the actual h^-2 global diagonal bound, still leaves superalgebraic error. Thus
```
||(A_h^ext Pi_h^o chi - A_h^l Pi_h^l chi) psi_h^l(tau)||=O(h^N)
```
for all N uniformly in time. This comparison uses only the common-domain action; it is independent of the selected self-adjoint extension.

## Finish by a true unitary error estimate

Since ih d_tau psi_h^l=A_h^l psi_h^l,
```
ih d_tau Psi_h^app-A_h^ext Psi_h^app
 = (Pi_h^o chi A_h^l-A_h^ext Pi_h^o chi)psi_h^l.
```
By Lemma 1 replace Pi_h^o chi in the first term with Pi_h^l chi, by Lemma 4 replace the second with A_h^l Pi_h^l chi; their difference is the superalgebraically small commutator controlled in Lemma 3. Hence the actual Schrödinger residual is O(h^N) for all N on the original domain. Choose
Phi_h=Psi_h^app(0)/||Psi_h^app(0)||,
an actual normalized negative-gradient domain state. For any original self-adjoint extension, unitary Duhamel now gives
```
||e^{-i tau A_h^ext/h}Phi_h-Psi_h^app(tau)||
 <= O(h^N)+(1/h) int_0^|tau| ||residual|| dt
 = O(h^N) for every N
```
after increasing the residual order. Combining with Lemma 3 proves the theorem, uniformly for fixed |tau|≤T. The original exact time evolved state also remains in the negative-gradient branch with probability 1-O(h^N) for all N in this interval, because the genuine-domain comparison state is exactly supported there. This is a semiclassical dynamical statement, not exact invariance of the branch.

The normalized actual C_i/L and D_i can be tested without using unbounded triad: their global operator norms are O(h^-2). Their smooth localized symbols agree on the position neighborhood; all fixed powers can be treated similarly and the superalgebraic norm error absorbs these polynomial norms. In particular their means and variances tend to the classical values and zero, respectively, along z(tau). The bounded position and shift-phase distributions also concentrate. We do not infer convergence of unbounded Q_i moments for arbitrary selected extensions from the norm closeness.

## Outstanding scope

* The result is for the original finite number of macroscopic graph cells with Delta/L fixed, not the large number of mesoscopic cells or the original fixed small Delta/ell_Pl. Uniform growing-graph estimates on the symbol calculus, and ultimately the fixed-Planck-grid obstruction, remain separate. It is not a proof of continuum Einstein dynamics.
* It applies for a fixed finite scaled time interval that stays away from both zero gradients and triad degeneration, not across the square-root singular hypersurface, not arbitrarily long physical time, and not a full quantum black-hole scattering result.
* Vacuum gravity only. The original coupled matter true Hamiltonian with unbounded field modes and positive radical needs separate self-adjointness/domain and propagation theory.
* Any self-adjoint extension agreeing with the established common domain gives the same finite-time leading behavior in this localized branch; this does not select or prove uniqueness of the extension for generic states.
