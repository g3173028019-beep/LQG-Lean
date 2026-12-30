[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original Bianchi I polymer shear charges: nonregularity, exact conservation, and joint physical WDW readout

Primary source: Ashtekar–Wilson-Ewing arXiv:0903.3397v1 (https://arxiv.org/pdf/0903.3397), Eqs.(2.13)–(2.21),(3.35)–(3.37),(4.12). The source's original multiplicative angular shifts depend on volume only; classical differences p_i c_i−p_j c_j are conserved and relate to directional Hubble rates. Prior awe-full-sector-spectrum.md identifies the exact prime-torus decomposition and the family of angular-translation-respecting self-adjoint extensions, while awe-full-sector-extension-limit.md proves shared-core high-volume WDW spectral convergence. Here we connect actual conserved bounded polymer charges with the classical shear momentum observable, without pretending the nonregular quantum representation has the usual exact self-adjoint angular momenta.

## 1. Actual angular unitary charges and absence of a fixed real-log generator

Use the full Bianchi I positive lattice v_n=2+4n and angular rational orbit W²=Q_{>0}². For every r,s in W, the unitary

    (T_(r,s) f)(v,g,h)=f(v,rg,sh)

is an exact symmetry of the original finite-support constraint: its coordinate shifts commute with every actual rational shift (3.36),(3.37) and all volume-dependent coefficients. Select any full-sector self-adjoint extension S that commutes with these angular translations, whose existence/parameterization follows from the actual Fourier Jacobi fibres in awe-full-sector-spectrum.md. Then every T_(r,s) commutes with the spectral projections of S, hence with the positive-frequency projection and with its scalar-clock unitary. These are exact conserved physical unitary charges in the group-averaged initial Hilbert space of that chosen extension.

However their representation is nonregular in the real logarithmic angle. Choose any sequence distinct rational r_n→1 in the usual real topology. These elements escape each finite subset of the discrete group W; translations by them converge weakly to zero on ℓ²(W²) by finite-support approximation, and also on the Hilbert space including volume by the same argument on finite-support full basis data. Thus for every fixed nonzero state f,

    ||T_(r_n,1) f−f||²→2||f||²,

rather than zero. This remains true for any nonzero state in a positive spectral subspace, because the commutation just established leaves that subspace invariant. If a self-adjoint operator P_x on a nonzero angular-invariant physical subspace implemented T_(r,1)=exp(i (log r) P_x) for all rational r, its strongly continuous unitary group would contradict this inequality at log r_n→0. Likewise for y. So no fixed ordinary self-adjoint generator of real log translations exists there. This does not rule out conserved bounded functions of the actual discrete translations or other definitions of shear observables.

In the exact prime-torus representation a regular character r↦exp(i k log r) corresponds to coordinates (exp(i k log p))_p for real k. The set of all such characters has product Haar measure zero: its projection onto the prime-2, prime-3 torus is a countable union of finite smooth Lipschitz curve images, each two-dimensional Haar-null. Thus there is no nonzero Hilbert component supported precisely on regular log-momentum characters in the counting representation, despite the density of those characters in finite projections. The genuine WDW correspondence must therefore be a state-dependent preparation limit, not restriction to that null set as a Hilbert subspace.

## 2. Exact physical relation of the regular log momenta to classical shear charges

Classically the source uses {c_i,p_j}=8πGγδ_ij on the positive orientation sector. Directional logarithms σ_i=log λ_i satisfy σ_i=(1/2)log p_i plus constants. Consequently

    {p_i c_i, σ_j}=4πGγ δ_ij.

The regular Schrödinger log momentum convention is P_σ=-i∂_σ, [P_σ,σ]=−i, so the canonical difference p_i c_i−p_j c_j corresponds to −4πGγℏ(P_σi−P_σj) (common same-ordering constants cancel in the difference). In the logarithmic variables q=σ1+σ2+σ3−log(N/2), x=σ1, y=σ2, the directional derivative differences are ∂σ1−∂σ3=∂x and ∂σ2−∂σ3=∂y.

The exact source relation c_i=γ L_i a_i H_i and p_i=L_jL_k a_j a_k in the positive octant yields p_i c_i=γ V H_i for the physical fiducial-cell volume V. Hence the regular limiting shear momenta P_x=-i∂x and P_y=-i∂y correspond in these conventions to

    V(H_1−H_3) ↔ −4πGℏ P_x,
    V(H_2−H_3) ↔ −4πGℏ P_y.

They commute with the regular flat WDW scalar-clock generator because it is the original constant-coefficient differential polynomial. We now recover these continuous-valued shear readouts as limits of actual bounded conserved polymer operators, not by assuming the forbidden fixed Stone generator.

## 3. Fine-prime preparation defines genuine central-difference physical charges

Use the compensated rational sampler P_N already constructed for original full Bianchi I at high volume. It includes a finite prime exponent box for every actual shift needed by the compact geometry cutoff, and a rational generator t_N, independent of all those shift primes, with δ_N=log t_N>0 arbitrarily small. The actual anisotropy sample points are g=p_1^(x_1)...p_d^(x_d)t_N^m in each angular variable. The true log coordinate is α·x+mδ_N, and the original sample coefficient is the smooth compact envelope evaluated there, times the fixed finite-box/Riemann normalization. Every sample is normalized finite support after physical volume sampling.

Define on the original full polymer Hilbert space

    D_(x,N)=[T_(t_N,1)−T_(t_N^-1,1)]/(2i δ_N),
    D_(y,N)=[T_(1,t_N)−T_(1,t_N^-1)]/(2i δ_N).

For each N these are genuine bounded self-adjoint operators (bound δ_N^-1), built entirely from actual angular translation symmetries. They commute with each other and strongly with any selected angular-translation-invariant self-adjoint extension S of the original constraint, thus preserve the positive spectral physical Hilbert space and are conserved at every clock value. There is no assumption that the family D_(x,N) has a strong limit on a fixed physical datum.

For the compensated preparation, shifting by t_N changes precisely its independent integer index m by +1, leaving the finite prime-exponent box untouched. Hence the exact difference quotient acts on the sampled regular envelope by

    [f(q,x+δ_N,y)−f(q,x−δ_N,y)]/(2iδ_N).

There is no finite exponent-box boundary term for this generator; the finite support in the independent m-index comes only from compact support of the sampled envelope and is correctly represented by zero extension. The centered Taylor difference converges uniformly to −i∂_x f with error O_f(δ_N²) including its compact enlargement. Uniform shifted-grid Riemann estimates and the genuine volume normalization then give, for all f∈C_c∞(R³),

    ||D_(x,N)P_N f−P_N P_x f||→0,
    ||D_(y,N)P_N f−P_N P_y f||→0.

Together with prior full-sector shared-core convergence
||S P_N f−P_N Θ_W f||→0 and sample norm convergence, these give simultaneous graph consistency of all three actual conserved-charge operators and the original scalar generator with their regular differential counterparts. Only the scalar operator needs an extension choice; the finite difference charges are exact bounded operators at every N.

## 4. Joint spectral and relational shear matrix elements in original positive scalar-clock states

Let T_1=S, T_2=D_(x,N), T_3=D_(y,N) on the full sector, with S angular-translation invariant, and their target operators S_1=Θ_W, S_2=P_x, S_3=P_y. Both triples strongly commute. Every target is self-adjoint with compact smooth core; the sample graph convergence just shown and the uniform nonreal-resolvent bounds yield generalized resolvent convergence for each operator individually, using the dense core range argument from awe-full-sector-extension-limit.md. In particular for each continuous function F in C0 and each compact smooth f, the norms and mixed inner products of F(T_i)P_N f converge to those of F(S_i)f. One can strengthen this to a test-prepared sense: approximating F(S_i)f by compact smooth g gives

    ||F(T_i)P_N f−P_N g||²→||F(S_i)f−g||²

by expansion and the same norm/matrix-element limits.

This is sufficient to combine spectral functions. For fixed bounded continuous functions of the three operators vanishing at infinity, multiply the approximate prepared vectors by the next uniformly bounded functional operator and approximate the corresponding target image by a compact smooth test; induction proves convergence of all products of the three spectral functions. By strong commutation these are actual joint functional calculus operators, and products of C0 single-variable functions are uniformly dense in C0(R³). Therefore for every such continuous joint test h(E,k_x,k_y),

    <P_N f, h(S,D_(x,N),D_(y,N)) P_N g>
       → <f,h(Θ_W,P_x,P_y)g>.

The spectral measures of fixed test vectors are tight because their marginals converge and their norms converge, so bounded continuous joint tests can also be handled by compact cutoffs. The convergence is uniform across the symmetry-respecting original self-adjoint extension choices by the same shared-core argument for S.

Take now any smooth compact energy filter a supported strictly inside E>0 and any scalar-clock time T. The prepared *physical* states are a(S)e^(iT sqrt(S))P_N f, defined with the function zero at nonpositive E. Joint spectral calculations just established imply convergence of the actual conserved shear readout distributions in those positive-frequency states to those of the regular WDW packet, with the conversion factor −4πGℏ above. For example for a bounded continuous test φ of the two shear charges the limiting matrix element is

    <a(Θ_W)e^(iT sqrt(Θ_W))f,
      φ(−4πGℏ P_x,−4πGℏ P_y)
      a(Θ_W)e^(iT sqrt(Θ_W))g>.

Since the actual D_(x,N),D_(y,N) commute with the physical clock unitary, their distributions are exactly conserved at every N (not just asymptotically), and the regular limiting shear distribution has the expected conservation.

This proves recovery of the actual classical shear charge algebra in a controlled high-volume positive-clock spectral experiment. It leaves intact the nonregularity theorem for fixed polymer states and makes explicit why regular log momenta are not already exact observables of the full physical Hilbert space. No unbounded-log-generator convergence on all states, no finite-N identification of these bounded differences with curvature/shear operators at the bounce, and no classification of non-symmetry-respecting self-adjoint extensions are asserted.

## Lean boundary

AWEBianchiIShearCharge.lean gives finite exact central-difference odd-moment identity, log derivative-difference and Hubble/shear normalization algebra. Nonregular translation theorem, actual compensated sampler convergence, joint spectral approximation and physical shear data interpretation are analytic results, not asserted full Lean verification.
