[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Two commuting KS background exponentials can induce noncommuting finite boundary rotations

**Physical problem.** Recover the *finite* asymptotic translation and rotation operators from true connection smearings in the KS holonomy–background-exponential algebra. The observable is an ADM-type boundary charge, not a coordinate relabeling of a graph prior to imposing the Gauss and proper spatial constraints. This is a restricted exact-end construction, complementary to Varadarajan's state-dependent bulk finite diffeomorphism approximant [arXiv:1306.6126, (3.7)–(3.9)](https://arxiv.org/pdf/1306.6126) and Campiglia–Varadarajan's actual finite symmetry, phase and rigging formulas [arXiv:1412.5527, (8.1)–(8.4), (8.32)](https://arxiv.org/pdf/1412.5527).

Take compatible finite differentiability k and semianalytic radial cutoff H_R, zero for r≤R and one for r≥2R, with h_R=H_R' and h_R=O(R^-1). Work on the algebraic span of representatives whose *triad in a fixed asymptotic Cartesian/internal gauge* is exactly E0 outside a compact set, with all nontrivial graph support compact. For each finite input take the shell outside all these supports. Write β_D|s,E〉=|s,E+D〉, with the conventional gravitational/Planck constants absorbed into its label. All the finite β commute. The smearing for an asymptotic translation vector u or a rotation vector field V(x)=u×x is genuinely the ADM boundary one:
[
 D_R(V)^a{}_i=h_R(r)[V^a n_i-(V\cdot n)\delta^a_i].
]
On the Cartesian exact-end data Γ(E)=0. The classical pairing of D_R with A−Γ=γK is the radial average of the usual surface integral (K_ab−Kq_ab)V^a n^b, apart from the universal 8πGγ convention. Thus it is not an arbitrary delta-shaped excitation chosen to mimic the group. A charge on generic non-Cartesian ends would require the true Γ contribution and parity controls. The quantum statement here is about finite moves and avoids claiming a self-adjoint ADM momentum.

## Translation: exact, not first order in the translation

Let φ(x)=x−t u H_R(r). For any fixed t this is an orientation-preserving global diffeomorphism for sufficiently large R; its derivative differs from identity by a uniformly small rank-one map and it is proper. The map is identity inside, translation outside. If c=u·n and h=t h_R, then
[
 D\phi=I-hu n^T,\quad \det D\phi=1-hc,\quad
 \det(D\phi)(D\phi)^{-1}=(1-hc)I+h u n^T.
]
So E+tD_R(u)=φ*E (pullback), including in the interior and exterior. Pushforward by f=φ^{-1}, with no internal rotation, produces precisely this label and leaves the compact graph alone. Its KS phase is zero and its residual asymptotic translation is +t u. Consequently for every sufficiently large shell,
[
 \eta(\beta_{tD_R(u)}|s,E\rangle)=U(tu)\eta(|s,E\rangle).
]
This is equality, not convergence in estimated norm. In contrast β_{tD_R} tends **weakly to zero on the original KS Hilbert space** along pairwise disjoint shells for t≠0: for any two basis states their backgrounds can differ by at most one of those distinct labels; approximate two normal vectors by finite supports, using the unit norm. There is no strong kinematical limit. This order of applying rigging versus taking limits matters.

## Rotation: exact spin lift, with the KS phase retained

Now f(x)=Q_u(tH_R(r))x, Q_u a rotation about unit axis u. It is a global diffeomorphism at every angle, keeps r fixed, is identity inside and Q_u(t) outside. Pair it with internal g(x)=exp(tH_R(r)τ_u), its SU(2) lift, whose adjoint is the same Q. At output y the spatial differential is [I+t h_R(u×y)n_y^T]Q because n·(u×y)=0. Applying the compensating internal adjoint cancels the last Q, so
[
 (g,f)\cdot E=E+t h_R(u\times x)n^T=E+tD_R(u\times x).
]
The integral of the nonderivative part of the KS phase (8.4) is a multiple of ∫t h_R(n·u)d³x=0 by angular parity; the tangential rank-one term vanishes upon contraction with n_a. The total derivative has zero boundary integral because g=g_infty and the end triad has traceless internal generators. In the interior there is no graph action. Thus η(β_{tD_R(u×x)}ψ)=U(exp(tτ_u))η(ψ) eventually for every sharp input. On the given ℝ³ this does not manufacture spinorial behavior under 2π. The result also holds for finite sums by using a common large R; it defines the usual bounded residual action there. Bare individual β's at fixed R are *not* asserted to descend on arbitrary representatives. These statements concern representatives admitting the exact Cartesian exterior and the well-defined rigging classes they span; eventual answers are independent of choices within those representatives by the physical group law.

## The nonabelian boundary algebra cannot be read off at common cutoff

Use two different axes with Lie algebra rotation vectors A and B (angle absorbed), and write b_R(A)=β_D_R(A×x). At **the same** R, the kinematical product equals b_R(A+B), so its single large-shell rigged value is U(exp(A+B)), not in general U(exp(B))U(exp(A)). If S>2R and the starting data are interior to R, the inner shell leaves a valid representative exactly Cartesian beyond 2R. The outer shell then acts as the second physical rotation:
[
 \eta(b_S(B)b_R(A)\psi)=U(\exp B)U(\exp A)\eta(\psi).
]
With radii exchanged it is U(exp A)U(exp B). These different outer-radii answers do **not** violate commutativity of individual b_R,b_S on the kinematical space: commutativity interchanges operator order with radii and axes kept paired, not which axis has the outer radius. This also explains why taking common cutoff, product of limits and the two nested regulator limits is not interchangeable.

For a concrete witness use a fundamental gauge-invariant Wilson circle on E0 centered at +e_z, with small positive radius. A and B the +π/2 x and y turns send its center to −e_y (B after A), or +e_x (A after B). A proper transformation relating the resulting metric/graphs would be a Euclidean isometry with trivial asymptotic rigid part, hence identity; the two rigged states are orthogonal. No classically noncommuting matter spin or noncommutative β algebra has been inserted by hand. This is a kinematics-level construction of the finite asymptotic Euclidean action, not a full Hamiltonian constraint, boost, or time evolution.

**Verification levels.** KSBoundaryChargeShell checks the rank-one Jacobian-adjugate product in both orders, zero rotational radial contraction, angular adjugate and distinct physical circle centers at exact quarter turns. The differential, measure, cocycle and rigged Hilbert claims above are analytic. They complement, rather than refute, the physical unitarity statement in the primary reference.