[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Removing a hard future scalar cutoff does not select a unique quantum domain

In the original flat, orientation-even negative-exponential LQC constraint C=−∂φ²−Θ−q exp(2aφ)N², the right scalar endpoint requires a reality-compatible reflecting law. Can a natural prescription, impose zero wavefunction at a finite far-future scalar time and then move that time to +∞, select the domain without extra physical data? The answer is no for this unmodified Dirichlet prescription, at **every** a,q>0, with the original volume links and all volume channels retained. This is an exact full-constraint resolvent statement with one fixed source, not merely distinct reflection phases of a separated volume equation.

## The cut operators and admissible strict Dirichlet condition

Fix any compact scalar interval I. For each finite scalar cut Φ=log(T)/a beyond I, put H_T=L²((−∞,Φ),dφ;K) and J_T:H_T→H the isometric zero extension, with P_T=J_T* restriction. The symmetric minimal operator on this left interval starts on smooth compact scalar/finite-volume states. In addition impose the following ordinary strict Dirichlet domain: restrict every true retarded wave v_F with finite-duration F supported before Φ and with position v_F(Φ)=0. The restricted wave has zero past and its actual scalar momentum is strict. Such restrictions are in the adjoint domain; adjoining them to the closed minimum graph is symmetric by the true Green identity since both endpoint position values vanish and the earlier past boundary is identically zero. It is conjugation invariant because C and the node are real. The dense symmetric closure thus admits real self-adjoint realizations A_T. The following statements hold for *any* such realization at each T; uniqueness of its rough finite-cutoff domain is not needed. This is the actual cutoff theory on its own auxiliary Hilbert space, not a new timelike wall potential.

For each z∉ℝ compare its full-space compressed resolvent R_T(z)=J_T(A_T−z)⁻¹P_T, with uniform norm ≤1/|Im z|. Restriction/extension here are Hilbert maps, not a claim that zero extension of a Dirichlet state belongs to the full operator graph (its derivative can jump at the cutoff).

## Exact asymptotic phase accumulation of the true node

Write τ=exp(aφ), D=dN, d=√q/a, and as before Ψ=τ⁻¹ᐟ²u. The one-sign position maps F_σ(T) for u from the true asymptotic trace h_σ satisfy, for each fixed h∈K_s and s=0,1/2,1,

    ‖F_σ(T)h−exp(iσ DT)h‖_{K_s}→0.

This is genuine inverse-wave scattering in the [true weighted scales](lqc-full-exponential-right-endpoint-scattering.md), not operator-norm replacement of arbitrarily high number channels. Its inverses are uniformly bounded on each of these fixed scales for sufficiently large T, as follows from the same [node proof's](lqc-domain-selected-exact-finite-clock-node.md) geometric-optic construction. In positive angular frequencies F_σ is, modulo a term of norm O(1/T) (indeed mapping to one stronger scale by the residual estimate), the compression of multiplication by a positive A_σ=1+O_C^k(T⁻²) and a circle diffeomorphism Q_σ=b+constant+O_C^k(T⁻²). The full-angle map and its inverse have bounded Sobolev norms independent of T. The positive/negative-frequency off-blocks of both maps are O(T⁻²): a coefficient has phase derivative ≥C(j+m), j≥1,m≥0; integration by parts gives a T⁻² factor from the amplitude derivative or Q'', and each subsequent integration gains another inverse power of j+m, while all coefficients' spatial derivatives of deviation from a translation are O(T⁻²). Choose the number of integrations beyond that needed for the weighted Hilbert–Schmidt bound. This gives a uniformly bounded two-sided parametrix, with errors tending to zero in operator norm, and hence a uniform inverse of the exact one-sign map by a Neumann series. This supplements strong scattering where it is insufficient by itself to control inverses.

The nodal raw trace law is exactly T_D(T)=−F_-(T)⁻¹ F_+(T). Along any sequence with dT mod 2π→θ, exp(±iDT)→exp(±iθN) strongly in each fixed K_s, by dominated convergence of the countable coefficients. Uniform inverse bounds and strong convergence consequently give

    T_D(T) → T_θ=−exp(2iθ N)       strongly in K_s.

The corresponding flux law U_D=D^{1/2}T_D D^{-1/2} converges strongly on K and on its strict graph scale Dom D^{1/2}. Each limit is a genuine regular reality-compatible diagonal reflection of the original full-line operator, but the phase θ need not have a unique cluster point. Crucially this is an original strongly convergent phase limit on fixed strict preparations, not just the unbounded instantaneous phase speed.

## Two cut sequences separate one and the same actual source

Take sequences T_m^0=mπ/d and T_m^1=(mπ+π/2)/d (the initial finite terms before I may be discarded). The limit laws are T_0=−I and T_1=−(−1)^N. They are opposite on the true first-volume normalized number vector e₁. Choose full future trace pairs

    r=(e₁,−e₁),            s=(e₁,+e₁).

By [compact-clock controllability](lqc-whole-clock-joining-and-causal-control.md) on I there is one bounded right inverse B mapping strict pairs in Z₁ to their retarded sources. Let F=B r, G=B s, v=v_F and w=v_G be the corresponding original full-line maximal graph waves. They have identical source interval I and zero past. Their exact Green current is nonzero:

    |<C*v,w>−<v,C*w>| = 4 a d.

The factor comes from the true flux 2ia(〈D r₊,s₊〉−〈D r₋,s₋〉), with e₁ of unit K norm. For any cut T adjust the trace pairs using the *actual* T_D(T), keeping first coordinate e₁ fixed. Along sequence 0 let F_T=B(e₁,T_D(T)e₁); along sequence 1 use G_T defined by the same expression. Their source norms converge to F and G respectively because the nodal convergence holds in the strict K₁ scale. True causal control gives v_{F_T}→v and v_{G_T}→w in full maximal graph norm, including their actual normalizable future tails. Their restrictions satisfy the cut Dirichlet condition exactly, and hence belong to the chosen A_T graphs. These adjusted sources are auxiliary tests only; the measured preparation below is the same at every cutoff.

Fix z∉ℝ once, and set Q=F−z v in the original full Hilbert space. On sequence 0 the resolvent identity and uniform norm bound yield

    R_T(z) Q → v

in the full auxiliary norm: subtract the exact cut equation with source P_T(F_T−zv_{F_T}), take the norm error of Q−(F_T−zv_{F_T}), and use strong convergence J_TP_T→I for the final v approximation. On sequence 1 let w_T=J_TP_T v_{G_T} and g_T=J_TP_T G_T. They tend in H to w and G, and the exact self-adjoint resolvent equation implies

    <g_T−conj(z) w_T, R_T(z)Q> = <w_T, Q>.

If its resolvent output also tended to v this would contradict the nonzero Green current above. More quantitatively subtract the pairing with v and use Cauchy–Schwarz to obtain

    liminf_(sequence 1)||R_T(z)Q−v||
                  ≥ 4ad / ||G−conj(z) w||  > 0.

The denominator is nonzero by the same current, or the resolvent-test identity. This excludes a universal strong resolvent limit, even if sequence 1 has no limit at all. One can use a *single compact-scalar and finite-volume source* in this separation: approximate Q in the auxiliary norm by such a source Q̃; the uniform resolvent bound makes the change in each compared vector at most ||Q−Q̃||/|Im z|. Choose it smaller than one eighth the indicated positive separation. The pairwise output distance remains bounded away from zero between sufficiently late cuts in the two sequences. It is not necessary that Q itself is a compact source.

The same argument is valid for full-line self-adjoint realizations containing the exact T_D(T) strict reflection domain (those are the domains giving finite position nodes without introducing a cut). In either implementation, any genuine self-adjoint strong resolvent subsequential limit with phase θ has to contain all strict trace tests of the regular law T_θ, by approximating each in graph norm and passing its resolvent identity. We do not assert all such subsequential limits exist, or uniquely exhaust the rough global boundary. A prescription which intentionally tunes cutoff phase or introduces a compensating boundary interaction could pick a regular law rather than the untuned Dirichlet sequence; that requires extra boundary data. The present result does not settle which physical regulator one should choose, nor absolute uncalibrated zero measure of any specified full-line realization.

Lean 4.37.1 LQCExponentialDirichletCutoffDomainSelection.lean certifies neutral and opposing finite boundary-current algebra, all-n phase parity, exact conjugate spectral cancellation and quantitative nonzero resolvent-distance inequality. The full true scattering, compact-clock source transfer, operator graph and strong-resolvent argument are analytic.
