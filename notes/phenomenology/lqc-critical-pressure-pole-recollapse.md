[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual same-matter LQC critical-density recollapse with a pressure pole: exact weak solution and unavoidable minimal-field UV divergence

Source P. Singh arXiv:0901.2750, https://arxiv.org/pdf/0901.2750, original effective flat equations and rational power EoS Eqs.(7),(9),(10),(21),(22). The earlier two packets distinguished interior density pressure poles from the special half-density holonomy cancellation. This final related result removes the previous test-extension ambiguity: place the original pressure pole exactly at the LQC critical-density turnaround, where H=0, and the *same* source matter equations do admit a natural two-sided isolated weak recollapse. The actual causal transfer through this recollapse is nevertheless UV divergent for an ordinary test scalar. This is a distinct real dynamical case rather than another arbitrary continuation of an inextendible interior-density branch.

## 1. Construct the two actual matter branches and match them weakly

Take B>0, 0<α<1, A=−Bρ_c^(1−α), giving exactly the source EoS

    P=−ρ−AB ρ^(2α−1)/(Aρ^(α−1)+B).

At its pole ρ=ρ_c, the Laurent coefficient in ρ+P is C=Bρ_c^(α+1)/(1−α)>0. Write y=ρ_c−ρ>0. On allowed effective density y≥0 the actual source equations give

    ρ+P=−C/y+D0+O(y),
    H=σ h0 √y √(1−y/ρ_c),    h0=√(8πG/3),
    y_dot=3H(ρ+P)=−3σ h0 C y^-1/2(1+O(y)),

where σ is the branch sign of H. At small positive y and fixed σ this is a genuine smooth ordinary solution away from the endpoint. Integration yields

    y^(3/2)= (9/2) h0 C |t| [1+O(|t|^(2/3))]

with time t=0 at the endpoint, in the incoming expanding branch σ=+ for t<0 and outgoing contracting branch σ=− for t>0. The exact two branches are time reverses by the autonomous effective equations with the branch sign also reversed. Their leading coefficient and regularity follow by the analytic local separation dt/dy and inversion in |t|^(2/3). Denote M=h0[(9/2)h0 C]^(1/3)>0. Then

    H(t)=−sgn(t) M |t|^(1/3) [1+O(|t|^(2/3))],
    a(t)=a_s exp[−(3/4) M |t|^(4/3)+O(t²)],
    H_dot=−(M/3)|t|^-2/3 + O(1).

This is an actual two-sided effective LQC recollapse solution of the same matter EoS on the punctured interval; no replacement of the matter after the event is needed. H and a,a_dot are continuous across the endpoint, with H=0 precisely at maximal density and maximal a. Both y_dot and H_dot have locally integrable singularities. Hence the Friedmann constraint is satisfied everywhere by continuity and the conservation/Raychaudhuri equations hold a.e. and distributionally, with no delta defect because their differentiated variables are continuous and locally absolutely continuous. Pressure itself is undefined at the single pole and behaves as |t|^-2/3 nearby; the weak solution is not asserted to be a classical C² metric through that point.

An isolated endpoint continuation of the same type cannot maintain σ=+ on the right while y≥0 because d(y^(3/2))/dt tends to a strictly negative limit. The contracting sign is forced for a genuine departing fiducial branch; conversely the constructed contracting branch does depart continuously. A time interval sitting on the pole would not satisfy the specified finite-a.e. pressure equation and is not admitted. This differs from the interior pressure-pole case H_s≠0: there H sign could not reverse continuously, and the same matter had no two-sided solution.

The local curvature is integrably divergent and timelike/null geodesics extend (a_s positive, metric C¹, conserved comoving momenta). The Tipler and Królak integrals are finite. In particular this is the source's intended weak singularity classification, with an actual LQC high-density recollapse rather than only gluing an arbitrary future metric.

## 2. Exact test scalar propagation through the genuine recollapse

For the ordinary minimally coupled massless scalar on this effective metric u=aχ, η=0 at recollapse, each Fourier mode solves

    u''+(k²−V(η))u=0,  V=a''/a=a²(2H²+H_dot).

Here t=a_s η+O(|η|^(7/3)). The constructed symmetric actual background has

    V(η)=C_v |η|^-2/3+O(1),    C_v=−(M/3)a_s^(4/3)≠0.

The remainder has integrable derivative by the Puiseux expansion from the actual effective ODE. In this case both one-sided amplitudes are the same nonzero coefficient fixed by the source equations, not free continuation parameters. Each mode has a unique continuous u,u' solution by the same L¹ potential Volterra argument as the earlier packet. To define inertial in/out modes, join smoothly to positive static scale factors outside a compact interval containing actual branches on both sides, or use finite regular endpoints with ultraviolet adiabatic initial/final bases. The local singular transfer asymptotic is unaffected by exterior smooth changes.

For incoming e^-ikη the exact integral equation gives

    β_k=(1/(2ik))∫ V(η)e^-2ikη dη + O(k^-2).

The error is the uniform O(k^-1) correction to the entire exact incoming solution times ||V||₁/k. The leading Fourier transform of an even cusp cut off smoothly near the origin is

    ∫|η|^-2/3 e^-2ikη dη
       = 2 Γ(1/3)cos(π/6) (2k)^-1/3 + O(k^-1)
       = √3 Γ(1/3) (2k)^-1/3+O(k^-1).

This follows by evaluating the two half-line gamma integrals with Abel damping and integration by parts on the cutoff tails. The bounded remainder with L¹ derivative contributes O(k^-1). Therefore the exact leading coefficient is

    β_k= [√3 Γ(1/3) C_v/(i 2^(4/3))] k^-4/3 + O(k^-2),

    |β_k|²= 3 Γ(1/3)² C_v² / 2^(8/3) · k^-8/3 + O(k^-10/3).

The amplitude is nonzero; the two actual sides add with cos(π/6), so even the precise time-symmetric recollapse cannot cancel it. The ultraviolet particle-number density integral ∫k²|β|² diverges as cutoff^(1/3) and produced energy integral ∫k³|β|² as cutoff^(4/3). On a finite three-torus the same divergence follows from the large-radius lattice-mode count. In a static out region the usual normal-ordered spectator energy is the corresponding positive number-weighted sum. Thus ordinary finite-volume Fock implementation of this exact mode transfer fails, in the specified spectator quantization, despite the actual same-matter weak solution and classical geodesic extendibility.

No arbitrary right continuation at the singularity was used in this result. Physical momenta can be arbitrarily high in the continuum test-field limit; with fixed UV cutoff this is finite, and full quantum gravity or backreaction may regularize or replace the effective solution. This is not an all-LQC instability, a contradiction of finite scalar density, or a statement about nonminimal/conformal scalars. It identifies a specific actual source LQC turnaround with integrably singular matter pressure and an explicit stronger ultraviolet obstruction than the generic noncritical-density metric experiment.

Lean boundary: LQGCriticalPressurePoleRecollapse.lean records the exact critical-density effective factors and symmetric cusp phase sum. Actual two-sided weak solution, Volterra scattering and UV limits are analytic.
