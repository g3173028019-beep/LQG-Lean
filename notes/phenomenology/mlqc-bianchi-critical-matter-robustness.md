[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Physical matter robustness of the critical mLQC-I Bianchi I solution: aligned Maxwell instability and inhomogeneous test-wave blue shift

Continue the actual Dec 2026 source [Gan et al., arXiv:2604.08912v2](https://arxiv.org/html/2604.08912v2), Eqs. (5)–(13), Theorem III.2 and our note mlqc-bianchi-critical-pp-tides.md. It established that the actual accessible massless-scalar critical branch approaches proper-time directional rates (-h,+h,0), finite volume v_s>0, with h>0. Here investigate physical matter stability by two distinct additions. First retain precisely the original mLQC-I gravitational Hamiltonian and explicitly add minimally coupled homogeneous aligned Maxwell matter. Derive the actual new finite-dimensional Hamilton equations (the primary paper treats isotropic stress only; the following is an extension, not its asserted model). Second propagate a nonzero inhomogeneous minimally coupled test scalar on the original critical effective metric. Full nonhomogeneous metric backreaction and full quantum dynamics are not claimed.

## 1. Explicit homogeneous Maxwell Hamiltonian and constrained reduced equations

Choose the diagonal metric and positive triads p_i=a_j a_k on a unit coordinate cell, v=a1a2a3. Take a homogeneous electric vector potential A_2(t) dx^2 with A_0=0. Maxwell action -1/4∫√(-g)F² gives L_E=v (A_2dot)²/(2N a_2²), canonical electric flux P_E=v A_2dot/(N a_2²) exactly conserved. Its proper-time physical electric field E_2=P_E a_2/v=P_E/p_2. Energy density and stress are ρ_E=E_2²/2=P_E²/(2p_2²), P_1=P_3=+ρ_E, P_2=−ρ_E (here P_i for pressures only, distinct from the conserved flux P_E). Off-diagonal stress and momentum flux vanish; this is consistent with the original diagonal homogeneous ansatz. The same matter Hamiltonian occurs for a homogeneous magnetic flux aligned along x^2. We use classical minimal Maxwell matter without inverse-triad or photon-specific polymer corrections and do not claim uniqueness of this extension.

Use the original gravitational constraint W from the preceding note, X_i=p_i c_i, x_i=√Δ X_i/v, mean B and deviations δ_i. Its extension is
    C=−v ρ_c^I W(x)+πφ²/(2v)+v P_E²/(2p_2²).
The Poisson brackets {c_i,p_j}=κ δ_ij, κ=8πGγ, with α0=κ√Δρ_c^I/2. The matter is independent of c_i, so the original volume and directional Hubble equations stay exact:
    vdot=α0 S v, H_i=α0(S−2W_i), H=α0 S/3.
The simplest way to derive non-isotropic stress evolution is
    Xdot_i=κ [p_i ∂C/∂p_i−c_i ∂C/∂c_i]
          =κ p_i (∂C/∂p_i)|_X .
At fixed X, variation of p_i changes v with logarithmic derivative 1/2 and all x_i through the common v, so the gravitational contribution is common to all three. Scalar matter contribution is -Cφ/2 common. Electric matter contribution is (1/2−2 δ_{i2}) C_E. Thus the prior conserved anisotropy charges D_i=X_i−ΣX_j/3 become
    Ddot_i=−2κ v ρ_E (δ_{i2}−1/3).
In particular D_2 strictly decreases whenever v>0 and P_E≠0, while D_1,D_3 increase equally; D_1−D_3 stays exactly constant. The actual dimensionless matter variables rφ=ρφ/ρ_c^I, e=P_E/(p_2√(2ρ_c^I)), rE=e² obey W=rφ+rE. Including the common X mean derivative on the constraint gives the proper-time system
    Bdot=α0[δ·∇W−2 rφ−(4/3) e²],
    δdot_i=−α0 S δ_i−4α0 e²(δ_{i2}−1/3),
    rφdot=−2α0 S rφ,
    edot=−2α0 W_2 e .
The last equation is independently immediate from Edot/E=H_2−3H=−2α0 W_2. The scalar identity remains free massless πφ=v φdot and rφ>0. These smooth equations preserve δ1+δ2+δ3=0 and the original extended constraint. For clarity check preservation directly:
    Wdot=S Bdot+Σ W_i δdot_i
         =−2α0 S rφ −4α0 W_2 e²
         = (rφ+e²)dot.
Thus this is an actual Hamiltonian-preserving extension, not an insertion of an exponential stress by hand.

## 2. Exact instability of the physical critical saddle

At the P1 critical limit the original scalar-only variables satisfy rφ=W_s>0, e=0, S=0, W_1=W_s/ζ_s, W_2=−W_s/ζ_s, W_3=0. Linearization of the full constrained system in the independent electric field e gives
    δ edot=−2α0 W_2(P1) δe = h δe ,
where h=2α0 W_s/ζ_s>0. Stress terms enter the other equations only as e², so this electric mode is a genuine additional independent positive eigenvalue of the extended reduced dynamics. It is also tangent to the extended constraint at e=0 because derivative of e² vanishes. Initial constrained data with arbitrarily small e≠0 are available by lowering rφ by e² at a fixed geometry, preserving rφ>0. This is more than describing a test-field perturbation: the original effective gravity Hamiltonian plus exact aligned minimal electromagnetic matter has an additional unstable direction, even after the symmetric scalar critical parameter is fine-tuned.

There is a direct nonlinear obstruction to retaining that future. If a nonzero aligned electric solution approached the P1 reduced geometry in proper time, then W_2→−W_s/ζ_s<0 and edot/e→h>0. Exact integration would make |e| grow without bound, which is impossible on the extended constraint. Indeed W is a globally bounded trigonometric polynomial: |cos xi+cos xk|≤2, |sin xi sin xj|≤1 imply
    0≤rφ+e²=W≤3 C0(1+q/γ²)=4q(1+2γ²).
This bound is loose but finite and independent of geometric coordinates. Since e≠0 at finite time remains nonzero by its first-order equation, such a trajectory cannot converge to the old P1. More quantitatively, in any fixed sufficiently small neighborhood of the old geometry with W_2≤−W_s/(2ζ_s), the exact equation gives
    |e(t)|≥|e(t_entry)| exp[(h/2)(t−t_entry)].
It must leave that neighborhood within (2/h)ln(√[4q(1+2γ²)]/|e_entry|) even if its scalar/anisotropy initial data were re-tuned. This bound follows from the exact constraint and does not rely on continuing a linear perturbation past the regime of small stress.

In fact there is no finite-density **reduced stationary point** of this minimally extended system with rφ>0 and e≠0: rφdot=0 would imply S=0 and then δdot_2=−(8/3)α0 e²<0. This excludes the class of true fixed reduced holonomy geometries with both matter components nonzero, not all future finite-volume oscillatory behavior or unbounded winding in the real holonomy variables. If the electric field is instead aligned along the contracting direction 1, its linear rate is −h; if aligned with stationary direction 3, the linear rate is zero and requires a separate nonlinear analysis. No blanket instability of every matter alignment is asserted, nor a final endpoint for the nonzero aligned expanding-direction field.

The old fine-tuned singular branch is consequently **not robust to all homogeneous physical matter**; it survives only in an exactly vanishing unstable vector matter field subspace for the alignment studied. This does not contradict the original isotropic-stress Theorem III.2. It explains a dynamical limitation of interpreting that critical solution as a realistic late-time state.

## 3. Independent minimally coupled inhomogeneous scalar waves blue shift on the original critical geometry

This section treats a minimally coupled test spectator field on the original scalar-only critical metric, without a new assumption about quantum perturbation dynamics or inhomogeneous effective constraints. On a compact homogeneous spatial torus, choose a nonzero real Fourier mode along the contracting direction 1 with wavevector k1 ≠ 0, the other components zero; normalize its spatial mode to unit average square. Its physical Klein–Gordon equation is
    Xddot+(vdot/v) Xdot+ω(t)² X=0, ω=|k1|/a_1 .
Since the original critical background has v→v_s>0 and exponential approach of the Hubble rates and derivatives, ω=C exp(ht)[1+O(e^(-ν't))] for some C>0. Set u=√v X and smooth bounded potential P=(√v)ddot/√v, to obtain
    uddot+(ω²−P)u=0.
Introduce y=∫^t ω(s) ds→∞ and w=√ω u. Direct differentiation gives
    w_yy+[1+ε(y)] w=0,
    ε=−P/ω²−ωddot/(2ω³)+3ωdot²/(4ω⁴).
All coefficients here are those of the specified Klein–Gordon equation, not guessed dispersion relations. The background estimates imply y∼ω/h, ωdot/ω→h, ωddot/ω→h², P bounded, thus ε=O(y^-2) is integrable. Convert (w,w_y) to its interaction picture by the exact free rotation matrix. The rotated first-order coefficient is bounded by |ε|, integrable. Its evolution matrix converges by Gronwall and the Cauchy criterion, and limit determinant stays 1 by trace zero, hence is invertible. Therefore
    w=A cos y+B sin y+o(1),
    w_y=−A sin y+B cos y+o(1),
with (A,B)≠(0,0) for every nonzero real mode initial data. This is a rigorous all-solution asymptotic without assuming an adiabatic vacuum or merely selecting the growing solution.

The spatially averaged energy density of that mode is exactly
    ρ_mode=(Xdot²+ω² X²)/2
          =(1/(2v))[(udot−vdot u/(2v))²+ω² u²].
In terms of w, up to bounded terms small compared with ω:
    ρ_mode=ω/(2v)[w²+(w_y−(ωdot/(2ω²)+vdot/(2vω))w)²]
          ∼ ω(A²+B²)/(2 v_s) .
The coefficient is strictly positive for every nonzero state in that specified real classical mode. Thus averaged test stress diverges exponentially, with rate h, along the actual critical cosmological future despite finite background comoving scalar density and finite scalar curvature invariants. An arbitrarily small initial wave amplitude eventually invalidates the fixed-background test approximation; this does **not** compute its nonlinear backreaction or prove destruction of the future in an unspecified inhomogeneous mLQC completion.

## Proof status

MLQCBianchiCriticalMatterStability.lean checks finite algebra of the new charge drift, growth and asymptotic oscillator energy. Canonical matter variation, constraint preservation, positive real-eigenvalue argument, dynamical residence bound and exact test scalar asymptotics are analytical. They use the actual original effective gravity Hamiltonian with a specifically defined classical matter extension (or a test field separately), neither a claim that the primary paper included vector stress nor a full quantum LQG result.
