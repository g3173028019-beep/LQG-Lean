[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual massive hybrid LQC effective scalar and tensor propagation across the whole bounce and its two oscillating matter tails

Use the actual effective hybrid Mukhanov–Sasaki and tensor mass (e.g. the authors' Eq.(5)/(7), *Mass of Cosmological Perturbations in the Hybrid and Dressed Metric Formalisms of Loop Quantum Cosmology*, Universe 8,463 (2022), https://www.mdpi.com/2218-1997/8/9/463; same standard hybrid formulas in primary work on vacuum/power-spectrum dynamics). Use the actual standard homogeneous effective LQC equations with quadratic inflaton potential, not the pure massless background of the older Legendre notes, and follow its complete expanding and contracting ends. This result gives a rigorously defined finite-time full Fock propagation and a qualitatively different asymptotic **massive scalar physical resonance** from the tensor Jost propagation. It does not infer an observational primordial spectrum or question finite-interval adiabatic-vacuum choices in the literature. It concerns the effective hybrid propagation specified by these actual equations, not the full microscopic coupled-constraint UV construction.

## 1. Exact background and its genuinely massive oscillatory tails

Let V(φ)=m²φ²/2 with m>0, cosmic time t, scale a>0. The true homogeneous effective equations are
```
ρ=(φdot²+m²φ²)/2, P=(φdot²−m²φ²)/2,
H²=(8πG/3)ρ(1−ρ/ρc),
Hdot=−4πG φdot²(1−2ρ/ρc),
φddot+3H φdot+m² φ=0.
```
Take nontrivial regular bounce data with ρ=ρc (for example kinetic-dominated bounce), and subsequent expanding branch. The bounded ρ, φ, φdot,H and their finite smooth ODE derivatives ensure global finite-time existence; a stays positive over each finite t interval. If bounce exactly potential dominated φdot=0, m>0 makes it immediately evolve since φ≠0; Hdot then becomes positive on sufficiently small neighboring times at the high-density bounce. Away from this single equality, ρ>0 by uniqueness, and on the expanding side ρ decreases. Its limit must be zero: if ρ tends a positive limit below ρc, H stays positively bounded, ∫φdot²dt<∞ by energy loss, φdot→0 by uniform continuity, and the scalar ODE then forces φ→0 (otherwise on an interval of fixed length the acceleration −m²φ is separated from zero). This contradicts positive limiting ρ. The limit cannot be ρc on the expanding side because energy has strictly dropped below it after the bounce. Time reverse gives the contracting end with |t|. Thus H→0 and ρ→0 at both ends, with no assumption of averaging the scalar into an ideal dust fluid.

On the expanding low-density tail write
```
φ=√(2ρ)/m sin θ,   φdot=√(2ρ) cos θ,
R=ρ^-1/2,   A=√(24πG).
```
The true equations give
```
Rdot=A √(1−ρ/ρc) cos² θ,
θdot=m+(3H/2) sin 2θ.
```
The latter follows by differentiating φ and energy; it extends through cos θ=0 by differentiating the second polar coordinate or continuity. Since H→0, eventually θdot∈[m/2,3m/2]. Integration of cos² over the running phase gives R(t)≥c t−C, so ρ=O(t^-2), H=O(t^-1), Hdot=O(t^-2), θddot=O(t^-1). The oscillatory integrals ∫ H sin(2θ) dt and ∫ H sin(4θ)dt have convergent tails O(t^-1): integrate e^(i jθ) by parts using bounded nonzero θdot, H'=O(t^-2) and H θddot=O(t^-2). To integrate Rdot more precisely, use the exact identity
```
cos 2θ = (sin 2θ)'/(2m) − (3H/(2m)) sin2θ cos2θ.
```
The second term has bounded convergent integral by the preceding estimate; the first has bounded primitive. The correction √(1−ρ/ρc)−1 is O(t^-2), integrable. Hence the true asymptotics are
```
R=A t/2+O(1),
ρ=1/(6πG t²)(1+O(t^-1)),
H=2/(3t)+O(t^-2),
θ=mt+θ∞+O(t^-1),
a=a∞ t^(2/3)(1+O(t^-1)).
```
The last derives by integrating H. The past contracting end has the same statement with T=−t and its own phase and a constant; it follows by time reversal of the actual homogeneous ODE. Thus the massive background is a genuine oscillatory matter-like tail, with controlled oscillatory errors, as needed for mode scattering.

## 2. Complete finite-interval canonical scalar and tensor propagation

The actual hybrid mode frequencies in conformal η are
```
v_k''+[k²+s_s]v_k=0,   μ_k''+[k²+s_t]μ_k=0,
s_t=−(4πG/3)a²(ρ−3P),
s_s=s_t+a²[V_,φφ+48πG V−48πG V²/ρ
                      +6 (H φdot/ρ) V_,φ].
```
These are exactly the cited hybrid mass formulas using a'=a²H and φ'=aφdot. Positive ρ and smooth background ensure both masses and their derivatives are smooth on all finite cosmic/conformal intervals, including H=0 at bounce and φdot=0 turning clock events. No division by H or φdot enters these canonical equations. Their fundamental matrices exist uniquely and have determinant 1 (true Wronskian symplectic condition), including intervals where a finite number of low mode frequencies squared may be negative. Since a remains finite positive on each finite t interval, the same is true in conformal time. The union of these intervals gives actual canonical propagation across the entire spacetime.

On a genuine three-torus with massless reference annihilation normalization for high k, the scalar and tensor all-mode finite-interval symplectic maps are Fock unitarily implementable. For any finite conformal segment [η0,η1] both real smooth masses s have bounded s,s' and finite integrals. Exact variation of constants in plane-wave α,β variables gives uniform α,β bounds for high k by Grönwall of ∫|s|/k; thus β=O(k^-1). The off-diagonal term has oscillatory exp(±2ikη); integrate it once by parts, including actual endpoints, using bounded s' and α'=O(|s|/k), obtaining O(k^-2); the diagonal β term is already O(k^-2). Therefore the actual β from fixed finite clock slices is O(k^-2), uniformly on compact time intervals. The torus sum ∑|β|² converges in three spatial dimensions (shell count O(k²) integrated, or direct lattice sum). The corresponding full finite-time Fock maps are strongly continuous, with implementers composable up to a scalar phase; choose phases consistently via the metaplectic/Cook construction. This is genuine finite-clock all-mode symplectic and unitary propagation for these actual effective equations, not an instantaneous Hamiltonian domain proof for the microscopic hybrid model.

Conformal time covers both full real ends, η∼±(3/a∞)|t|^(1/3), by the massive tail. Tensor mass s_t=O(|t|^-2/3)=O(|η|^-2) and is L¹ globally even with its oscillating pressure. For every fixed k>0 the exact ordinary Jost Volterra equations for μ_k converge at both ends (bounded oscillatory kernel ≤1/k times L¹ potential), so tensor positive plane-wave in and out modes and finite exact Bogoliubov coefficients exist on the full massive background. This conclusion is for each k, not yet a uniform all-line ultraviolet energy estimate, because rapid scalar-pressure oscillations may affect high-frequency derivative integrability. The important contrast follows for the actual scalar massive tail.

## 3. Actual effective scalar tail is a resonantly forced massive oscillator, not a free asymptotic wave

With the exact polar variables above, the source cross term satisfies
```
6(H φdot/ρ) V_,φ = 12 m H sinθ cosθ = 6 m H sin2θ.
```
The other potential terms 48πG(V−V²/ρ)=48πG ρ sin²θ cos²θ are O(t^-2), as is s_t/a². The original curvature/energy combination therefore leaves a resonant term of order 1/t, not a generic integrable perturbation. Pass to cosmic t and remove the original v friction by q=a^(1/2) v. The exact equation on the expanding tail is
```
qddot + [m²+k²/a² + 6m H sin2θ + O(t^-2)] q=0.
```
The friction correction −Hdot/2−H²/4 is itself O(t^-2). Substituting the true background estimates gives
```
qddot + [m²+(4m/t) sin(2mt+2θ∞)+ R_k(t)] q=0,
R_k(t)=O_k(t^-4/3)+O(t^-2) ∈ L¹([T,∞)).
```
This is the actual hybrid scalar effective equation, with the coefficient 4m determined by the exact source scalar cross term and massive LQC background; the perturbative mass V_,φφ=m² sets the matching resonance frequency. The tail remainder for fixed finite comoving k is smaller and absolutely integrable. Time reversal yields the same structure at the contracting end with its own phase. Neither high-k uniformity over an infinite time interval nor a pure massless approximation is used.

## 4. Exact asymptotic physical resonant powers and no ordinary massive in/out vacuum for these complete scalar tails

Let ψ=mt+θ∞ and write q=A(t) cosψ+B(t) sinψ with the standard variation-of-constants choice qdot=m(−A sinψ+B cosψ). The actual first-order amplitude equation is
```
Ydot = t^-1 M(t) Y + L_k(t)Y,
M(t)=4 sin2ψ [[sinψ cosψ, sin²ψ], [−cos²ψ, −cosψ sinψ]],
||L_k(t)||=O_k(t^-4/3)+O(t^-2).
```
Its constant period average is diag(1,−1): the diagonal uses avg(sin²ψ cos²ψ)=1/8, off-diagonals vanish. Write M=D+M̃ with bounded smooth periodic mean-zero M̃. Let B_0(t) be any bounded periodic primitive of M̃. Set Y=(I+B_0(t)/t)Z for sufficiently large t (invertible). Direct differentiation cancels the entire oscillatory 1/t part and yields
```
Zdot = (D/t+ L̃_k(t)) Z,
||L̃_k(t)||=O_k(t^-4/3)+O(t^-2).
```
Then r=log t gives dZ/dr=(D+E_k(r))Z with E_k(r)=O_k(e^-r/3)+O(e^-r). The elementary asymptotic linear-system theorem for two separated real exponents ±1 with integrable exponentially decaying perturbation yields independent normalized real solutions Z_+=(e^r)(e_1+o(1)), Z_-=e^-r(e_2+o(1)). For clarity this follows by choosing the unstable solution with its first-coordinate correction integrated from large r and second stable coordinate by the appropriate decaying Volterra kernel, and choosing the stable solution with first coordinate integrated backwards from infinity and its second relative correction similarly; on a sufficiently late half-line the exponentially small matrix remainder gives a contraction in the respective weighted norms. Their derivative asymptotics follow from the displayed system. Undo the transformations to obtain the **actual exact mode solutions** on either tail:
```
q_+(t)=t [cosψ+o(1)],   qdot_+(t)=−m t [sinψ+o(1)],
q_-(t)=t^-1 [sinψ+o(1)], qdot_-(t)=m t^-1 [cosψ+o(1)].
```
The Wronskian of the two actual real solutions is constant and tends to m; their complex normalization can therefore be fixed exactly. The respective canonical v=q/a^1/2 grows like t^(2/3) and decays like t^-4/3, with the displayed oscillations. This power conversion is a true tail effect of the massive scalar gravitational coupling, absent from the massless tensor or a naive free massive Minkowski-like asymptotic oscillator.

Every normalized complex Wronskian scalar mode has nonzero coefficient of the growing real solution: otherwise it would be a multiple of a single real decaying branch and have zero Wronskian with its conjugate. Its ordinary massive-oscillator adiabatic excitation number based on q,qdot consequently diverges like a positive constant times t²:
```
N_ad(t)=(|qdot|²+m²|q|²)/(2m)−1/2 ∼ m |A_+|² t²/2
```
for the coefficient A_+ of q_+, with the conventional unit Wronskian normalization. The conformal standard adiabatic frequency is asymptotic to ma; q=√a v with exact Wronskian conversion and H=O(t^-1) gives the same leading result. No choice of fixed normalized pure positive-frequency mode can approach a free massive adiabatic out wave with constant finite Bogoliubov coefficients along this complete oscillatory tail. Choosing arbitrary normalization of the growing and decaying basis as a new resonant polarization is possible but would be a different asymptotic prescription, not the standard massive adiabatic vacuum.

Nonetheless the real asymptotic pairs q_± with their exact Wronskians on left and right produce a well-defined finite two-ended **real transfer matrix** through the actual entire effective scalar equation: continue each independent left solution through the finite bounce and express in the right independent basis. Conservation of the exact canonical Wronskian fixes determinant up to the opposite time orientation, and gives an exact unique physical transfer with growing/decaying asymptotic coefficients. Finite-time scalar Fock unitarity from §2 is intact. What fails is interpreting the complete massive scalar tail as an ordinary stationary adiabatic in/out oscillator; one must instead specify finite-time vacuum data or a physically selected resonant asymptotic polarization. At φdot turning events the naive curvature expression v/z can be singular because z=a φdot/H vanishes; the source canonical v propagation itself remains smooth. No assertion about reconstruction of all metric observables at those turns beyond the canonical source equations is made.

## Scope

These results concern the original effective hybrid scalar/tensor wave equations on the true *massive* homogeneous LQC bounce over both complete cosmological ends: full finite-interval all-mode Fock propagation and exact real scalar asymptotic transfer versus genuine tensor Jost waves. The massive oscillatory scalar resonance and its precise powers arise from the actual hybrid cross-term, not from a hypothetical modified dispersion, and explain why massless in/out intuition cannot be extended to asymptotically late oscillating massive scalar waves. The analysis does not challenge finite-bounce adiabatic or NO-AHD initial choices, compute an inflationary power spectrum, or assert microscopic coupled backreaction. Uniform high-mode analysis for a chosen resonant full-tail scalar polarization is a separate question; the standard massive free adiabatic out polarization is not available here.

Lean boundary: HybridMassiveScalarGlobalResonance.lean checks the exact polar cross-term normalization, actual energy/pressure algebra, friction removal and Wronskian same-real-branch degeneracy. Background averaging, true all-mode finite-time Bogoliubov bounds, resonant asymptotic modes and physical global real transfer are analytic proofs.
