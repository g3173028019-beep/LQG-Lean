[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual late massive hybrid scalar perturbation readout: regular cycle curvature, nondecaying physical quadrature, and the precise linear-amplitude cost

The exact original effective massive hybrid scalar canonical mode equation has true asymptotic q=√a v in cosmic time, with real independent normalized solutions q_+~t cosψ, q_-~t^-1 sinψ and derivatives qdot_+~−mt sinψ, qdot_-~m t^-1 cosψ, ψ=mt+θ∞, on the expanding massive tail. This was proved by the genuine source gravitational resonance coefficient and separated-exponent ODE, not a free massive oscillator approximation (hybrid-massive-scalar-global-resonance.md). Here extract precise physical field and curvature readouts of the original scalar perturbation, using the true canonical symplectic normalization. In particular comoving curvature at the recurring matter-clock zeros is not assumed finite. A regular weighted relational reading and its positive state limit can nonetheless be constructed directly.

## 1. Exact canonical coefficients and true spatially-flat gauge field

At a fixed nonzero real Fourier harmonic of the actual compact scalar model, use the actual hybrid Mukhanov field v and Q=v/a, its gauge-invariant spatially flat matter perturbation. Write q=√a v=a^(3/2) Q in cosmic time. The transformation of Wronskians is exact:
```
W_t(√a v1,√a v2)=W_η(v1,v2)
```
because dη/dt=1/a and the differentiated common scale term cancels. The actual q equation has no first derivative and q_± satisfy W_t(q_+,q_-)=m from the true tail asymptotic. Choose the growing solution with the previously normalized leading t cosψ coefficient; adding a multiple of the decaying solution does not change that coefficient.

Every actual mode, classical or quantum, has exact time-independent canonical coefficient pair
```
q(t)=q_+(t) A+q_-(t) B,
A=[q qdot_-−qdot q_-]/m,
B=[q_+ qdot−qdot_+ q]/m.
```
The incoming physical data determine these by the genuine complete mode transfer, without selecting a future free vacuum. Given standard real mode canonical normalization [q,qdot]=i, the actual coefficients satisfy [A,B]=i/m (the different choice q_+→q_++c q_- shifts B by −cA and leaves A unchanged). Thus the growing quadrature A is a well-defined Hermitian physical linear detector after mode evolution. The two coefficients carry the full canonical data; the late growing amplitude alone is not a complete phase-space description.

Now exploit the actual massive background a=a∞ t^(2/3)(1+O(t^-1)), H=2/(3t)+O(t^-2). Since Q=q/a^(3/2), differentiation yields the exact expression Qdot=a^-3/2[qdot−(3/2)Hq]. The previously proved mode tails consequently give
```
Q_+(t)=a∞^-3/2 [cosψ+o(1)],
Qdot_+(t)=−m a∞^-3/2 [sinψ+o(1)],
Q_-(t)=a∞^-3/2 t^-2 [sinψ+o(1)],
Qdot_-(t)=m a∞^-3/2 t^-2 [cosψ+o(1)].
```
In particular the actual gauge-invariant flat matter perturbation has a nondecaying oscillatory quadrature, not an unbounded absolute field and not a decaying free massive perturbation. The background itself decays in amplitude like t^-1. This separates the physical growing/decaying field readout from the original canonical q's growing power.

## 2. Regular cycle-averaged curvature reading at recurring genuine matter turns

For u=φdot≠0 the usual scalar readout is R(t)=H Q/u, with the comoving matter-clock gauge invariant computed from the hybrid canonical variable. The true massive background has repeated u=0. Rather than discard such slices or divide through them, define the exact weighted scalar readout over one late oscillation, P=2π/m,
```
R_cycle(T)= [∫_T^(T+P) H(t) u(t) Q(t) dt] / [∫_T^(T+P) u(t)² dt].
```
The integrand is the true regular finite-time perturbation variable times known smooth background. Away from matter turns this is precisely the u²-weighted curvature average. The denominator is strictly positive in every period because a genuine massive background cannot have u≡0 on an interval. No new perturbation/evolution equation is supplied by this reading.

Write D=(3πG)^-1/2. The true massive tail estimates give u(t)=D t^-1[cosψ+O(t^-1)], H=2/(3t)+O(t^-2). On every fixed-length period the remainders above tend uniformly to zero as T→∞. For real fixed A,B one obtains
```
∫ H u Q dt = (2 D a∞^-3/2 /3T²)(P/2) A+o(T^-2),
∫ u² dt = (D²/T²)(P/2)+O(T^-3).
```
Thus the exact nonsingular cycle reading has limit
```
R_cycle(T) → √(4πG/3) a∞^-3/2 A .
```
The true conjugate decaying quadrature contributes zero to this limiting reading. Independently a phase-locked physical field detector (2/P)∫ Q(t) cosψ dt tends to a∞^-3/2 A. No pointwise extension of the singular comoving coordinate at u=0 is asserted. The physical cycle readout is regular for all T and preserves the true canonical growing amplitude.

These are also exact limits of quantum linear observables in the finite mode: both detectors are real linear combinations of the fixed self-adjoint oscillator quadratures A,B, with deterministic coefficients converging to those displayed. In the regular Schrödinger representation their Weyl exponentials therefore converge strongly to the indicated limiting Weyl exponential by strong continuity of the finite-mode Weyl representation. In particular the limit's distribution in every normal state is the distribution of the indicated multiple of A (weak convergence of probability laws follows from characteristic functions). This gives a well-defined positive physical field/curvature observable from true resonant massive scalar evolution, without assuming a stationary adiabatic future vacuum. The ordinary complete finite torus finite-time Fock dynamics proved earlier includes these finite-mode measurements.

## 3. Exact positive late linear-amplitude diagnostic

For a fixed real harmonic normalized with ∫_torus Y_k² d³x=1 and comoving volume V0, consider the positive quadratic amplitude diagnostic for the regular invariant physical field,
```
D_k(t) = [Qdot(t)²+(m²+k²/a²)Q(t)²]/(2 V0).
```
Both summands are positive self-adjoint quadratic forms. This is a per-mode scalar-field-amplitude and time-derivative diagnostic, *not* an identification of the full second-order gauge-invariant perturbation stress tensor or of a self-consistent modified Friedmann equation. Its asymptotic value is nonetheless fixed rigorously by the actual linear scalar mode: the leading sine and cosine squares sum to one and the physical momentum k/a→0. For any normal mode state with finite second moments of A,B,
```
⟨D_k(t)⟩ → m²/(2 V0 a∞³) ⟨A²⟩ > 0.
```
The cross and decaying terms vanish because their deterministic coefficients vanish and finite mixed moments are bounded by Cauchy–Schwarz. Strict positivity follows from the true canonical uncertainty of A,B or the absence of a normal zero-eigenvalue state of the nontrivial oscillator quadrature A. Arbitrarily strong but finite preparation squeezing can reduce this positive constant, but cannot make it vanish with finite conjugate second moment in a normalized state.

The original homogeneous massive background has ρ(t)=1/(6πG t²)(1+O(t^-1)). Consequently for every such state of any one actual nonzero real harmonic the ratio of this honest positive linear-field amplitude diagnostic to the true background density obeys
```
⟨D_k(t)⟩/ρ(t) ~ [3πG m²/(V0 a∞³)] ⟨A²⟩ t² .
```
This is the original resonant tail's precise amplitude cost, not just an adiabatic number in a singular clock chart. In particular a fixed normalized finite-mode state with this standard retained diagnostic cannot keep that ratio uniformly perturbatively small forever on the unaltered massive background. It does not by itself determine the sign or magnitude of the complete gravitational backreaction: that would require the full second-order constraints and renormalized physical stress observables, which are not asserted here.

## Scope

The regular actual hybrid scalar Q=v/a, cycle-curvature reading, and canonical quadrature limit are defined on the true original linear effective massive background, including the infinite sequence of matter turns. This provides a physically regular late readout even though the ordinary free massive adiabatic out vacuum fails. It does not choose a unique resonant Fock polarization over all modes, nor establish full nonlinear backreaction. Lean verifies exact canonical inversion/Wronskian, positive quadrature algebra and cycle-normalization coefficients; the physical observable and state convergence follow from the already derived true mode/background asymptotics as proved above.
