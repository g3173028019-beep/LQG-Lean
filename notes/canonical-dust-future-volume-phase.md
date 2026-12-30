[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual cosmological response at future physical time: a renormalized spacetime-volume phase from the two neighboring original positive graph Hamiltonians

On the general nonuniform positive-Λ Gaussian future-complete class, a true source derivative of the original local scalar clock measures the spacetime volume swept by the material proper-time slices. Its divergent large-time terms (including a precisely determined secular material-mass term) can be separated by ACTUAL final total-volume, intrinsic-curvature and conserved-mass probes. The remaining finite real functional has a genuine relative quantum phase realization from the original positive parameter-family HLL unitaries, after evolution across the controlled increasing physical age. Unlike an absolute WKB action phase, its source displacement is of order h and the measured phase does not require dividing an uncontrolled classical graph error by h. This is a controlled theoretical comparison between neighboring cosmological couplings, not a suggestion that the fundamental cosmological constant itself is a laboratory control.

## Exact nonuniform future volume coefficients

Use the true Einstein–Gaussian solution and next-order expansion of canonical-dust-future-tidal-boundary.md, h_Λ=√(Λ/3), a(t)=exp(h_Λ t), b=a^-1, g=8πG. Let `V(t)=∫√q` be the physical total slice volume and `mathcal R(t)=∫√q R^(3)(q)` the physical intrinsic curvature integral on the marked compact torus. The conserved ordinary positive mass is M=∫√q E. From
    γ=γ∞−b² γ∞ S₂/h_Λ−2 b³ γ∞ S₃/(3h_Λ)+O(b⁴),
    tr S₂=−R(γ∞)/(4h_Λ),        tr S₃=g m∞/(2h_Λ√detγ∞),
the actual determinant expansion is
    √γ = √γ∞[1+b² R(γ∞)/(8h_Λ²)
                      − b³ g m∞/(6h_Λ²√γ∞)+O(b⁴)].
Both trace coefficients follow independently from the genuine scalar constraint, and no matter term is suppressed by declaring a pure vacuum asymptotic geometry. Integrating gives the physical expansion
    V(t)=a³ V∞ + a R∞/(8h_Λ²) − gM/(6h_Λ²) + O(a^-1),
    mathcal R(t)=a R∞+O(a^-1),
where V∞=∫√γ∞ and R∞=∫√γ∞ R(γ∞). Note that M=∫m∞ exactly because its conserved material flux is a divergence. The inhomogeneous initial geometry and evolved future metric need not be spatially constant. The spacetime volume of the marked material slab is precisely ∫₀ᵀ V dt in Gaussian synchronous proper time.

Define the finite-time geometric combination
    W(T)=∫₀ᵀ V(t)dt − V(T)/(3h_Λ)
                  − mathcal R(T)/(12h_Λ³) + gMT/(6h_Λ²).
The first subtraction removes the complete cubic expansion, including one third of its a-linear term; the intrinsic curvature subtraction removes precisely the remaining two thirds. The last term removes the genuine secular deficit from the actual conserved matter mass. These subtractions use final-time physical metric/curvature readouts and known mass, not an assumed exact homogeneous scale factor. The above expansion already implies a finite limit W∞ with O(a^-1) tail.

A direct dynamical verification is useful. Let Q_S(t)=∫√q [tr(S²)−(tr S)²], of order a^-1. Normal volume velocity is V̇=3h_Λ V+∫√q tr S. The full scalar Einstein constraint gives
    4h_Λ∫√q tr S + mathcal R = 2gM + Q_S .
Thus the derivative of the actual normalized response satisfies
    Ẇ=[h_Λ mathcal R−dot{mathcal R}−h_Λ Q_S]/(12h_Λ³)
       =−a partial_t(∫√γ R(γ))/(12h_Λ³)−Q_S/(12h_Λ²).
Since γ̇=O(a^-2) with its spatial derivatives, both terms are integrable O(a^-1) over all future proper ages. This independent proof uses the actual Einstein scalar constraint, not the cancellation of a few guessed asymptotic powers. There is no assumption that the spatial curvature sign, mean shear or anisotropic stress has a universal sign.

As a check on normalization, on the ordinary homogeneous Λ/dust FLRW solution write V=A a³−2C+D a^-3, C=gM/(12h_Λ²), A,D the positive homogeneous integration constants. Then mathcal R=0 and the closed-form W(T) tends to (−A+2C+D)/(3h_Λ), with the explicit remainder −2D a^-3/(3h_Λ). This verifies both the sign of the finite matter term and the precise coefficient of the endpoint total volume. Different finite arithmetic choices of counterterm convention would shift W∞ by a known boundary constant; the stated convention defines the observable here.

## Real positive-operator source phase, at one actual increasing graph epoch

In the original HLL scalar C_v the cosmological coefficient enters as +λ V_v, λ=2Λ/κ=Λ/g. On the ordinary physical Gaussian positive branch h_v's principal symbol is −C_v; the derivative of the FULL positive lattice Hamiltonian with respect to λ is therefore −Σ V_v, without derivative of a changed clock sign. The quantum Ĥ_μ,λ remains the true original local nonpolynomial positive-root form sum, with its Euclidean, Lorentzian and cosmological words, not an asserted operator-linear dependence on λ. Compare its genuine neighboring source-family evolution on a fixed mesh using Planck parameter `epsilon`, distinct from h_Λ:
    Echo(μ,epsilon,T) = U_(λ)(T)^* U_(λ+epsilon s)(T) ,
with real s fixed. As in canonical-dust-four-volume-echo.md, the true local-root regular symbol plus the Duhamel interaction-picture comparison on the finite compact ordinary history give
    Echo ψ = exp[i s∫₀ᵀ V_μ(t)dt] ψ + o(1)
as epsilon→0 at this fixed mesh and finite T. The source displacement is exactly order epsilon, so its principal relative phase is order one. Nearby parameter orbits are within the regular scalar-sign and volume margins for small enough epsilon; neither cusp continuation nor differentiability of an unbounded root on arbitrary states is used.

Let Vhat_T be the actual total AL volume meter at epoch T in the Heisenberg picture of the ORIGINAL λ evolution, with spectral phase (or bounded regular chart calibration if preferred). Let Rhat_T be the calibrated physical intrinsic curvature integral similarly transported; use the actual flux metric and centered curvature stencil, not a time derivative of the scalar constraint. The original total mass spectral phase uses the SAME Ĥ_μ,λ, which is conserved under its own evolution. Define the product response with three specified endpoint phase meters,
    U_phase = exp[i s gT Ĥ_μ,λ/(6h_Λ²)]
              exp[−i s Rhat_T/(12h_Λ³)]
              exp[−i s Vhat_T/(3h_Λ)] Echo .
At fixed μ,T, each listed phase on the actual regular input has norm difference o(1) from the scalar corresponding to its true principal reading, by geometric/energy packet concentration on the unmodified physical trajectory. The energy exponential is a genuine bounded unitary spectral function of the unbounded conserved positive operator. Their order does not affect the leading scalar limit; we never apply an unbounded meter to the small error from a previous phase. This yields
    U_phase ψ = exp[i s W_μ(T)] ψ + o(1),
where W_μ is the finite graph analogue using the true physical energy, integrated original principal volume and actual final calibrated geometry. The procedure compares a reference arm to the genuine neighboring-source experiment with specified geometric phase readouts. It is an in-principle phase measurement, not the observation of a global phase of an isolated state and not an actual change to the cosmological parameter during an unmodified cosmological history.

Now take the established ordinary graph refining histories of general smooth nonuniform Einstein–Gaussian data with exact Gauss lift. Each actual T_μ=c log(1/μ) is finite and the entire path remains regular under the true positive root. The increasing-time normalized field/physical derivative comparison gives actual volume and curvature stencils with errors controlled at the physical growing scale: absolute volume/curvature contributions are at most constants times a³ times the normalized error. Its integral and endpoint error tend to zero by μ exp((K+4h_Λ)T_μ)→0. The original initial mass total converges with the smooth sampling order, hence its error times T_μ also vanishes. Accordingly
    W_μ(T_μ) → W∞ .
At each fixed mesh choose one sufficiently small epsilon for the genuine four-part pulse/propagation comparison at this finite epoch; use the actual original source root at that value. Taking the diagonal gives norm-convergent relative phase exp(i s W∞) on the stated semiclassical input. Here no division of the remaining classical W_μ−W∞ by epsilon is needed, because the source shift was fixed proportionally to epsilon. This distinction is important compared with the previous (classical) principal action limit. No quantum fixed-Planck cosmological trajectory or general unbounded operator source derivative is inferred.

The construction applies to the genuine nonlinear three-dimensional positive-density small analytic histories, including the exact prescribed future tensor-mode families with uniform ordinary material mass. Their actual volume, intrinsic curvature and shear evolution may all enter this finite geometric response; matching just the leading de Sitter scale and total rest density does not supply the intermediate-history integral. The formula also explicitly distinguishes an absolute spacetime four-volume from its chosen geometrically subtracted finite response on a growing positive-Λ universe. This is a physical phase diagnostic of the original parameter-family Hamiltonian with endpoint geometric observables, not a rule for choosing a new cosmological constant.

**Verification scope:** stock Lean checks the full mass/curvature volume coefficients, exact differentiated scalar-constraint subtraction, strictly homogeneous independent volume integral and endpoint phase error budget. Einstein asymptotics and source derivative, original positive-root microlocal family comparison, finite-epoch measurements and controlled increasing-time refinement are the explicitly analytic argument above.
