[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The actual all-mode Taub Weyl propagator has an instantaneous-sea obstruction and a real-holonomy repair

The two protected crossing modes on compact vacuum Taub do not by themselves justify using an arbitrary full instantaneous Fock vacuum. In fact the **true curved-spacetime propagator** takes the instantaneous vacuum at a regular squashing turnaround outside the final instantaneous Fock representation. The positive pair number grows linearly with an explicit coefficient. This is not fundamental nonunitarity: one sign-sensitive shear reading from the real canonical connection gives a first adiabatic polarization with finite particle number; a second matched endpoint correction yields finite subtracted excitation energy. The finite ±2 geometric crossings survive.

## Exact Hamiltonian and endpoints

Use the compact S³ vacuum and orientation and the ordinary geometric Weyl operator of the companion Taub spectral-flow note; the spectrum and group-theoretic decomposition are given in [Bakas–Lüst, Appendix D](https://arxiv.org/pdf/1103.5693). Write dη=dτ/a=dt/(a√U) for angular conformal time; a²=t²+ℓ², δ=c/a. In every paired Peter–Weyl block put L=p+q≥2, u=(p−q)/L, p=1,…,L−1; the spectator multiplicity of *each block* is L. In the fixed half-density Hilbert space the actual 2×2 time generator is, after a common scalar phase,

    H_{L,u}(η)=(L/2)[ √(1−u²) σ_x+(u/δ) σ_z ].
    D=√(1−u²+u²/δ²),  sinθ=√(1−u²)/D,  cosθ=u/(δD).

One gets the matrix directly from the raising/lowering coefficient √(pq) and magnetic coefficient (p−q)/(2δ); the omitted scalar is δ/4. The positive gap for large L is LD in angular time and LD/a in proper time. The unpaired positive eigenvalues have no mixing. All estimates below are on a compact smooth time interval away from Taub horizons. D is bounded above and below uniformly in u, all time derivatives entering below are bounded uniformly; the finitely many low-L ambiguities of assigning energy signs can be left as in the exact finite crossing construction.

Set μ=m/ℓ=6, x=t/ℓ. Choose the initial slice x_* at the maximum δ between the two crossings. It is the zero of 6−3x−18x²+x³ between 1/2 and 1; δ(x_*)>4, and δ′(η_*)=0. Take the final slice x=1. Here δ²=12 and its **angular-time** derivative equals exactly −7: for this Taub family

    dδ/dη = 2(μ−3x−3μ x²+x³)/(1+x²)².

The segment stays within an exactly Ricci-flat, regular globally hyperbolic spacetime. Its finite low Weyl spectral flow is −2, but the following UV test involves all asymmetric p≠q blocks.

## A uniform estimate proves genuine loss of Fock implementability for instantaneous cuts

Rotate the spin basis about y through θ so its z axis tracks the true eigendirection. In that moving frame the generator is (LD σ_z−θ′ σ_y)/2 and

    θ′=u√(1−u²) δ′ /(δ²D²).

A second rotation, about x through α=atan(θ′/(LD)), diagonalizes this effective matrix pointwise. The new gap is g₁=√[(LD)²+θ′²], and the new off-diagonal coefficient is −α′σ_x/2. It is O(1/L) with its time derivatives, uniformly in u (including u→±1). The transition across this second frame is O(L⁻²): in the diagonal interaction picture integrate once by parts against exp(i∫g₁), using g₁≥cL and |g₁′|≤CL. The exact amplitudes have norm ≤1 and derivatives bounded by the off-diagonal coefficient, so their derivatives do not invalidate the estimate. At the chosen initial turnaround α_* vanishes identically. At the final slice the mismatch with the *instantaneous*, rather than corrected, frame has modulus |sin(α_f/2)|+O(L⁻²). Thus, independently of oscillatory endpoint phases,

    |β_{L,u}|² = C_f(u)/L²+O(L⁻³),
    C_f(u) = (δ′_f)² u²(1−u²) / (4δ_f⁴ D_f(u)⁶).

This is uniform and strictly positive on any fixed subinterval in 0<|u|<1. Here δ_f⁴=144 and (δ′_f)²=49. Count pairs, i.e. positive final occupations, rather than double-counting particles and holes. Angular-spin cutoff L≤Λ gives

    N_pair(Λ) = [Λ/2] ∫_{−1}¹ C_f(u)du + O(log(2+Λ)),
    E_inst(Λ) = [Λ²/(4a_f)] ∫_{−1}¹ D_f(u) C_f(u)du + O(Λ).

Indeed the u grid has spacing 2/L and each u has multiplicity L. Its coefficient is smooth, so the per-shell Riemann error is O(1/L) for number. A pair's final positive-plus-hole energy is the gap LD_f/a_f; the scalar phase cancels in that energy. The angular cutoff is explicitly not a fixed proper-frequency cutoff. By the fermionic Hilbert–Schmidt criterion the propagated initial polarization fails to be normal in the final instantaneous representation. This is stronger than just comparing two frozen spatial Dirac operators: it uses the true time propagation from a start where the leading mismatch is exactly zero. It does **not** mean a physical infinite energy burst independent of vacuum choice.

## Positive kinematic and Fock repair driven by the measured gravitational shear

Use the negative direction of the secondary frame as the first improved polarization, only for the high modes needing asymptotics. In fixed axes its unit vector is the normalization of d̂−(d̂×d̂′)/(LD). Taking this prescription at both endpoints gives β¹=O(L⁻²), so Σ_L O(L²)L⁻⁴<∞: genuine unitary equivalence at the fermionic Fock level. At the chosen initial turnaround it matches the unmodified instantaneous state. The same improvement works between arbitrary two smooth slices when chosen at both ends; it is not a claim for the unmodified vacuum at an arbitrary initial slice.

For finite chosen excitation-energy weight, diagonalize once more: after rotation about x the generator is (g₁σ_z−α′σ_x)/2. Rotate about y by atan(−α′/g₁)=O(L⁻²). Its time derivative and the required subsequent derivative are O(L⁻²); the same exact interaction-picture integration by parts gives β²=O(L⁻³) between **second-order matched endpoints**. Therefore Σ_L O(L²)L·L⁻⁶<∞ for the energy-subtracted mode count using comparable physical gaps. This is not a general covariant renormalization of stress tensors, nor a proof of the full Hadamard condition at finite order. See [Hollands on Dirac adiabatic states](https://arxiv.org/abs/gr-qc/9906076) and [adiabatic/Fock states in isotropic hybrid cosmology](https://doi.org/10.1103/PhysRevD.100.125003) for context; the anisotropic Taub coefficients above were derived blockwise. Since θ′ vanishes identically for p=q, these corrections do not remove or fake the genuine finite protected crossing.

Crucially the first repair uses more than the electric metric: δ′=dc/dτ−δ da/dτ is the signed shear combination. For left-invariant coframe [X₁,X₂]=X₃ the spatial torsion-free spin coefficients are Γ₁=Γ₂=δ/2 and Γ₃=1−δ²/2, fixed by Cartan's first equation. The actual real holonomy coefficients in the measured triad frame are A₁=Γ₁+γ da/dτ and A₃=Γ₃+γ dc/dτ. Thus

    γδ′ = A₃−δ A₁−1+δ².

The two A_i are obtainable from the signed group generator of holonomies along their two marked invariant arcs; suffices to lift a short-arc interval, or use two incommensurate lengths against the same oriented electric axes. δ and a had the finite area and volume measurement in the companion solution. Reversing the extrinsic time derivatives gives another true vacuum datum at the same intrinsic geometry. It reverses the required adiabatic tilt, and the two preferred projectors now differ by order 1/L on O(L²) states in each high shell. No instantaneous polarization using **only this intrinsic metric** can be Hilbert–Schmidt close to both at a slice of nonzero shear. The real connection carries precisely the new datum needed for this explicit first-order repair.

KSTaubFockTransport checks the actual all-p,q gap identity, moving-frame axis and diagonalization algebra, intrinsic/extrinsic shear conversion, Taub derivative and exact endpoint. Uniform estimates, asymptotic coefficients, spectral criterion and hypotheses are analytical. This is a test fermion on a real vacuum solution, not a construction of the full coupled quantum constraint.
