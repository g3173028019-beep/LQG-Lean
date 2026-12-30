[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Physical 3+1 Kasner matter Fock dynamics: directional canonical scaling is necessary

The recent genuine full-graph AL/polymer matter propagation froze the spatial geometry. A true time-dependent anisotropic vacuum Kasner background has another physically important issue, not present in the 1+1 polarized Gowdy example: a single local time-dependent field scaling cannot in general make the natural initial-vacuum Fock dynamics unitary. An actual direction-dependent canonical scale plus optical time yields a unitarily implementable free dynamics, and the same result is recovered from the full physical cubic lattice discretization as the cutoff is removed. This is the actual linear scalar benchmark on a real time-dependent GR background, independent of whether a graph quantum Hamiltonian can supply that background.

## Exact physical scalar mode equation and canonical time transforms

Use the real vacuum Kasner spacetime on a three-torus
 ds²=−dt²+Σ_i a_i(t)²(dx^i)²,    a_i=t^(p_i),
 Σ p_i=Σ p_i²=1, on a compact time interval away from t=0. For generic anisotropic p_i (not all equal), volume V=t up to a constant. For a massive minimally coupled real scalar, each nonzero Fourier mode satisfies
 φ̈+(1/t)φ̇+[Σ k_i² t^(−2p_i)+m²]φ=0,
with actual canonical momentum π=t φ̇. Set χ=√t φ and p_χ=χ̇ (canonical shift from π/√t by χ/(2t)); the usual total derivative gives
     χ̈+[r² c_n(t)² + U(t)]χ=0,
     r=|k|, n=k/r, c_n(t)=sqrt(Σ n_i² t^(−2p_i)), U=m²+1/(4t²).
The potential 1/(4t²) is physical and must not be dropped as an artificial field mass.

The speed c_n depends on propagation direction. Introduce τ_n(t)=∫_(t₀)^t c_n(s) ds and y=√c_n χ, p_y=dy/dτ_n. At each fixed coordinate time the transformation
  y=√c χ,   p_y=c^(−1/2) p_χ + c'/(2 c^(3/2)) χ
is exactly canonical (the shear and scaling determinant are checked in Lean). Inserting χ=c^(−1/2)y into the actual oscillator equation cancels the first derivative term, giving
       y_(ττ)+[r²+W_n(t)]y=0,
 W_n=U/c²+3(c')²/(4c⁴)−c''/(2c³).
The finite coefficient cancellation is also Lean-checked. On the compact positive-time interval all c_n are bounded away from zero, and W_n plus its τ derivative are uniformly bounded over the entire unit sphere n. The change of time is mode-dependent; this describes a canonical evolution from the same family of coordinate Cauchy slices, not different physical spacetime foliations for the modes. The resulting field scaling is nonlocal in space (Fourier multiplier), which is important below.

## Actual ultraviolet Shale condition

Choose the massless r oscillator complex structure in (y,p_y) at the reference time. In the interaction picture e^(±irτ), its first-order Bogoliubov system has smooth diagonal and pair terms of size O(1/r). Gronwall bounds α,β uniformly. For the offdiagonal coefficient, absorb the diagonal phase and integrate once by parts the oscillatory pair integral with e^(−2irτ). Boundary terms are O(1/r²), and the derivative of W_n times its slowly varying amplitude gives the same O(1/r²), since W'_n uniformly bounded and the interaction α,β derivatives are O(1/r). Thus |β_k(t)|≤C/r² on the entire compact time interval, uniformly in direction. The sum over k∈Z³ nonzero converges (∑ |k|⁻⁴ finite in dimension three). Hence free scalar dynamics in these directionally scaled canonical variables is unitarily implementable on one Fock Hilbert space by the usual bosonic Hilbert–Schmidt condition. The omitted homogeneous mode is a separate finite oscillator.

Conversely consider **any common local time-dependent multiplicative rescaling** χ̃=s(t)χ with conjugate momentum p̃=s(t)^(-1)p_χ+g(t)χ, finite smooth shear g. Choose its natural fixed initial adiabatic complex structure at t₀, with mode frequency r c_n(t₀)/s(t₀)² and the corresponding initial shear; all initial perturbations Hilbert–Schmidt-equivalent to this reference give the same implementability result. At time t express the exact evolution in the (y,p_y) variables above. Its leading high-frequency dynamics is a rotation, β_y=O(r⁻²). Relative to the fixed initial reference in (χ̃,p̃), the final leading real squeeze has ratio
       R_n(t)= [s(t)/s(t₀)] sqrt[c_n(t₀)/c_n(t)] .
Momentum shear contributes only O(1/r) to the normalized creation mixing. Thus at any fixed t,
  β̃_k(t)= (R_n−R_n⁻¹)e^(i r τ_n(t))/2 + O(r⁻¹)
uniformly in directions (irrelevant phase convention may conjugate this formula). If R_n≠1 on an open direction cone, infinitely many lattice momenta there have |β̃| bounded below, so the Shale sum diverges. To avoid it s(t)²/s(t₀)² must equal c_n(t)/c_n(t₀) for every direction. On coordinate axes those ratios are (t/t₀)^(−p_i); for anisotropic p_i and any t≠t₀ at least two differ, making the common scalar scale impossible (the underlying ratio identity is finite algebra in Lean). Thus no such local scale/shear with an initial adiabatic Fock reference yields unitary dynamics at a nonreference slice. This is a statement about the specified natural reference equivalence class, not a uniqueness theorem for arbitrary non-quasifree representations.

The obstruction is anisotropy itself. It is not fixed by the successful areal √t-only rescaling familiar in one-dimensional polarized Gowdy, nor by choosing a different constant mass parameter.

## Actual full 3D cubic regulator and its physical Fock limit

Now discretize the scalar spatial gradients by the same positive nearest-neighbor proper-metric link coefficients as the globally coupled AL matter construction, evaluated on the genuine time-dependent Kasner Cauchy data. (This is the prescribed real classical background benchmark; no graph quantum constraint is assumed to drive it.) At each h the mode frequency has r_h=|hat k|, hat k_i=2 sin(k_i h/2)/h, n_h=hat k/r_h and ω_h=r_h c_(n_h). The same physical time-dependent volume factor t gives precisely the same χ and directional Liouville transforms with (r_h,n_h). On the principal Brillouin band r_h≥(2/π)|k|, uniformly including high frequencies. Thus the uniform β_h bound C/r_h²≤C'|k|⁻² is square-summable in three dimensions; at each fixed k, r_h→r,n_h→n and the explicit time-dependent ODE gives convergence of α_h,β_h. Extend omitted modes by identity in the continuum oscillator basis. Dominated convergence gives Hilbert–Schmidt convergence of pair operators and strong convergence of the one-particle diagonal parts, uniformly on compact positive-time intervals (entrywise ODE convergence uniform there and common summable majorant). The corresponding Fock implementers converge strongly up to consistent vacuum phases: finite-mode squeezed vacua converge, high-frequency tail excitation weights bounded by Σ_(|k|>K)|β_h|² uniformly, and Fock Weyl/finite-particle vectors complete the argument.

Therefore the actual full three-dimensional nearest-neighbor scalar spatial regulator recovers a physically unitary anisotropic time-dependent Kasner Fock dynamics in the directional canonical variables. In the natural local-scaling variables it instead has a genuine obstruction in the infinite-mode limit, even though every fixed finite lattice is unitary. This distinction matters when choosing a vacuum/reference field before attempting the nonlinear coupled LQG constraint. The polymer-scalar matter step and quantum AL geometry errors in the preceding frozen metric result are not yet propagated over this full prescribed time-dependent background; the present result supplies the independent physical Fock target and its exact geometry-dependent mode scaling.

**Grade:** finite canonical determinant/shear, Liouville derivative cancellation and common-scale ratio identity in Lean. Actual scalar action, uniform oscillatory estimates, anisotropic nonimplementability and time-dependent full-grid Fock limit analytical.
