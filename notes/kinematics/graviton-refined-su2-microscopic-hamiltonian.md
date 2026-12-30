[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A positive-energy microscopic Hamiltonian reconstructed from all refined SU(2) transport probes

This answers the positive side of graviton-wilson-microscopic-physical-time.md: beyond a single computable loop, what degrees of freedom and Hamiltonian do actual critically scaled graph transports see if we resolve the physical time? Work with the same true TT vacuum, smooth profiles g_ε=λ ε^(3/2), λ>0, and times t=cε. A background A₀ can be stripped in a known interaction picture; use the flat zero connection here. This is a scaling representation of selected **kinematic non-Abelian probes of free GR**, not an interacting LQG Hamiltonian.

## Any finite SU(2) graph function has a joint free-energy and graviton-number law

On primitive edges e of a finite graph form the real noise Hilbert space K=⊕_e L²([0,ℓ_e],R³;ds). Whiten the actual Lie-algebra Brownian drivers by D_e(s)^(−1/2), D=d(I+t tᵀ)>0. Let Z be ordinary real isonormal noise on K and U(Z) the genuinely ordered group transports (including subdivisions and coincident-edge rules). For bounded continuous functions f,g on the tested finite group graph, put F=f(U(Z)), G=g(U(Z)); let P_m denote **actual homogeneous Wiener chaoses** of Z. Write f_ε for the multiplication observable of the original finite-width transports and N,H for the original normal-ordered TT graviton number and positive Hamiltonian. Then, for 0≤z≤1, c∈R,
    
    lim 〈f_ε Ω, z^N e^(−ic εH) g_ε Ω〉
         = Σ_{m≥0} [z ψ(c)]^m 〈P_m F, P_m G〉 ,
    ψ(c)=∫₀∞ e^(−icr)ν(dr),       ν(dr)=4r²exp(−r²)dr/√π.

Here g_ε inside this matrix element denotes the observable for the graph function g, not the bare coupling. In particular for f=g the unnormalized physical joint probability converges to
    
    Pr(N=m, εH∈dE) = ‖P_mF‖² ν^{*m}(dE),    ν^{*0}=δ₀ .
    
Thus conditional on any occupied m, the total scaled energy has a sum of m copies of the same positive radial spectrum; the *occupancy weights* remember the complete non-Abelian graph and preparation. This formula is a number-resolved energy **measurement**, not a claim that colored graph increments are the original independent plane-wave gravitons.

**Derivation.** For matrix coefficients use the previously bounded Wick–Dyson expansion. Every pairing connecting the two operator slots gains the Wightman factor ψ(c) after restriction to the common actual subedge and one factor z from z^N; same-slot pairings do not. The correspondence of N-tagging with a cross-contraction multiplier follows from its coherent-vector matrix element (or the orthogonal Wiener-chaos expansion). Disjoint primitive edges stay independent, and all shared subarcs are refined before writing the pairings. For real correlation u between zero and one this limiting pairing rule is exactly that of the two isonormal processes Z and u Z+√(1−u²) Z' with independent Z'. Expanding on real Gaussian Hermite/Wiener chaoses gives Σ u^m〈P_mF,P_mG〉. Both sides are holomorphic for |u|<1 and continuous on |u|≤1 by Cauchy–Schwarz and the uniform paired-series bound; they therefore agree at u=zψ(c), which need not be real. Matrix-coefficient approximation on the compact graph gives the formula for continuous f,g. The generating-function limit identifies each fixed-m characteristic measure (local bounded holomorphy in z or coefficients of the contracted series); total mass at z=1 is retained. Higher gravitational energy moments are not promised for merely continuous f.

For smooth finite matrix-coefficient polynomials, differentiating the doubled series shows
    
    lim ε〈f_εΩ,H f_εΩ〉
     = (2/√π) Σ_m m‖P_mF‖²
     = (2/√π) E∫ Σ_edges |D_e(s)^(1/2) ∇_{e,s}F|² ds .
    
In the last expression ∇_{e,s} inserts a genuine Lie generator **inside the path ordering** at s (for an edge terminal derivative: δU=U_[0,s] T_i U_[s,ℓ]); it is the Wiener derivative, not the Laplacian of a single unsplit endpoint. Multiplying the cross symbol by ε|k| differentiates it, preserves the integrable row bound and gives the radial mean 2/√π. The factor m does not spoil factorial convergence. The straight fundamental Wilson energy in the preceding note is one explicit value of this general form.

## All microscopic-time word limits are an honest quantum free field along the graph

Set
    
    K_rad = K_C ⊗ L²((0,∞),ν),       Jx=x⊗1,
    U_rad(c)h(s,r)=e^(−icr)h(s,r),      H_rad=dΓ(M_r).
    
In Γ_s(K_rad) take the vacuum Segal field Φ (with 〈Φ(u)Φ(v)〉=〈u,v〉 and inner product linear in v). The time-c graph drivers are Φ(U_rad(−c)Jx) for real x∈K. For a single c these are commuting, with the previous independent Brownian law in arclength, and true SU(2) ordered transport can be formed in their joint spectral representation. For the word order c_a to the left of c_b the cross field covariance is ψ(c_a−c_b) times the K pairing. This sign follows from the inner-product convention; the Hamiltonian evolution of the operators is e^(icH_rad)Φ(Jx)e^(−icH_rad).

This construction gives the actual cutoff limits of **all ordered graph words at finitely many c's**. For each subedge, merge the arclength simplices for the finitely many slots as in the two-slot proof; fix Wightman ordering between quantum slots even when their arclength coordinates are shuffled. The scaled covariance measures concentrate on the true common subedge, each ordered half contributes its correct half mass, and all other distinct pairing times are diffuse. The one-dimensional matrix Dyson bounds apply to each finite word. Conversely these same Wick contractions are obtained by first smoothing the arclength white drivers Φ(U_rad(−c)Jx) and then taking their canonical Stratonovich transports. This comparison also holds at repeated times and respects inversion of an edge. It justifies a *positive joint noncommutative process*, not a classical joint Gaussian process with a complex probability covariance.

At one time the Fock space of the observed Wiener variables is the subspace Γ_s(JK_C). Projected physical propagation on it is
    
    Γ(J)^* e^(−icH_rad) Γ(J) = Γ(ψ(c)I_K).
    
For c≠0, |ψ(c)|<1 since ν is a continuous probability with nonconstant phase e^(−icr). Nor does ψ(c+c') in general equal ψ(c)ψ(c'): a characteristic function with finite nonzero variance cannot have this equality near zero. Thus the one-time readout's contracted evolution is neither a unitary group nor an autonomous Markov semigroup; the omitted variable is a definite *positive radial graviton energy*, not a fitted decay time.

## Actual recovery from all ordered subedges; why finitely many microscopic times do not suffice

The noise fields in the dilation are not simply declared measurable. For a single c and all refinements of a given raw/framed SU(2) edge, take each measured group increment, apply a smooth Lie-coordinate function ℓ with differential identity at the unit (twice its imaginary quaternion part in the compatible convention), and sum against a deterministic step function of arclength. These sums converge in L² to the corresponding real Brownian integral. Indeed each cell error after subtracting the Gaussian increment has second moment O(Δs²), by the first-order Itô expansion with smooth bounded SU(2) matrices. It has zero mean: for the fundamental representation the drift of the first group moment is a **real scalar**, even at varying tangent, hence its imaginary quaternion part has zero expectation. Errors on disjoint cells are independent. Their summed variance tends to zero as mesh size→0. D(s)>0 and known, so deterministic whitening recovers all Φ(U_rad(−c)Jx). This is valid in the spectral algebra at that c; the von Neumann closure then contains their bounded Weyls. A finite menu with endpoints only, or only unframed closed conjugacy classes, need not supply these observables.

For the raw/framed full subedge data at all c, these fields generate exactly B(Γ_s(K_rad)). In fact a countable set of scaled times with a *finite accumulation point* suffices. If a radial vector f∈L²(ν) is real-orthogonal to e^(icr) for that set, the real part of its Fourier transform vanishes there. It is real-analytic on the whole real line: the Gaussian tail of ν ensures all exponential moments of |f|ν. Its real part thus vanishes for every c. Fourier uniqueness applied to the Hermitian symmetrization of the measure f ν shows that f=0, since that measure is supported on r>0, its reflected conjugate on r<0, and ν has no zero atom. Tensor with the real K directions to obtain all one-particle vectors in the real closure; the Weyl/Fock representation is irreducible. In contrast, finitely many microscopic times span only finitely many radial functions; an infinite orthogonal spectral sector remains invisible. Distinguish this radial microscopic limit from recovering the *unscaled* spatial Fourier TT oscillator using two times of four stacks of proper-area sensors: the data and the spectra are different.

Thus the minimal field generated by all these resolved-time raw graph probes carries a strongly continuous positive-energy group, with H_rad pure absolutely continuous on nonvacuum sectors (and the vacuum eigenvalue 0). At a macroscopic fixed lag the same sharpening gave independent slices and no strong time translations. These statements describe **different physical time resolutions**, not inconsistent representations of a known full nonlinear Hamiltonian. K can also be replaced consistently along any directed nested family of finite analytic graph refinements by its real arclength direct limit.

Native LQG.Kinematics.ALTTMicroscopicRadialClock, SHA 51a1159f31a6f9513d449de58bd91b4bf6496e6148290a92025f46e7362b080a, checks the characteristic-function loss as the sum of pair phase separations for arbitrary finite positive spectral laws, and the actual n-fold spectral-atom law giving the n-particle characteristic power. The continuum Fock bridge, arclength anti-development and radial spectral reconstruction are analytic.
