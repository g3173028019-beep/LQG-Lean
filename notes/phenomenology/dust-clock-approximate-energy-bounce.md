[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Full dust-clock LQC quantum bounce with asymptotically definite, but not strictly projected, energy sign

This supplies the physical resolution of the strict energy-sign obstruction just proved in dust-clock-positive-energy-volume-obstruction.md. It uses exactly the original Husain–Pawłowski [arXiv:1108.1147v1](https://arxiv.org/html/1108.1147v1) dust-time Hamiltonian Eqs.11,15 on the original invariant positive even lattice, with the diagonal coefficient parameter |a|<2 and the actual geometrical volume. We now construct a family of **true unitarily evolved physical states** with finite volume moments, a sharply peaked positive dust energy up to an O(N^-1) wrong-sign probability, and actual volume mean/dispersion matching the hyperbolic effective bounce on finite dust-time intervals. Strict positive spectral projection of these same states changes their norm only O(N^-1/2) but destroys every positive volume moment. This quantifies a significant nonuniformity underlying the exact sign restriction, rather than claiming the full original LQC effective dynamics fails.

## 1. Actual full dust-clock evolution and su(1,1) observables

Use the same actual lattice v=2(m+1), physical V=2α(m+1), scale 2A=3πG/(4α), and parity conjugation rendering the off-diagonal coefficients positive. This unitary leaves the geometry unchanged. On the original ℓ² basis define
    K₀|m>=(m+1)|m>,
    K₊|m>=√((m+1)(m+2))|m+1>,
    K₋|m>=√(m(m+1))|m−1>,
    K₁=(K₊+K₋)/2, K₂=(K₊−K₋)/(2i).
The actual first-order physical dust Hamiltonian is 2A J_a with J_a=aK₀+2K₁, not a square root. Define rescaled proper dust time τ=2A t. The true unitary is U(τ)=exp(−iτ J_a), with the exact unique self-adjointness proved previously. On the finite-support core [K₀,K₁]=iK₂, [K₀,K₂]=−iK₁, [K₁,K₂]=−iK₀ by their exact finite actions.

We justify the following full unbounded Heisenberg calculation on original finite-support states. Use the genuine unitary Bergman disk realization e_m(z)=√(m+1)z^m of the same representation, with squared norm ∫_D |f|² d²z/π. Direct differentiation gives K₀=z∂_z+1, K₊=z²∂_z+2z, K₋=∂_z. For real τ choose the SU(1,1) matrix
    g(τ)=exp(τ [[−ia/2,−i],[i,ia/2]])
         =[[α_τ,β_τ],[conjugate(β_τ),conjugate(α_τ)]].
Its Möbius operator on Bergman functions is
    (U_g f)(z)=(conjugate(β_τ)z+conjugate(α_τ))^(-2)
                f((α_τ z+β_τ)/(conjugate(β_τ)z+conjugate(α_τ))).
It is exactly unitary by the usual change of variables on the disk (the prefactor is the derivative of the displayed Möbius map), strongly continuous in τ, and a one-parameter group. At τ=0 its derivative is precisely −i[aK₀+K₊+K₋]f on polynomials, as follows immediately from α'_0=−ia/2, β'_0=−i. Unique self-adjointness of the original Jacobi generator thus identifies this with the actual U, not a separate quantization. For a finite polynomial f and fixed finite τ, the Möbius denominator has no zero on a disk extending beyond the closed unit disk, since |α_τ|>|β_τ|. Consequently U_g f is analytic on a slightly larger disk and its basis coefficients decay exponentially. It is in the true domain of all powers of K₀ and of all products of the finite-order Lie generators. On every compact time interval this enlarged-disk radius can be bounded uniformly away from one. This furnishes an actual simple invariant analytic-vector setting for the moment calculation, avoiding formal manipulation of unbounded commutators outside their domains.

On such finite-polynomial states the true Heisenberg equations are rigorously
    dK₀/dτ=2K₂, dK₁/dτ=−aK₂, dK₂/dτ=aK₁+2K₀
for K_i(τ)=U†K_iU. For example these follow either by differentiating on the larger-disk functions and using the commutators or directly by conjugating the first-order differential operators by the Möbius map. They imply linear Heisenberg transport K(τ)=M_a(τ)K(0) with real matrix M_a and exact conservation aK₀+2K₁. In particular if κ=√(4−a²)>0,
    K₀(τ)=[K₀(0)+aJ_a/κ²]cosh(κτ)
             +(2K₂(0)/κ)sinh(κτ)−aJ_a/κ².
This is an exact identity on the stated domain, including its variance through the finite set of original first and second moments. It proves that full dust-clock quantum states of the finite-polynomial family have finite all positive volume moments at every finite real dust time, despite the impossibility of this property on either strict energy sign subspace.

## 2. Actual macroscopic sharply localized initial state and true sign probability

Fix q>0 and a phase p, choosing actual positive classical dimensionless dust Hamiltonian e=q(a+2cos p)>0 (for the opposite sign convention reverse the energy sign throughout). Let N→∞ be a large physical volume scale. Take an explicit finite-support initial packet in the original ℓ² basis
    Ψ_N(m)=C_N N^-1/4 χ((m+1)/N)e^(ipm)
                  A((m+1−Nq)/√N),
where A is any fixed normalized centered Schwartz Gaussian, χ is a fixed compactly supported smooth cutoff equal to one near q>0 and zero near zero, and C_N normalizes the exact ℓ² norm. This is an actual original state at a genuine dust-clock slice, with finite all geometrical moments. Ordinary shifted-grid Riemann estimates bound its normalized envelope moments; the cutoff only changes superpolynomially small tails.

The actual Lie generators give the following estimates on this very state:
    ||(K₀−Nq)Ψ_N||=O(√N),
    ||(K₁−Nq cos p)Ψ_N||=O(√N),
    ||(K₂+Nq sin p)Ψ_N||=O(√N).
For K₀ the identity is immediate from the envelope position. For K₊ and K₋ the exact coefficients are (m+1)+O(1), while shifting by one changes the smooth envelope argument by ±N^-1/2 and contributes the phase e^(∓ip). The first estimate and the derivative bound on the Gaussian therefore give ||(K₊−Nq e^(−ip))Ψ_N|| and ||(K₋−Nq e^(ip))Ψ_N|| each O(√N), proving the stated K₁,K₂ estimates. These are finite support exact-operator estimates, not inferred from a conjectured effective Hamiltonian.

In particular ||(J_a−Ne)Ψ_N||=O(√N). The spectral probability of the wrong energy sign is then
    η_N:=||1_(-∞,0)(J_a)Ψ_N||² ≤ ||(J_a−Ne)Ψ_N||²/(N²e²)=O(1/N),
since on λ<0 one has |λ−Ne|≥Ne. There is no zero atom in the hyperbolic branch by the true spectral transform. The bound is exactly conserved under physical dust-time evolution by spectral commutativity. The initial true dust energy thus becomes sharply positive and relative energy fluctuations vanish in this family. However η_N cannot vanish exactly at any finite N, by the all-state volume-domain theorem of the previous note; insisting on strict sign is a singular operation, not an innocuous exact version of this semiclassical condition.

## 3. Exact quantum expectation and variance limit throughout the full effective bounce

Set the initial classical vector k(0)=(q,q cos p,−q sin p), lying on light cone k₀²−k₁²−k₂²=0 with k₀>0. Let it evolve by the same real linear system k'= (2k₂,−ak₂,ak₁+2k₀). This preserves that cone, the sign of k₀ and energy e=a k₀+2k₁. From the exact operator Heisenberg transport and the vector estimates above,
    ||(K_i−N k_i(τ))U(τ)Ψ_N||
       ≤ Σ_j |M_a(τ)_(ij)| ||(K_j−N k_j(0))Ψ_N||
       =O_T(√N)
uniformly on fixed finite dust-time intervals |τ|≤T. All expressions are in their true operator domains by the Bergman realization. In particular
    <V>/(2α N)→k₀(τ),  Var(V/(2α N))=O_T(1/N).
This is true expectation **and variance** of the actual unbounded relational geometrical volume, not only weak concentration of a bounded proxy. It also proves convergence of the full physical volume probability law to δ_(k₀(τ)) on these intervals.

The classical volume trajectory satisfies exactly
    k₀''=κ² k₀+a e,
    (k₀')²=4k₂²=4k₀²−(e−a k₀)²
                =[(2+a)k₀−e][(2−a)k₀+e].
This is the positive-energy holonomy effective trajectory of the same original Hamiltonian: the large-volume symbol J_a≈k₀(a+2cos p), and the same canonical first-order dust time yields the stated Lie equations. It has minimum k_b=e/(2+a)>0 and a contracting/expanding de Sitter-like pair; explicitly k₀(τ)=2e/κ² cosh[κ(τ−τ_b)]−ae/κ². This follows by setting k₀'=0 at the unique turning point and choosing the positive root of the factored equation. Hence for a contracting initial packet p∈(0,π) with e>0, k₂<0, the actual full quantum probability and mean/variance match this effective bounce through the turning point and both branches at any fixed finite scaled volume-independent proper dust-time interval containing it. The full time evolution uses both energy signs, with the wrong-sign probability tending to zero as proved above. No claim of uniform errors as |τ|→∞ or all-state semiclassicality is needed.

## 4. Strict projection is singular even in this arbitrarily accurate semiclassical limit

Apply the actual strict positive spectral projection to the *same* original evolving family:
    Ψ_N^+(τ)=1_(0,∞)(J_a)U(τ)Ψ_N /√(1−η_N).
It is nonzero for N sufficiently large. Because η_N=O(1/N),
    ||Ψ_N^+(τ)−U(τ)Ψ_N||²=2−2√(1−η_N)=O(1/N),
uniformly even in τ by exact energy conservation. Yet the previous all-state theorem proves that every Ψ_N^+(τ) has infinite every positive physical volume moment for every N and τ. The unprojected U(τ)Ψ_N has finite all positive moments and its mean/variance just shown have the proper effective macroscopic limit. Thus a norm approximation with arbitrarily small wrong-sign energy weight is possible and physically reproduces the effective bounce, but the limit is not uniform in unbounded moment observables; applying the strict sign projection at any finite N destroys their domain completely. This is a sharp distinction between approximate positive energy and an exact energy-sign superselection in the original full linear model. It provides a direct possible repair of the phenomenological interpretation (retain the full true physical Hilbert states with arbitrarily small wrong-sign probability, if the underlying dust-energy interpretation permits it), but does not by itself justify ignoring a fundamental strict positive-density dust constraint.

## Status

Finite Lean companion DustClockApproximateEnergyBounce checks exact finite linear Heisenberg and classical cone-energy algebra. The Bergman unitary, actual domain control, localized state-family estimates and strict-projection contrast are analytical. No alternative generator, finite cutoff of evolution, or global assertion about all LQG physical states. This complements the rigorous strict sign obstruction and distinguishes it from valid full-Hilbert effective quantum bounce behavior.
