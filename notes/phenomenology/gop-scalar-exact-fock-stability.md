[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact relative Fock stability of the retained GOP asymptotic scalar quadratic dynamics

This closes the gap between first-order pair estimates and actual all-time quantum evolution of the retained quadratic matter Hamiltonian in gop-relational-scalar-dressed-modes.md. Source: Gambini–Pullin [arXiv:2402.02587v1](https://arxiv.org/html/2402.02587v1), fixed constant f^(1) gravitational branch, original Eq.29 and Eq.40. We use the same positive-branch rescaling and specified finite radial Dirichlet box. We now prove a genuine **nonperturbative Bogoliubov implementability and uniform free-particle-number bound for the exact dressed quadratic continuum Hamiltonian**, including finite relative excitation energy of both vacua. The proof exploits the actual Pöschl–Teller structure and canonical cancellations, and does not infer finite-time stability from an instantaneous perturbation vector (which was shown to have a logarithmic norm divergence). It resums only the retained source quadratic Hamiltonian, not the omitted interacting gravity corrections.

## 1. True free and dressed canonical mode decompositions

Retain x∈[x₀,l₀], x₀>0, Dirichlet endpoints, h(x)=1−x²/L_c²>0 with L_c²=4π²(1−2Λ)l₀² from the source normalization. Write u=xφ, π=P/x. The true continuum Hamiltonians within the retained approximation are
    H₀=(1/2)∫(π²+u'^2)dx,
    H_h=(1/2)∫[hπ²+h(u'−u/x)²]dx.
The exact canonical map s=L_c artanh(x/L_c), q(s)=u(x(s)), p(s)=h(x(s))π(x(s)) takes H_h to
    (1/2)∫(p²+q_s²−2 L_c^-2 sech²(s/L_c) q²)ds.
As proved previously, this Dirichlet Pöschl–Teller operator is strictly positive on [s₀,s₁]; its normalized real eigenfunctions q_m(s) have positive frequencies Ω_m comparable to m by the ordinary finite-interval minmax comparison to the free Dirichlet operator plus the bounded potential. Let the free normalized real modes be e_n(x)=√(2/L_box)sin(k_n(x−x₀)), k_n=πn/L_box.

The actual canonical coordinates and conjugate momenta of a dressed mode expressed in the original radial variables are
    Q_m=∫ ds q_m(s) q(s)=∫ dx q_m(s(x)) u(x)/h(x),
    P_m=∫ ds q_m(s) p(s)=∫ dx q_m(s(x)) π(x).
Thus the free creation/annihilation operators a_n and the dressed ones b_m are related by b=α a+β a† with exact real coefficients
    α_mn=(1/2)[√(Ω_m/k_n)∫ q_m(s(x)) e_n(x)/h(x) dx
                      +√(k_n/Ω_m)∫ q_m(s(x)) e_n(x) dx],
    β_mn=(1/[2√(Ω_m k_n)])∫ q_m(s(x))e_n(x)[Ω_m/h(x)−k_n] dx.
These formulas follow directly from the true canonical momentum transformation, not simply by comparing spatial eigenfunction overlaps. Note the phase derivative factor Ω/h−k in β. It is the mechanism that suppresses the potentially stationary phase and will yield a rigorous all-orders relative Fock result. The underlying symplectic map is exact on the smooth Dirichlet classical data.

## 2. Exact normal eigenfunctions and uniform mode bounds

Let W(s)=tanh(s/L_c)/L_c=x/L_c² and D=−∂_s+W. For every Ω>0 the exact dressed mode solutions are D e^(±iΩs)=(W∓iΩ)e^(±iΩs). Thus each normalized q_m admits
    q_m(s(x))=A_m^+(x) e^(iΩ_m(s(x)−s₀))
                    +A_m^-(x) e^(−iΩ_m(s(x)−s₀)),
where A_m^± are constant multiples of W(s(x))∓iΩ_m. Their relative complex phases ensure both Dirichlet endpoint cancellations. For one normalized real solution the two coefficient multipliers have equal modulus, since the two modes are complex conjugates. Their magnitudes are O(1/Ω_m) uniformly: for high Ω, the oscillatory main terms proportional to Ω have squared norm of order Ω² times the squared coefficient (cross integral of exp(2iΩs) on the finite s interval is O(1/Ω)), and the W terms are bounded lower order; the normalization then gives the estimate, with finitely many low Ω covered by adjusting the constant. Therefore for all m,
    |A_m^±|≤C, |∂_x A_m^±|≤C/(L_c² Ω_m), ∂_x² A_m^±=0,
since W(s(x)) is exactly x/L_c². This exact amplitude form, regular across the finite interval, is decisive for the ultraviolet estimates below. It avoids relying on an approximate WKB derivative bound of unspecified order.

## 3. Exact integration-by-parts cancellation of boundary and crossing phases

Abbreviate Ω=Ω_m, k=k_n. Decompose e_n into its two exponentials with coefficients c_τ=τ√(2/L_box)/(2i), τ=±1. The four phases are
    Φ_(σ,τ)(x)=σ Ω(s(x)−s₀)+τ k(x−x₀), σ,τ=±1,
with derivative σ Ω/h+τ k. Set D_x=Ω/h−k and
    R(x)=(Ω−kh)/(Ω+kh).
For opposite phases τ=−σ, D_x=σ Φ'; for same-sign τ=σ, D_x=σ R Φ'. Thus a first integration by parts in β removes its potentially stationary phase derivative *exactly*, in the opposite-phase case without dividing by a derivative that could vanish. The four boundary terms cancel exactly in their sum. To see, at either Dirichlet endpoint the free phases exp(±ik(x−x₀)) coincide as ±1. At each fixed σ the opposite contribution has coefficient σ c_(−σ) and the same-sign contribution σ c_σ R; since c_τ is proportional to τ, their sum is proportional to R−1 independently of σ. Summing over σ multiplies this by Σ A_m^σ exp(iσΩ(s−s₀))=q_m(s)=0 at the actual Dirichlet endpoint. There is no hidden boundary delta or missing high-frequency junction contribution.

After this exact cancellation the integral for β, up to fixed constants and the factor 1/√(Ω k), is a sum of oscillatory integrals with amplitudes A_m' alone (opposite phases) or A_m' R+A_m R' (same-sign phases). All estimates are on the fixed smooth box with h bounded above and below. The ratio satisfies |R|≤1 and
    R'=−2Ω k h'/(Ω+kh)^2,
    |R'|+|R''|≤C L_c^-2 Ω k/(Ω+k)^2.
The latter follows directly from the quotient rule and the bounded h derivatives, with constants form-uniform on any compact parameter range h≥h_min>0. The differentiated amplitude bounds from section 2 apply.

For the same-sign phases, |Φ'|≥c(Ω+k) throughout the box and |Φ''|≤C L_c^-2 Ω. A further integration by parts, keeping its endpoint terms as bounded contributions, therefore gives the bound
    C L_c^-2 [1/(Ω(Ω+k)) + Ωk/(Ω+k)^3]
on the corresponding integrals. The derivative terms are controlled by the above A',A'' and R',R'' estimates, and the inverse-phase-derivative derivative is bounded by C L_c^-2/(Ω+k). For opposite phases declare Ω,k comparable if
    Ω/(2 h_max)≤k≤2Ω/h_min.
There is no additional integration by parts in that range; simply bound the remaining A' integrals by C/(L_c² Ω), uniformly even through stationary points. Outside this comparable range, |Ω/h−k|≥c(Ω+k) everywhere; a second integration by parts is then safe and the opposite-phase integral is bounded by C/(L_c² Ω(Ω+k)). These arguments use the real phases and uniform endpoint conditions, not a substitution into an adiabatic scattering relation.

Combining terms gives the following global actual Bogoliubov bound (C depending on the fixed box and positive h range):
    |β_mn| ≤ C L_c^-2 [
         √(Ω_m k_n)/(Ω_m+k_n)^3
       + 1/(Ω_m√(Ω_m k_n)(Ω_m+k_n))
       + 1_comparable/(Ω_m√(Ω_m k_n)) ].
This is the required ultraviolet improvement from the exact canonical phase cancellation. In particular one cannot obtain it by naively estimating the two spatial overlap terms of β separately near their stationary phase.

## 4. Unitary implementability, finite energy, and uniform-time particle bound

Since Ω_m∼m and k_n∼n with fixed positive comparison constants, the global bound proves all three sums
    Σ_(m,n)|β_mn|² <∞,
    Σ_(m,n) Ω_m |β_mn|² <∞,
    Σ_(m,n) k_n |β_mn|² <∞.
For the first term of the bound use s=m+n and Σ_(m=1)^(s−1)m(s−m)=(s³−s)/6, giving shell sums O(s^-3) unweighted and O(s^-2) with either energy weight. For the second term its square is bounded by C/(m³ n (m+n)²). Split n≥m and n<m to check summability with both possible single energy weights; in the first region terms are ≤C/(m³ n³), in the second ≤C/(m⁵ n), so each weighted sum converges by the corresponding elementary series. In the comparable region n∼m, the third term is O(m^-2), with O(m) indices per m, so again its unweighted and energy-weighted sums converge. These arguments also bound the finite partial sums uniformly in the original mode cutoff.

The completion of the classical positive-frequency canonical map on one-particle spaces is bounded and invertible. First, every row and column of α is square-summable: for a fixed free mode both q_m-overlap test functions in the s coordinate are smooth Dirichlet functions, and integration against the positive dressed Sturm–Liouville equation gives coefficients O(Ω_m^-2); for a fixed dressed mode its two pulled-back x-coordinate test functions are smooth Dirichlet, and the free eigen-equation gives O(k_n^-2). Thus on the dense finite-mode data Parseval and the exact canonical transformation prove the symplectic identities α†α=I+β^T conjugate(β) and αα†=I+ββ† as quadratic forms; the established Hilbert–Schmidt β supplies the finite uniform bound. The inverse coefficients have the same criterion (or derive it by exchanging the two canonical bases), yielding the symplectic isomorphism of the completed one-particle phase spaces. Equivalently this follows by the positive elliptic form norm equivalence of the two Dirichlet Hamiltonians. The Shale–Stinespring theorem therefore gives an actual unitary implementing the exact relative Fock transformation. In particular the dressed vacuum exists as a genuine vector in the original free Fock space, not just a sequence of finite-cutoff vacua, and its total free particle number and free excitation energy are finite. Conversely the free vacuum has finite dressed total particle number and dressed excitation energy; the latter is conserved under the exact dressed quadratic time evolution. No claim is made that the original point-polymerized matter representation before the paper's continuum/matter simplifications has the same Fock space.

More strongly, the exact time evolution of this quadratic generator can be taken for all real τ in its dressed Fock representation (normal-order the scalar vacuum energy there). It is unitarily implementable in the original free Fock representation by the just-proved fixed Bogoliubov map. In the dressed modes it acts b_m(τ)=e^(−iΩ_m τ)b_m(0), so the free-basis time evolution's off-diagonal coefficient is a sum of two products involving one α, one β and diagonal unitaries exp(±iΩ τ). Its Hilbert–Schmidt norm is bounded uniformly in τ by 2||α||·||β||_HS (transposes/conjugates do not affect this norm). Thus the exact total original free particle number in the state obtained by evolving the original free vacuum with the retained dressed quadratic generator is uniformly bounded in time, not only at finite-time first perturbative order. Its exact dressed excitation energy is finite and conserved. The actual dressed vacuum itself is stationary. We do not assert a uniform free energy bound along the full evolution solely from the Hilbert–Schmidt estimate; the separate weighted β sums establish the relative vacua's energies.

The constants in the estimates can be made uniform for h≥h_min on a fixed finite box as L_c^-2→0. The explicit derivative factors show ||β||_HS=O(L_c^-2), and likewise the two relative vacancy energies scale O(L_c^-4) in that limit, so the exact retained-model stability becomes perturbatively small in its **relative matter coefficient**. Equivalently rescaling x by l₀ at fixed x₀/l₀ yields the natural dimensionless parameter l₀²/L_c²=1/(4π²c). It is this ratio, not an extra Planck factor after the source's gravity branch substitution, that controls the dimensionless mixing estimate. Clock-time scale and neglected full-gravity interactions remain distinct.

## Status

The original source's actual retained asymptotic scalar matter quadratic system is now shown to admit two unitarily equivalent exact continuum Fock descriptions in the specified finite box, finite relative vacuum excitation energies and uniformly bounded total free particle creation under the exact dressed quadratic evolution. This is a genuine nonperturbative result **within** H₀ plus the displayed constant-f^(1) quadratic branch term, not an all-orders quantization of their gravity interactions; the arbitrary long-time exact bound of that model must not be transferred to an uncontrolled higher-order truncation. The actual original finite lattice remains stable as proven earlier. Finite Lean companion GOPScalarExactFockStability verifies canonical scaling and phase quotient algebra. Infinite mode analysis, summability and Fock implementation are analytical proofs, not full kernel-checked Fock theory.
