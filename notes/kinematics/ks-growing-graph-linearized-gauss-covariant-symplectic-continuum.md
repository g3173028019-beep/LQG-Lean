[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Linearized true Gauss reduction on the growing graph: covariant continuum modes plus the discrete magnetic correction

The globally Gauss-corrected geometric lattice and full quantum volume state do not by themselves identify the continuum small-fluctuation phase space. In particular, projecting both connection and electric perturbations onto an ordinary transverse subspace is wrong at nonzero background electric field. We now derive the actual exact finite-source-trivialized reduction and show its smooth continuum limit. A magnetic half-shift of the transverse electric momentum is necessary at finite AL graph spacing; longitudinal electric response survives at continuum order from the background triad. The result concerns the internal Gauss constraint, not the remaining spatial/normal gravitational constraints or a general Fock vacuum.

## Exact finite graph linearization

Use the same true growing cubic graph and smooth connection class with discrete Gauss operator
 (D_h ξ)_e=ξ_s−Ad(g_e)ξ_t,     (D_h* P)_v=Σ_s P_e−Σ_t Ad(g_e⁻¹)P_e .
Let the exact background satisfy D_h*P=0. Source-trivialized infinitesimal variations are a_e=δg_e g_e⁻¹ and e_e=δ P_e. Differentiate the actual inverse transport in the target term. Since δ Ad(g_e⁻¹)P_e=Ad(g_e⁻¹)(e_e−[a_e,P_e]), one obtains the genuine linearized Gauss equation
     D_h* e+C_h(a)=0,
     (C_h a)_v=Σ_(e:t=v) Ad(g_e⁻¹)[a_e,P_e].
In contrast, vertical gauge variations of the connection are D_h ξ. The exact background gauge action preserves the constraint, so the usual symplectic reduction can use the horizontal representative D_h*a=0. The macroscopic Wilson gap of the preceding result ensures L_h=D_h*D_h invertible. Put K_h=ker D_h*, Π_h=I−D_hL_h⁻¹ D_h*. Every constrained variation in this unique effective horizontal gauge then has
       a∈K_h,  e=p−D_h L_h⁻¹ C_h(a),   p∈K_h.
The second term is an actual longitudinal electric displacement required by the nonzero background, not an independent electric oscillator and not generally zero. This is a local description of tangent reduction because the two anchored macroscopic loop axes make the effective vertex gauge action free (modulo the common trivial center).

## Finite symplectic form is not the naive Abelian one

For source-trivialized T*SU(2)^E take canonical one-form Θ=Σ〈P,δg g⁻¹〉 and Ω=−dΘ. The right Maurer–Cartan identity gives
 Ω((a,e),(b,f))=Σ[〈a,f〉−〈b,e〉−〈P,[a,b]〉].
The first two terms pair horizontal a,b with only p,q, since D_h* a=D_h*b=0. The final magnetic term is real and cannot be discarded at finite graph spacing. Define B_P a on each edge as [P_e,a_e] and R=p+(1/2)Π_h B_P a. Invariant Euclidean color product yields
 〈a,B_P b〉=−〈b,B_P a〉,  〈b,B_P a〉=〈P,[a,b]〉 .
The Lean leaf verifies the actual quaternion-Lie bracket (twice cross product) and the doubled magnetic Darboux identity exactly. Hence in (a,R) the reduced symplectic form is literally canonical,
        Ω((a,R),(b,S))=Σ[〈a,S〉−〈b,R〉].
This is a genuine linear symplectic coordinate on the reduced cotangent tangent, not a claim that the full nonlinear finite Gauss quotient is an affine vector space.

## Covariant continuum Helmholtz convergence

Rescale the discrete gradient by h⁻¹ (does not change Π_h), and use inner products h³Σ on the vertex and normalized edge color arrays. In our source transport convention D_h/h tends to D=−∇_A; its adjoint tends to D* with that convention. For any smooth continuum color one-form f, sample f on each edge midpoint and transport to the edge source by the actual half-link. Taylor gives (D_h*/h)f_h→D*f with uniform O(h) error, and D_h/h applied to sampled smooth vertex color fields approximates D with O(h) error. Continuous L=D*D is invertible (same actual no-parallel-section macroscopic holonomy condition). The smooth φ=L⁻¹D*f solves the continuum removal of the longitudinal component. Difference between the sampled φ and the exact discrete solution of (L_h/h²)φ_h=(D_h*/h) f_h has gradient norm O(h) in h³-weighted ℓ²: its residual is O(h) in weighted ℓ², and the scaled discrete gradient inverse bound is uniform by the actual graph gap. It follows
    ||Π_h f_h − (Π f)_h||_(h³ℓ²)→0 with O(h) remainder,
    Π=1−D L⁻¹D* .
In particular every finite Gram matrix of smooth projected test one-forms converges to its true covariant continuum L² Gram matrix. The same proof applies to smoothly sampled source terms followed by the exact longitudinal gradient inverse; O(h) uniform corrections to edge/background sampling from previous results are harmless in weighted ℓ² when the term enters the leading C_h relation below. The three tiny intrinsic corner decorations only perturb finitely many edge transports by O(h⁴), so they do not change these convergence assertions (their operator differences in the scaled divergence are O(h³)).

Now scale physical perturbations as a_e=h α_e, e_e=h² ε_e and background P_e=h² E_h(e), as required by actual line and surface observables. For α prepared by Π_h on samples of a smooth horizontal α, the normalized linearized source C_h(h α_h)/h³ converges in weighted ℓ² to the continuum algebraic contraction C_E(α)=Σ_i[α_i,E^i], with our target-flux sign convention. This uses bounded smooth E_h and transport; no derivative of a rough projected α_h is needed. The Gauss solution then gives convergence of the normalized longitudinal electric perturbation to −D L⁻¹ C_E(α). Thus the true linearized continuum reduction is
       D* α=0,  ε=π−D L⁻¹ C_E(α),  D*π=0 .
It is **not** the rule of treating both α and ε as independent divergence-free fields when E is nonzero. The finite Darboux shift (1/2)Π_h B_P a contributes O(h³) per edge in weighted ℓ², hence after electric normalization h⁻² it disappears at rate O(h). The symplectic sums of the canonical R coordinates, Σ a·R=h³Σα·(R/h²), converge to the ordinary continuum L² canonical pairing on Π color one-forms. Equivalently the finite discrete magnetic term has h⁴ per edge and vanishes as O(h) against smooth bounded reference mode families, as the Lean scaling identity checks. All continuum limits are in the actual compact geometry class of the prior Gauss gap, not in an unconstrained Abelian lattice inserted by fiat.

This establishes a controlled non-Abelian tangent-stage bridge for continuum fluctuation algebras. It explicitly identifies which finite electric fluctuation must be repaired and where the finite graph source trivialization changes the momentum coordinate. Reaching a physical linearized graviton Fock space additionally requires the spatial and Hamiltonian constraints and a suitable spectral covariance; neither follows from this result.

**Grade:** finite color skew pairing, exact Darboux adjustment, and scaling checked in Lean. Exact group Gauss derivative, real smooth elliptic/discrete Helmholtz convergence and reduced continuum symplectic form are analytical proofs.
