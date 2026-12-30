[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Bare phase-ensemble rigging for every compact-clock preparation and each matched physical trace

The [all-channel phase-ensemble construction](lqc-all-channel-phase-averaged-bare-rigging.md) yields an ordinary uncalibrated zero form from two genuine control quadratures k_x,h_x. Here it is extended to *every original compact-clock auxiliary source*, with independently variable temporal traces and arbitrary infinite strict volume support. A single additional orthogonal-phase preparation QF, formed by actual causal control on a compact clock interval and independent of energy resolution, removes the entire mixed block of the unknown Weyl response. This defines a positive ordinary source quotient with physical completion K⊕K. Selecting any specified regular physical reflection in this space then gives its genuine matched trace graph, complete in positive flux norm, without energy-dependent calibration. This construction uses the positive phase-ensemble spectral measure Σ (or its self-adjoint dilation); it does not assert that the same lone-source bare δ(A_U) norm of one fixed original self-adjoint domain has been identified.

## The original compact-clock source and its orthogonal phase companion

Fix an arbitrary bounded nonempty scalar interval I and any F∈L²(I;K). Its actual retarded maximal graph preimage v_F and strict future pair r_±∈K₁ are determined uniquely by the original constraint, independently of a global extension. Put p_+=D^{1/2}r_+, p_−=D^{1/2}r_−, and define

    x=(p₊+p₋)/2,         y=(p₊−p₋)/(2i).

Both lie in the strict flux scale T=Dom D^{1/2}. For a real F, x and y are real actual volume vectors; complex extension is straightforward. Relative to a fixed causal right inverse as in the phase-ensemble theorem, define

    F₀=k_x+h_y,       QF=−k_y+h_x.

The original retarded future traces of F₀ equal those of F exactly; those of its companion QF are

    (p₊,p₋) → (i p₊,−i p₋).

Thus Q is the literal quarter temporal-phase rotation of the genuine future trace, preserving the real constraint, not multiplication of the entire auxiliary source by i. The difference v_F−v_{F₀} has zero left tail and zero right trace, hence zero right homogeneous continuation. Its support is in a bounded scalar interval, it is strict there, and its graph forcing is F−F₀. The same [minimal-domain cutoff proof](lqc-actual-positive-band-density-and-threshold.md) using the true original neighboring-volume commutator and scalar mollification places it in Dom C_min. Therefore F−F₀ belongs to ran C_min. Changing the finite preparation interval or the bounded right inverse used to produce QF changes that companion only by a vector in ran C_min; the true trace coordinates of F itself are intrinsic to its original retarded preimage. No instantaneous rough position evaluation is needed.

## The mixed Weyl block now cancels as well

Work first in a finite real strict flux subspace J. Use the exact averaged resolvent matrix on the two source maps K₀,H₀ from the earlier theorem, writing its four blocks as A_{kk},A_{kh},A_{hk},A_{hh}. In the upper imaginary approach z=iε the leading averaged formulas, with the same uniform fixed-probe errors, are

    A_{kk}= R_k + M−M(M+iκI)⁻¹M + o,
    A_{hh}= R_h − κ²(M+iκI)⁻¹ + o,
    A_{kh}= R_{kh} + κ M(M+iκI)⁻¹ + o,
    A_{hk}= R_{hk} + κ (M+iκI)⁻¹M + o,

where κ=4a, R_k=V*K₀, R_h=H₀*W, R_{kh}=K₀*W, R_{hk}=W*K₀. Both diagonal R's are Hermitian, and R_{hk}=R_{kh}*. The mixed formulas follow from G_conj(z)*K₀=−M+E and G_conj(z)*H₀=κI+L, and the real transpose on the left probe, with M^transpose=M. Their errors are controlled by exactly the double-dissipative bounds of the preceding theorem: terms with M times one error use G_z(M+iκI)⁻¹M=G_z−iκG_z(M+iκI)⁻¹, mixed E,L products cost O(ε), and fixed reference terms use εR_∞(iε)→0. In particular the resulting error on fixed strict probes remains uniform over the ambient finite subspace, with the same precompactness extension for the truncated arbitrary strict x,y.

The quadrature companion acts on source coefficient pair (x,y) by (−y,x). Add its averaged matrix to the original, equivalently conjugate the block matrix by that fixed orthogonal rotation and add. The diagonal blocks then become A_{kk}+A_{hh}, and the upper off-diagonal is A_{kh}−A_{hk}, the lower its opposite. The unknown Weyl contributions cancel on both:

    A_{kk}+A_{hh} → R_k+R_h+iκ I,
    A_{kh}−A_{hk} → R_{kh}−R_{hk}.

The mixed reference term is skew-adjoint and paired with its negative transpose in the full two-by-two block, so the entire surviving reference matrix is Hermitian and contributes **no** imaginary response. By the uniform fixed-probe estimates, passing to the genuine all-channel positive weak limit Σ of the phase ensemble leaves exactly κI in the imaginary matrix.

For any two compact-clock sources F,G (their individual support intervals may differ), let (x_F,y_F),(x_G,y_G) denote their true quadrature traces. Since ran C_min is a zero class in the dilation rigging, replacing F by F₀ and changing companions by such range vectors does not change physical pairings. Positivity and the same folded Stieltjes Tauberian argument then yield the full uncalibrated result

    η_pair(F,G)
      = lim_(r↓0) [<F,Σ([-r,r])G>+
                     <QF,Σ([-r,r])QG>]/(2r)
      = (κ/π)( <x_F,x_G>+<y_F,y_G> ).

Normalized ordinary Abel and Gaussian regulators yield the same Gram. The zero class is exactly the source's vanishing strict future trace, not the vanishing of an arbitrary finite number of coefficients. On compact-clock sources this is also precisely the common C_min range criterion just proved, since a full-line C* preimage is unique and a compact retarded v_F with zero future trace lies in the minimal graph; conversely a minimal preimage has vanishing mixed Green current with every strict controlled right trace, forcing both coordinates zero. The result is independent of the selected finite scalar observation interval, reference −I completion, and ensemble subsequential positive spectral limit at the physical threshold. One can smooth these paired preparations and adjoin the range of the smooth dilation constraint as before to give a dense invariant ordinary rigging domain.

## Complete space and the positive realization of a specified physical reflection

The controllability theorem makes the compact-clock trace pair range exactly T⊕T. Its completion in the displayed physical norm is K⊕K of quadratures. Equivalently in the true two temporal-sign flux coordinates it has squared positive norm

    κ/(2π) (||p₊||²+||p₋||²).

This is a doubled two-quadrature **phase-ensemble** space, not the multiplicity assertion for an individual self-adjoint original Hamiltonian. It is useful precisely because the choice of physical domain can now be represented by an ordinary positive projection in an uncalibrated complete source quotient.

For any preselected regular reality-compatible U, the strict matched trace graph is p₋=U p₊. In its positive completion the exact orthogonal projector on that graph is

    P_U(p₊,p₋) = (1/2)(p₊+U*p₋, U p₊+p₋).

This is self-adjoint and idempotent since U is unitary; the strict graph scale is preserved by regularity. The resulting graph norm is κ/π ||p₊||². Thus every incoming physical flux coordinate is realized by a normalizable positive-rigging class in the ensemble with its own exact chosen matched reflection. Its scalar-time wave is the uniquely determined *actual* original homogeneous solution with both specified traces. Taking a geometric observable measured on that wave, for example local gate position/volume and the two-component positive scalar readout, uses the concrete matched propagator for the chosen U, not the two auxiliary phase-companion probe labels themselves. The positive source-quotient preparation is not a proof that one lone compact source which lies in ran A_U has nonzero bare δ(A_U) norm; indeed its bare norm in that individual domain can vanish. The extra preparation and phase-ensemble operation is essential to this construction.

Lean 4.37.1 LQCExponentialCompleteCausalPhaseEnsemble.lean certifies the exact rotating-block cancellation, genuine two-sign norm conversion and unrestricted unitary matched-graph projection identities. Global operator measure, finite-clock control and convergence for arbitrary strict compact-clock inputs are analytic.
