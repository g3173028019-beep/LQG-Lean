[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Checkable resonant early-bridge criterion for the actual full ordinary E/T positive scalar operator

The real mixed first and second Euclidean steps are nonzero; the actual full ordinary Lorentzian word now has a much better near-stretched upper bound, but need not be small compared with E. It is therefore not legitimate to propagate an E-only chain and call it physical. Here give a different, checkable mechanism for a controlled real near-stretched bridge: isolate a bounded positive resonance of the genuine full Lorentzian matrix, retain all its diagonal block effects and the true Euclidean off-diagonal transfer, and eliminate the actual nonresonant complement using its spectral gap. The relevant error is the square of the actual off-block coupling divided by the gap, NOT the norm of the large full Lorentzian word. The same criterion extends to a compatible full unit-lapse rigging if the actual outward finite-chart matrix residual is sufficiently small. This provides concrete next finite matrix tests; their successful realization through the entire stretching-to-regular path is open.

## Actual raw parity and resonance matrices

In the genuine non-erasing independent-arc chart, a single ordinary E word changes actual history parity and a two-arc ordinary T word preserves it (including their adjoints). Volume wings preserve that parity. Thus the full actual squared-frequency matrix is A_j=−2 W H W/Λ_* = T_j+E_j with T_j=−2 W H_T W/Λ_* parity-even and E_j=−2 W H_E W/Λ_* parity-odd, where Λ_*>0 is a fixed reference squared-frequency scale. Any real retained chart must retain this parity and use the true angular channels and volume operators, not a selected two-channel model of the original T. Use a finite fixed-depth chart at a given j initially. In the fixed physical ell limit, eta=ell²/j, the relevant scalar phase is exp(−iφ√Λ_* sqrt A_j/eta).

The actual near-stretched analysis controls all fixed-depth E local blocks, but T_j may grow as j³. Choose P_j a spectral projection of the actual T_j (for instance a bounded frequency cluster in both parity sectors), Q_j=I−P_j. Set the genuine matrices

    D=P A_j P, C=Q A_j Q, F=Q A_j P=Q E_j P,
    m=||F||.

All of D,C,F are exact blocks of the complete ordinary finite chart; in particular C already includes E_QQ. Require the checkable spectral conditions

    a I≤D≤b I,  spec(C)⊂(−∞,−G] ∪ [G,∞),
    fixed 0<a<b<∞, G→∞, m²/G→0, m/G→0.

For a P defined by a genuine Lorentzian spectral cluster, the C-gap can alternatively be verified by the actual T_Q spectral gap minus ||E_QQ|| (Weyl). No positivity of T alone or of every raw Lorentzian branch is assumed. Both parity sides may have very large nonresonant eigenvalues of either sign. These conditions concern actual matrices accessible on the chosen bounded-depth magnetic/graph blocks; old source volumes and T norms alone cannot verify them.

## Uniform controlled true positive block with no large-spectrum-norm penalty

Fix a contour surrounding [a,b] strictly in the positive real half-plane, with fixed distance to [a,b]. On that contour ||(C−z)^(-1)||≤C_0/G. The genuine finite Schur complement is

    S(z)=D−z−F*(C−z)^(-1) F.

It differs from D−z by O(m²/G), so it is uniformly invertible for large j. The same is true when F is replaced by tF, 0≤t≤1. The enclosed actual spectral projection P' of A_j has the same rank as P by this continuous deformation; its eigenvalues remain in a fixed bounded strictly positive interval. Its QP' block has norm O(m/G) directly from the block resolvent −(C−z)^(-1) F S(z)^(-1) in the contour integral. Equal ranks imply ||P'−P||=||Q P'||, so its range is the graph of B:P→Q with ||B||=O(m/G).

The actual graph invariance is

    F+C B=B(D+F*B).

The canonical isometry U=(P+B)(I+B*B)^(-1/2) maps P onto P'. The exact compressed actual operator, with N=(I+B*B)^(-1/2), is

    U* A_j U
      =N[D+F*B+B*F+B*CB]N
      =N[(I+B*B)(D+F*B)]N.

The second equality is the graph equation, and is crucial: a naïve B*CB bound would involve the possibly enormous largest Lorentzian eigenvalue. Since D stays bounded, it follows instead that

    ||U* A_j U−D||≤C m²/G,
    ||U−P||≤C m/G.

The actual positive square-root on the resonant block and sqrt D are uniformly Lipschitz in operator norm on this fixed positive spectral interval (e.g. solve the square-root difference Sylvester equation by its exponentially damped integral). On the original finite positive scalar physical space, after the usual true rigging preparation into P' and using U for its geometry identification, unitary Duhamel gives uniformly on each fixed scalar interval |φ|≤T_*

    ||exp(−iφ√Λ_* sqrt A_j/eta) U
         −P exp(−iφ√Λ_* sqrt D/eta)||
      ≤ C [m/G + T_* (√Λ_*/eta) m²/G].

The first exponential is only on the true positive P' reducing block. For fixed ell and Λ_*, eta=ell²/j; if additionally j m²/G→0, the entire actual finite chart physical trajectory is approximated in norm on every fixed scalar interval by the TRUE resonant D evolution, despite arbitrarily large T outside P. Actual bounded geometry effects compressed from the original gravity space inherit the norm estimate by the standard difference-of-quadratic-forms inequality. This is a controlled fixed-scalar-time criterion and does not claim a uniform proper conversion without the actual rate bounds of the separate clock results.

It is particularly concrete when P contains one true even and one true odd resonant vector. Because T preserves parity, the exact off-diagonal D entry is the actual E matrix (with its true volume wings) between these vectors. If D>0 and that entry is nonzero, the exact 2×2 positive square root is (D+√det(D) I)/√(tr(D)+2√det(D)), so its transition coefficient is also nonzero. Hence such a check establishes real positive-frequency transfer without assuming T absent. Whether the actual stretched-to-regular chain has enough such genuine resonances, or instead has a parity spectral gap suppressing E transfer, is precisely a finite spectral calculation on the ORIGINAL T word. The established E-only first/second transitions do not settle it.

## A true outgoing residual test for the full rigging

A finite retained original chart is not automatically the infinite original physical theory. The same resonance can nevertheless be tested against every compatible actual raw spectral extension/dilation. Let J denote the true raw isometry and I the inclusion from the finite chart into the true graph core. The actual finite-rank resonance image W_j=J I U is in the common raw domain (the vectors have genuine finite graph support at each j). Let B_j=U*A_j U be the true finite positive resonant matrix. Compute the rectangular residual

    δ_j=|| A_ext W_j−W_j B_j ||
       =|| (A_raw I−I A_finite) U ||.

Here all squared frequency matrices have the same normalization by Λ_*. The final expression follows from the actual compatible raw-core identity. For an exact finite compression of the raw matrix this is ONLY the actual outward E/T amplitude through the retained graph boundary, on the selected resonance image with its true volume factors. It requires no estimate of the operator norm of the unknown exterior extension.

Choose real smooth compact functions f,k on R with f supported strictly positive, f=1 on the fixed resonant spectral interval and k=sqrt on a larger positive collar of that support; these choices are independent of j. The rectangular Fourier Duhamel identity for A_ext and finite B_j gives ||h(A_ext) W_j−W_j h(B_j)||≤C_h δ_j, for each h=f,k: the unitary exponentials are bounded and the true finite image belongs to the actual raw domain. Integrating the rectangular unitary difference for k gives

    ||exp(−iφ√Λ_* k(A_ext)/eta) f(A_ext) W_j
      −W_j exp(−iφ√Λ_* sqrt B_j/eta)||
      ≤ C (1+|φ|√Λ_*/eta) δ_j.

The left physical state is genuine positive-frequency rigging preparation, not an unsolved scalar state, because f has strictly positive support and k equals the physical frequency there. Its normalization tends to one when δ_j→0. If j δ_j→0, the estimate holds uniformly over all compatible self-adjoint extensions/dilations at fixed scalar time. It uses the actual outward amplitudes, not a supposition about the far boundary. Combined with the above intrinsic resonance estimate, this supplies three explicit tests for a physically controlled early bridge: bounded positive D, sufficiently large true complement gap versus the actual E coupling, and sufficiently small true graph-boundary residual. Their realization through the O(j) genuine depth needed for regular stretched geometry is not established.

Lean verifies the exact graph compression cancellation without the high-spectrum norm, the elementary positive two-state root coefficient implication and the additive error bookkeeping. The spectral/resolvent, positive square-root, physical rigging and outgoing residual arguments are analytic. No E-only history is presented as the full ordinary trajectory.

