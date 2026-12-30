[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact increasing-row axial Gauss reduction of the ORIGINAL cubical graph, and the remaining longitudinal Brown derivative issue

The previous positive Brown invariant period-two examples have only a fixed number of independent rows as the mesh refines, while the genuine off-axis fast sector rules out generic unfiltered Brown stability even for analytic-convergent data. A candidate intermediate genuinely smooth inhomogeneous sector is invariance under the two transverse translations and the simultaneous proper spatial/internal quarter-turn about the longitudinal axis, allowing ALL n longitudinal rows. Here its Gauss reduction can be done exactly, including the transverse off-diagonal connection forced by the longitudinal triad derivative. This gives a concrete correct finite-dimensional phase space on every increasing mesh and the matching full plane continuum constraints without silently setting the spin connection or the vector charge to zero. It identifies why this reduction does not by itself yield a one-derivative Brown stability proof.

## Genuine rotation fixed locus and exact canonical chart

Use n³ cubic material torus, positive-edge convention, μ=1/n and original log-holonomy canonical cell coordinates (A_i,j_i) constructed from the Darboux dexp correction, so the physical local symplectic potential is a constant times μ³ Σ j_i·δA_i. Internal rotation of a transverse edge with endpoints in the same material row acts by constant conjugation of its log coordinate and the same dual rotation of the actual j_i; reversing a link acts on the canonical pair by (A_i,j_i)→(−A_i,−j_i), which follows directly from inversion of the local logarithm and cotangent pullback. These facts concern the canonical chart, not an approximate projection of its raw source flux.

Impose invariance under translations in y,z and simultaneous proper spatial/internal quarter-turn about x. This is an EXACT fixed locus of original full finite graph covariance; its invariant Hamiltonian flow preserves the locus. Label rows r∈ℤ/nℤ. The quarter-turn squared maps the positive y edge to the negative y edge (corresponding row unchanged), and internally rotates y,z by π while fixing x. Hence its transverse A_y,j_y have NO x component, and similarly for z. A_x,j_x are invariant under the whole quarter-turn, and therefore purely longitudinal. Let R be the ninety-degree map in the yz internal plane. Write

    A_x(r)=a_x(r) e_x,       j_x(r)=p(r)e_x,
    j_y(r)=J(r) e(χ(r)),     j_z(r)=J(r) R e(χ(r)),
    A_y(r)=a(r)e(χ(r))+b(r)R e(χ(r)),    A_z(r)=R A_y(r),

where e(χ)=cosχ e_y+sinχ e_z and J>0 in the chosen regular patch. No assumption that A_y is collinear with j_y has been made. The common norm J and arbitrary azimuthal misalignment b are forced only according to the indicated group covariance, not set by hand. This is a phase-space chart for a plane-rotation fixed locus with genuine n independent rows, not a fixed period-two or Fourier projection. The internal reference gauge rotation about e_x remains.

Here the finite graph canonical potential (divide out the common transverse multiplicity n² and fixed original Poisson coefficient) is

    Θ = μ³ Σ_r [p_r δa_x,r + 2J_r δa_r −2J_r b_r δχ_r].

Indeed j_y·δA_y=J(δa−bδχ) and the z term is identical. Let local gauge (g_r=exp(θ_r τ_x)), common on the whole transverse row. The x holonomy transforms by g_r h_x(r) g_(r+1)^-1 and all three factors commute about x, so locally the exact logarithm transforms a_x,r→a_x,r+(θ_r−θ_(r+1))/μ. This is exact on the regular log branch for the infinitesimal moment. Simultaneously χ_r→χ_r+θ_r while a,b,J,p are unchanged. Substituting into the original cotangent one-form gives the residual Gauss moment at each row, in its common calibrated units,

    G_x,r=(p_r−p_(r−1))/μ −2J_r b_r.

The other two Gauss components vanish identically by the proper quarter-turn invariance of the local covariant moment vector. These are the ACTUAL discrete Gauss equations in this Darboux symmetry chart, derived directly from the lattice gauge action, not the continuum Gauss equation sampled as an approximation. The sign of b can be reversed by reversing the chosen rotation convention; keep the above fixed.

Choose the row gauge χ=0, with the corresponding gauge-invariant longitudinal connection

    ā_x,r=a_x,r+(χ_(r+1)−χ_r)/μ.

The exact Gauss solution is (b_r=D^-p_r/(2J_r)), where D^-p=(p_r−p_(r−1))/μ. Substituting into Θ in terms of ā_x yields an additional frame-angle coefficient (D^-p−2Jb), which is exactly zero on the solved Gauss slice. Therefore the TRUE reduced canonical potential is

    Θ_red=μ³ Σ_r [p_r δā_x,r+2 J_r δa_r],

times the common transverse multiplicity and original coupling. The reduction is nondegenerate for arbitrary regular J>0; (ā_x,p) and (a,2J) are genuine physical canonical pairs. There is no hidden additional off-diagonal degree of freedom or residual χ moment. The off-diagonal transverse connection b is, however, a REQUIRED derived quantity, not generally zero. In particular a diagonal ansatz with b=0 and varying p would violate the actual Gauss constraint. This exact incoming difference correction is physically different from freezing an internal frame while varying all longitudinal triads.

Any correctly computed original symmetry-restricted Hamiltonian (Gaussian signed sum or Brown positive local root) therefore induces a true finite-row Hamiltonian flow on these coordinates. To compute it, one must still evaluate the full ORIGINAL local density and both Lorentzian K insertions before reducing any bracket that is not itself invariant under the fixed-locus symmetry. One cannot simply replace a local noninvariant term by its row average within the derivation of K or its individual vector components. The global invariant bracket may be reduced, but these cautionary local observations are important for a future explicit axial lattice stability calculation. No new reduced Hamiltonian formula is asserted merely from the kinematic Darboux map.

## Correct continuum plane variables and full scalar/vector density

In the physical continuum limit of this canonical chart, the source physical triad coincides with the dexp-normalized densitized variable at leading resolved scale. On the solved frame write p=B², J=A B for positive physical plane metric scales A(t,x),B(t,x), so

    q=A² dx²+B²(dy²+dz²),    B=√p, A=J/B, √q=J B.

The same Gauss solution fixes the transverse compatible spin connection (W=B'/A=p'/(2J)) with the stated orientation, and the longitudinal compatible connection is zero. Write the true extrinsic expansion rates Θ_x=ā_x/(β A) and Θ_y=Θ_z=a/(β B) in the usual AB sign convention. The three-dimensional curvature of the plane warped metric is

    R^(3)=−4 W'/(A B)−2W²/B².

This follows by using physical radial distance dl=A dx, then its two transverse sectional curvatures −(d²B/dl²)/B=−W'/(AB) and the transverse sectional curvature −W²/B². The exact signed scalar normal material energy density weight (mathfrak m=√q E_{m normal}) is therefore

    2g 𝔪 = −4 B W' −2J W²/B
             + (4 B ā_x a +2J a²/B)/β² − 2Λ J B.

The first term W' contains the SECOND material derivative of p through W=p'/(2J); it is not safely removable from the LOCAL scalar root. The normal momentum density uses the actual covariant divergence minus gradient of the trace,

    ∇_i Θ^i_x−∂_x trΘ
        = 2[(B'/B)(Θ_x−Θ_y)−∂_x Θ_y]
        = (2/(β B))(W ā_x−a').

The φ-independent transverse normalization derivative cancels exactly, including the contribution of the varying B in Θ_y. Hence in the convention ∇Θ−d trΘ=−g j the coordinate density (P_x=√q j_x) is

    g P_x = (2J/β)(a'−W ā_x),   P_y=P_z=0,
    q^(xx)P_x²=(p/J²)P_x².

This provides the matching precisely reduced continuum constraints for both physical dust choices. It agrees with the earlier genuine strongly nonuniform exact plane solution when B is spatially homogeneous (W=0), a spatially homogeneous, and J=A B varies: then P=0 and the scalar extrinsic terms give the exact orthogonal dust density already solved. For a general plane tilt, zero J-current must not be inferred just because two transverse directions are equivalent.

## Why the new exact reduction matters but does not yet prove axial Brown stability

The result retains all smooth longitudinal degrees of freedom and isolates precisely what remains in the true reduced dynamics. In the signed Gaussian total integral the local term B W' can be integrated by parts, and the original general finite-stencil proof already performs the correct analogous transposition. For Brown the local physical root contains sqrt(𝔪²−q^(xx)P_x²) BEFORE summing. Inserting the exact Gauss solution b=D^-p/(2J) into local connection clovers generates finite differences of this quantity; the corresponding continuum scalar genuinely contains W', and its nonlinear root coefficients are not fixed lapse weights. Thus the plane reduction does not automatically eliminate the extra exterior derivative loss. The dangerous OFF-axis growing mode proved earlier is absent from a strictly axial invariant sector, but absence of that particular mode alone is not a stability theorem for all scalar longitudinal modes or their nonlinear interactions. One needs either a correct exact axial discrete principal symmetrizer/derivative cancellation, or restricted physically justified data with controlled evolution. We have not claimed such a theorem here. The genuine exact finite Darboux reduction and explicit continuum target now give the correct starting point for that investigation without forcing b=0 or treating the classical timelike sign as an operator inequality.

**Proof scope:** stock Lean checks exact backward Gauss coefficient elimination, reduced one-form frame cancellation and continuum scalar/momentum normalization arithmetic. The true finite lattice symmetry/moment-map reduction and continuum plane tensor identities are analytical proofs. Generic unfiltered Brown stability remains unavailable in light of the existing true off-axis counterexample; the question of a stronger long-wavelength axial sector is specifically isolated rather than filled by a different theory.
