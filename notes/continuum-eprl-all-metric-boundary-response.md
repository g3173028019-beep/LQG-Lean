[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The full metric Dirichlet response, not just the original boundary trajectory

The original four-cell EPRL observable and the physically measured twelve-cell EPRL observable now admit a classification for **all nineteen independent intrinsic boundary squared-length perturbations**. For each of these two genuine observables their *real Gaussian damping form* has exactly rank one. It is not a rank statement about the entire complex effective action, its imaginary phase, independent nonmetric boundary normals, or all continuum gravitational excitations.

Keep d=1/4, γ=4/3. The boundary graph of the ball has vertices A,B,C,1,2,3,4 and all edges except the opposite rim pairs 13 and 24. At nearby edge data s all four coarse Lorentzian simplices remain nondegenerate, all boundary tetrahedra remain spacelike, and they determine the coherent exterior normals and true boundary face areas. Consider their actual rounded, normalized, angle-tagged, squeezed spin superpositions as in packets 224/230. All internal spins and all Lorentz-group integrations are retained. For the refined twelve-cell statement only, use the positive geometry measurement of packet 230, centered on the reference flat placement. The coarse amplitude requires no internal measurement.

In vertex-lexicographic edge order (A,B,C,1,2,3,4), put
    ell=(1678,1211,−1086,−630,−1086,−630,3397,−2730,−2310,−2730,
         −2310,−1224,−2100,−1224,−2100,2520,2520,2520,2520).
For the original marked boundary curve v_r its only nonzero entry is s'_14=−1/128; ell.v_r=−315/16. For arbitrary real physical perturbation v define
    u(v)=ell.v/(−315/16).
At s=s_flat+v/sqrt(λ), the limiting modulus relative to the flat preparation is
    exp[−D u(v)^2/2],
with D_coarse in [0.001143492,0.001143493], D_refined,measured in [0.002586088,0.002586089]. Thus every nonflat infinitesimal metric input gives the same refined/coarse ratio 2.26–2.27 of *damping exponents*, not of amplitudes. All four rim rows have identical stress: opposite variations in any two rim squared lengths give unit leading modulus, even though each of them separately gives strict damping.

## Geometry of the 18 directions with zero damping

For seven actual placements in Minkowski space differentiate s_ij=(P_i−P_j)^2. The 19×28 row on (i,j) has blocks +2(P_i−P_j)^Tη and its negative. The independent replay gives R^T ell=0 in all 28 entries and the first 18 rows on columns
    0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,21
have nonzero determinant 1/6291456. Hence rank exactly 18; the affine hull of the stated anchors is four-dimensional, so the ten kernel modes are precisely the actual Poincaré motions. This persists locally: nonzero minor persists and ten geometric kernel directions persist. By constant rank, all of ker(ell) and no further directions are tangents to actual flat Dirichlet data, rather than merely eighteen formal zero vectors. Independently varying the nearby squared lengths not in this hypersurface still gives a valid *intrinsic piecewise-flat* Dirichlet metric.

## From length geometry to the genuine independent-spin sum

For each flat metric trajectory, take its real flat EPRL development in every cell, placing the inner vertex continuously at the centroid for the measured refined observable. It is a true stationary point of the *full* original spin and group system on this target orientation, has Re S=0, and satisfies the same physical readout. Its Gaussian susceptibility in this trajectory is zero: differentiating the actual critical family gives no dissipative component. Changes of exterior coherent-state phases on these paths are pure imaginary. The decaying boundary packets have width λ^(1/4), so changes of the angle tags of order λ^(−1/2) incur no limiting attenuation. Likewise the width λ^(−1/4) in the four normalized relational meters is wider than the size of the induced displacement. One may instead transport the meter smoothly with the boundary.

For arbitrary metric sources and any real linear combination, the real part of the effective boundary Hessian is nonpositive by the augmented-Hessian identity of packet 227. Boundary phase variation on the unmarked flat manifold is independent of its internal placement: each full boundary transfer telescopes to the two exterior tetrahedra and the external spinor Berry term is intrinsic to that state. Thus no unaccounted source tangent is introduced by changing the normal complement. If a semidefinite quadratic form vanishes on an 18-dimensional subspace, all its polarizations with that subspace vanish, since the restriction to an affine line through a null direction would otherwise change sign. It is consequently proportional to (ell.v)^2. Calibrating on the actual v_r using packet 228 fixes both positive constants, proving rank exactly one. This argument uses the true EPRL source response, not the replacement of its independent areas by lengths in the action. The lengths parameterize the *exterior* only.

For any fixed v the regular angular gaps and tail bounds of packets 225/230 remain uniform in the shrinking perturbations. Thus the result is a statement about real physical boundary preparations of those complete integrals. In particular (for fixed v) it does not need a speculative continuation at a fixed nonshrinking deficit.

Lean checks all 28 stress-equilibrium entries in scaled integer coordinates, the normalization and incident valences, the four equal rim stresses and the polarization step over the rationals. The rational rank minor is verified with exact Python. The geometric lift, real semidefinite form, stationary-phase justification and distinction between the two observables are analytic.
