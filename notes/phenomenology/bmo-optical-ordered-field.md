[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Ordered-field proof companion for the BMO physical optical and mass readouts

This companion replaces the rational arithmetic sanity check alone by universal algebraic order statements for the exact coefficients derived in bmo-asymptotic-physical-mass.md. Over any ordered field satisfying the listed stock Lean classes, for positive E,a,c,S, the denominator-cleared actual radial null contraction relation
    (S+a)^3 J = -2E²(a+c²/S)
implies J<0. Likewise the exact asymptotic readout equations 2G orb=r_S, 2G lens=r_S+a, 2G adm=r_S+2a imply the strict inequalities orb<lens<adm for positive G,a. There is no abstract assumption that J already has a sign. These lemmas are the ordered-field pointwise implications of the actual continuum derivative geometry and asymptotic readouts. The analytic derivation of those exact relations and the integrated null/lensing calculations remain in the previous note, not silently promoted to a kernel-certified spacetime differential geometry theorem.
