[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# What a comoving freely falling observer actually measures at the graph-invisible dust caustic

The previous example has a diverging actual Ricci scalar but a finite spatially integrated quadratic curvature cost. On the material worldline hitting its first non-spherical crossing one can do better than classifying scalar integrals: solve the physical geodesic-deviation experiment and determine which part of the dust continuation ceases to satisfy Einstein's equations. This is not a claim about all causal curves or all weak extensions.

**Proper-time tides.** Retain the exact axial shell and maximum dipole angle in canonical-dust-szekeres-caustic.md. Write τ=T−t, a=3k/2, U=U_*+aτ with U_*>0 and b_*=(1−d)(3k/2)+w>0. Along this single freely falling material observer,
  D(t)=R'−Rℰ'/ℰ=b_* τ U^(−1/3),       R(t)=r U^(2/3).
These are physical orthonormal-frame length factors, not just the shell-coordinate determinant. In synchronous diagonal coordinates the triad obtained by dividing each spatial coordinate basis vector by its length is parallel propagated along the unit dust time (a regular local angular chart at the pole is understood). The actual normal tidal eigenvalues are −Dddot/D in the radial direction and −Rddot/R in each tangential direction. Explicitly
  R_{0r0r}=2a/(3Uτ)−4a²/(9U²)= k/(U_*τ)+O(1),
  R_{0⊥0⊥}=k²/(2U²)=O(1),
  ℛ=8πρ=2k/(Uτ).
The numerator of ℛ is 2k b_* and the physical radial/area denominator is U b_*τ. Thus the instrumental radial tide has a logarithmically divergent proper-time integral but its double integral is finite. The spacetime cannot have a bounded-curvature continuation across this material event.

**Actual finite-size geodesic-deviation test.** Choose any ordinary pre-caustic t₀<T. Three orthogonal Jacobi fields of a freely falling congruence launched with zero separation and initial unit separation-velocity have lengths
  J_r(t)=D(t₀)D(t)∫_{t₀}ᵗ ds/D(s)²,
  J_⊥(t)=R(t₀)R(t)∫_{t₀}ᵗ ds/R(s)².
This is the true second independent ODE solution (Wronskian one before normalization), distinct from simply following the nearby matter separation D(t) itself. Put D₁=b_*U_*^(−1/3), λ=k/U_*. Then D=D₁τ[1−(λ/2)τ+O(τ²)], D^(−2)=D₁^(−2)[τ^(−2)+λτ^(−1)+O(1)]. Hence
  J_r → J_*=D(t₀)/D₁>0,
  J_r(t)=J_*[1+λτ log(1/τ)+O(τ)],
  J'_r(t)=−J_*λ log(1/τ)+O(1).
Both tangential lengths tend to finite positive values, with finite derivatives. A physical triad launched from t₀ thus has finite NONZERO limiting Jacobi volume but unbounded negative radial relative velocity. Arbitrary independent initial separation-velocity matrices just multiply the Jacobi determinant by their fixed nonzero determinant. In the usual timelike Jacobi-volume sense this material endpoint is Tipler-weak along the specified geodesic, despite true Ricci blowup and loss of the dust congruence. It is neither a harmless coordinate singularity nor a homogeneous crushing of every test triad.

**Why a bare absolute-value continuation is not another ordinary dust solution.** For formal times t=T+ε with the same radial/dipole functions, the previous exact angular margin has a negative region of material diameter of order sqrt(ε) in each of three scaled local coordinates. Its scaled material volume is of order ε^(3/2); since D changes sign there and the initial mass numerator stays strictly positive, the standard Einstein scalar density there is negative. The metric contains D², but neither squaring D in the line element nor putting an absolute value in a graph clock changes the signed Einstein identity Dρ=N>0. If one forces ρ to |ρ| while keeping those functions, the local scalar constraint is violated. With radius L of the invisible material patch the absolute negative proper rest mass on the algebraic branch is of order L³ ε^(3/2): in |ρ|dV the vanishing |D| cancels. The corresponding proper-volume measure of that labelled negative branch is of order L³ ε^(5/2), because |D| itself has size O(ε). These are material-parameter integrals off the fold, not a proposed smooth geometry through its zero or a mass budget of a new physical matter species.

No extension with changed matter, junction/entropy conditions or collisionless multiple streams is ruled out by this calculation. It says precisely why the old single-valued positive-density Brown clock and its original data cannot simply be continued by algebraic sign replacement. The exterior graph remains the common regular homogeneous evolution; it neither dictates a unique weak extension nor experiences this local instrument signal. Primary LTB/Szekeres field framework: [Hellaby & Krasiński](https://arxiv.org/abs/gr-qc/0206052), [Sussman & Bolejko](https://arxiv.org/pdf/1109.1178#page=5). Kernel verifies algebraic residue, tide, Wronskian and the signed-density obstruction; the actual differential equations, asymptotic Jacobi solution and volume-order estimates are analytical.
