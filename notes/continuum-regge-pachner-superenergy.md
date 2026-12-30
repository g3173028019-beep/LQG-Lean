[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Two finite sets of genuine three-vertex spin-foam experiments measure the Bel–Robinson energy and its flux

A single 3↔3 circuit detects a mesh-dependent Weyl projection and has blind polarizations. Averaging the actual response over a specific finite set of *spatial* orientations on each of two different spacetime placements gives an operational, positive curvature observable. The **difference** of the two 60-orientation mean squares is a known strictly positive multiple of |E|²+|B|² for every Ricci-flat four-dimensional spacetime, not a claim that the mean itself is Lorentz invariant. Repeating the energy readout at four finite observer velocities also recovers the signed component of the super-Poynting flux. This uses the continuum limit of the original measured, closed internal EPRL spins or the common-boundary interference of actual Pachner fillings; the 120 preparations are distinct experiments, not 120 statistically independent fluctuating regions of a postulated foam ensemble.

Bel–Robinson superenergy and its electric–magnetic decomposition are classical GR objects, with units of curvature squared rather than of material energy per unit volume; see [Senovilla, Super-energy tensors](https://arxiv.org/abs/gr-qc/9906087). The result here is the calibrated connection with these particular native summed gravitational observables, including detection of a wave for which every scalar curvature invariant is zero.

## Curvature samples from the original circuit, not an arbitrarily prescribed Weyl component

Use the six-event template, spacelike-hinge convention and common normal covector of `continuum-regge-pachner-wave.md`. Choose any orthonormal observer frame at a regular point of a smooth four-dimensional vacuum spacetime, and develop the template into physical Riemann normal coordinates at scale h. At leading normalized order the genuine geodesic squared distances have field-dependent term −h² C(y_i,y_j,y_i,y_j)/3. Thus q(C)=−Σ α_iα_j C(y_i,y_j,y_i,y_j)/3, sum over i<j. For each prepared orientation the actual three-vertex Lorentzian EPRL inner-hinge readout gives, for either triangulation,
  (225/4) ε̂_f/(h² A_f) = q(C)+O(h+1/(J h²)).
Here A_f is that template's dimensionless flat reference area, and the earlier three intensity observations remove the unknown complex stationary stiffness. In a generic smooth vacuum no even-h symmetry is presumed. Taking J comparable to h⁻³ in fixed curvature units is one common valid choice for all orientations. No lower bound on |q| is needed: at a blind polarization the same absolute error still applies. Alternatively the paired boundary-phase measurement of `continuum-regge-pachner-interference.md` reads q² directly through exp[iγ s κ q²/2] when J h⁴→s. Pick s small enough to unwrap, or compare continuously as s increases from zero. Summing these two versions of the same physical result is not necessary.

Write E_ij=C_0i0j and C_0ijk=epsilon_jkl B_li, C_ijkl=−epsilon_ijm epsilon_kln E_mn. E and B are symmetric tracefree matrices in vacuum; the chosen sign of B has no effect on the energy. For each pair set e=y_i^0 x_j−y_j^0 x_i, m=x_i×x_j with x_i the spatial position. Its true contraction is
  C(y_i,y_j,y_i,y_j)=E:(eeᵀ−mmᵀ)+B:(emᵀ+meᵀ).
Let T_E,T_B be minus one third of the alpha-weighted sums of these respective tensors, projected to symmetric tracefree parts. Then q(C)=T_E:E+T_B:B, with no null or plane-wave restriction on C. The included independent script computes those tensors from the four coordinates of all six actual points and repeats the calculation after an **active physical boost** of the measuring circuit, (t,x)↦((5t+3x)/4,(3t+5x)/4). The observer for this first comparison stays fixed. The causal and four-volume margins of the changed template remain identical by Lorentz covariance.

## A discrete symmetry average with exactly known weights

In each of the two placements rotate the entire circuit by all 60 proper rotations of an ordinary spatial icosahedron in the lab frame. On the real five-dimensional STF matrices the complexified rotation representation is irreducible: its character 1+2cos θ+2cos 2θ takes the values 5,1,−1,0,0 on the five classes of sizes 1,15,20,12,12. Its squared character average is one. Schur orthogonality therefore gives the exact finite identity
  avg_R (U:R A Rᵀ)(V:R B Rᵀ)=(U:V)(A:B)/5
for any real STF matrices and Euclidean Frobenius product. This is a finite group statement, not quadrature convergence, independence of detector noise, or an assumed Lorentz-invariant probability distribution on boosts.

Call the measured orientation means of q² X₀ and X₁. Direct coordinate arithmetic yields for the two tensors of each placement, respectively,
  |T_E,0|²=536632640625/32768,          |T_B,0|²=43194375/8,
  |T_E,1|²=2606264840015625/134217728,  |T_B,1|²=1132898903375625/134217728,
  T_E,0:T_B,0=T_E,1:T_B,1=0.
Hence 5X_i=a_i |E|²+b_i |B|². Both coefficients increase by the SAME strictly positive amount
  D=a₁−a₀=b₁−b₀=408217544015625/134217728.
The difference gives the actual limit
  W(u)=5(X₁−X₀)/D=|E|²+|B|²=T_abcd u^a u^b u^c u^d ≥0.
It is strictly positive whenever Weyl curvature is nonzero at that point and vanishes when it is zero. Finite J and h need not yield an exactly positive number within readout error. All sums involve a fixed finite number of measurements and bounded templates, so the stated absolute local O(h+1/(J h²)) field error propagates to the same order on any bounded curvature family. Rotating only the polarization within a flat tangent estimate, without physically comparing the two boosted and rotated measurement geometries, would not prove this claim. The exact positive sign is a prediction of the two calibrated experiments; no phase sign was selected from their data.

A single finite-orientation mean is not proportional to the vacuum scalar C_abcd C^abcd: here a₀−b₀=359708480625/32768≠0, while both coefficients are positive. Once W is known, the same measured X₀ gives |E|²=(5 X₀−b₀W)/(a₀−b₀) and |B|²=W−|E|². Therefore the signed scalar C_abcd C^abcd=8(|E|²−|B|²) is also accessible without identifying individual tensor components. The two orientation averages themselves do not recover the pseudoscalar E:B. For the exact Brinkmann wave with polarization (p,c), W(u)=4(p²+c²) and C_abcd C^abcd=0. Measuring only a scalar polynomial in the curvature would miss this entirely.

## A signed local radiation flux, not a flux inferred from the field being a plane wave

For any unit spatial direction n in a fixed lab frame define u_s=(u+s n)/sqrt(1−s²), |s|<1. This time perform BOTH sets of orientations in the REST FRAME of the new observer u_s. The invariant interpretation of the preceding result measures W(u_s). In four-dimensional vacuum the Bel–Robinson tensor T is totally symmetric. Consequently P(s)=(1−s²)² W(u_s)=T(u+s n,u+s n,u+s n,u+s n) is a quartic polynomial, with no stationarity or radiation-zone assumption. Set K(s)=[P(s)−P(−s)]/(8s). Then K(s)=T(u,u,u,n)+s² T(u,n,n,n). For any two distinct positive subluminal speeds (e.g. 1/3 and 2/3),
  T(u,u,u,n)=[s₂² K(s₁)−s₁² K(s₂)]/(s₂²−s₁²).
This cancels the third spatial moment rather than mistaking it for a flux turning over at finite speed. In the (-+++) convention the physical future super-Poynting current is −T^a_bcd u^b u^c u^d; its spatial component along n is thus minus the extracted component. For the exact plane wave traveling in +x its magnitude equals W, with positive outgoing flux, as follows independently from the type-N form T=4(p²+c²)(dt−dx)^{⊗4}. On a general vacuum no equality of flux and density is assumed. This is a local curvature/superenergy observable; it is not a Bondi luminosity or an exact quantized stress tensor in the unconditioned EPRL path integral.

The Lean leaf checks the exact two-boost calibration, finite character trace, energy and signed flux arithmetic. The stock rational script rebuilds the physical electric/magnetic templates directly. The null-spacetime and stationary spin-foam identifications are analytic, not asserted as end-to-end kernel results.
