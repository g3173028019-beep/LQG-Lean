[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A matter channel may converge while coherent geometry retains a divergent relative phase

The preceding geometry-controlled matter result removed a geometry-dependent scalar normal-order phase only in the *reduced matter density*. Here we calculate it on actual homogeneous three-dimensional AL real-geometry backgrounds, show an explicit two-branch experiment where the reduced matter channel converges but the relative gravitational phase does not, and derive why the leading vacuum energy for this coordinate lattice regulator is not removable by a single volume counterterm across shape changes. This addresses an actual coupled-geometry renormalization gap rather than a mere warning; it still does not choose or derive the physical nonlinear Hamiltonian counterterms.

## Actual three-dimensional lattice vacuum asymptotic

For the frozen homogeneous metric coefficients a_i, period-one cubic torus h=1/N, real massive scalar m>0, define
     F_a(θ)=4 Σ_i a_i⁻² sin²(θ_i/2),
     E_h(a)= (1/2) Σ_(k in lattice band) sqrt(m²+h⁻² F_a(kh)).
Here E_h is the actual conditional matter ground energy at those measured AL area/volume coefficients (up to the negligible true graph-decoration flux adjustments discussed below). The leading divergences and log term are
     E_h(a)=h⁻⁴ C₀(a)+m² h⁻² C₂(a)
              − (m⁴ a₁a₂a₃)/(32π²) log(1/h)+O(1),
     C₀(a)=1/[2(2π)³]∫_BZ sqrt(F_a(θ)) d³θ,
     C₂(a)=1/[4(2π)³]∫_BZ F_a(θ)^(-1/2) d³θ.
Both integrals are finite. This is an expansion on the actual periodic lattice, not a replacement of the small momentum dispersion over the entire band.

To bound the finite-size sum−integral term uniformly O(1), apply Fourier period sampling to f_h(θ)=sqrt(F_a(θ)+m²h²): as a uniformly compact positive metric family, this has a single smoothed conical singularity at θ=0. A smooth dyadic shell r≥h about zero has derivatives of order p with L¹ bound C_p r^(4−p), while the remaining core r≤O(h) has the same bound with r=h. Away from zero all derivatives uniformly bounded. Integration by parts on each localized shell gives min(C r⁴,C_p |k|⁻ᵖ r^(4−p)), and summing with p>4 split at r=|k|⁻¹ gives |fhat_h(k)|≤C |k|⁻⁴ uniformly. Thus the periodic Riemann average differs from the exact integral average by Σ_(l≠0) fhat_h(N l)=O(N⁻⁴), since Σ |l|⁻⁴ converges in three dimensions. Multiplication by h⁻⁴ leaves O(1). The same argument controls smooth fixed metric variations if required. For the integral expansion, outside a small p-ball around zero Taylor expand sqrt(F+a_mass), and inside transform θ_i=a_i p_i, so F=|p|²+O(|p|⁴). The second-order mass term −m⁴h⁴/(8 F^(3/2)) integrated on mh<|p|<const gives −m⁴h⁴·4π a_prod log(1/h)/8; higher remainders on the same region and the omitted core are O(h⁴) after subtracting the first two terms, and replacing F by its quadratic part in the divergent coefficient adds only O(h⁴). This gives the stated log coefficient.

At fixed spatial volume a_prod=1, put a=(e^σ,e^(−σ),1). The leading coefficient C₀ is an even, strictly convex function of this shear, not a volume multiple. Write X=e^(−2σ)4 sin²(θ₁/2),Y=e^(2σ)4 sin²(θ₂/2), Z=4 sin²(θ₃/2). Then
 d²/dσ² sqrt(X+Y+Z) =
  [2(X+Y)(X+Y+Z)−(Y−X)²]/(X+Y+Z)^(3/2)
  =[(X+Y)²+4XY+2Z(X+Y)]/(X+Y+Z)^(3/2)>0
almost everywhere. Lean checks the exact numerator; integration is justified by an integrable uniform bound near θ=0. Thus C₀(σ)>C₀(0) for σ≠0 although physical volume is identical. No scalar coefficient depending only on h multiplying the total volume can cancel this leading vacuum energy for all these homogeneous shapes. This is a regulator-specific coordinate cutoff obstruction, not a general assertion that a covariant cosmological counterterm is impossible. The universal logarithmic mass term *is* proportional to actual physical volume, which highlights the distinction.

## Actual conditional phase on a fixed matter vacuum

A different quantity enters the previous matter-channel estimate: after normal ordering around a fixed background vacuum, c_G=(1/4)Tr(M_p+M_q), not necessarily the conditional ground-energy shift. It can be measured as a relative phase even where the scalar excitations from a changing geometry disappear. At isotropic a=(1,1,1), compare a'=e^σ a (all three directions). With our fixed background normalized q,p coordinates, the exact kinetic coefficient scales e^(−3σ), gradient e^σ, and mass e^(3σ). Thus modewise (write ω=ω_h(k) in the reference background)
   c_h(σ)=1/4 Σ[
       (e^(−3σ)+e^σ−2)ω
       +(e^(3σ)−e^σ) m²/ω ] .
This exact decomposition from actual A_e²/V and V is Lean-checked. Since Σω=2C₀(1)h⁻⁴+O(h⁻²) and Σ 1/ω=O(h⁻²), choose σ=λ h³ with fixed nonzero λ. Then
        c_h(λ h³)=−λ C₀(1) h⁻¹+O(h).
Meanwhile the geometry difference δ=O(h³) gives actual pair-creation/number-changing bound O(δh⁻⁵/²)=O(h^1/2) on every fixed finite-particle matter state. Consequently both branches yield the same limiting reduced matter evolution, but the conditional relative geometric phase is highly nontrivial.

For comparison volume-preserving shear changes only gradient coefficients at a=(1,1,1). Its phase is exactly
 c_h^shear(σ)=(cosh(2σ)−1)/6 Σ(ω−m²/ω),
which is quadratic rather than linear at the symmetric shape; this is why use the isotropic nearby branch for the following clean decoupling example.

## Actual coherent two-geometry AL experiment and phase nonconvergence

Prepare the previous true globally Gauss-invariant AL packets ψ₀,h and ψ_σ,h on the same decorated full grid for the two homogeneous spatial coframes, with their compatible true Kasner extrinsic curvatures. The mild root decoration changes only O(1) connection edges by O(h⁴); the additional graph Gauss residual O(h⁶) has minimum correction ℓ² norm O(h⁵), so relative flux correction ℓ² norm O(h³), and summed relative area/volume corrections O(h^1.5) by Cauchy–Schwarz over N³ edges/nodes. This produces only O(h^.5) error in the vacuum phase sum (each relative local coefficient contributes at most C/h, as follows from the reference oscillator diagonal mode contractions). It does not contaminate the leading c_h(λ h³). Both physical background total volumes differ by 3λ h³+o(h³) because the same summed relative corrections contribute h³·O(h^1.5)=O(h^4.5) to total volume.

Take η=o(h¹⁶) (or narrower if desired), so the previous actual normalized geometric moment residual e_h=√η/h⁴=o(h⁴). This is enough to make the wavepackets asymptotically orthogonal by the separated total-volume concentration (width o(h⁴) while centers differ ≍h³). It also controls the phase fluctuations: the exact c_G function is Lipschitz in each actual relative spectral geometry coefficient with constant C/h on a fixed good window. The bound follows from the local kinetic, mass and gradient terms of H_G evaluated in the homogeneous vacuum, each expectation bounded by C/h. The good-window probability tends to one via uniform moments; the total absolute relative uncertainty summed over graph entries has expected size O(h⁻³ e_h)+O(h^1.5). Therefore the difference of actual vacuum phases within either packet from its nominal c_h(σ) tends to zero in probability (expectation bound O(h⁻⁴e_h)+O(h^.5)→0). Bounded phase factors then converge in L² on the state. Meanwhile one may choose a common conditional matter window of width O(h³) around the reference homogeneous metric, sufficiently large to contain both branch centers; union errors from packet uncertainty and the decoration are controlled, and the exact relative oscillator bound gives O(h^.5) propagation discrepancy. For the few decoration fluxes exceeding a tiny sub-window the uniform O(h³) correction still holds, so the broader O(h³) window is valid.

Prepare (ψ₀,h+ψ_σ,h)/sqrt{2} with ordinary matter vacuum or any fixed finite-particle matter initial state, normalizing by its actual norm. The full actual controlled unitary at fixed t yields, up to o(1) joint norm after the common background scalar evolution and vacuum reference phase,
      [ψ₀,h + e^(−it c_h(λh³)) ψ_σ,h]/sqrt{2} .
As h=1/N, the relative factor is e^(i t λ C₀(1) N + O(1/N)). For tλ C₀(1) not a multiple of 2π it does not converge as N→∞, whereas the reduced matter density converges to the same continuum vacuum/free evolution on both branches. This is a concrete physical relative phase between two asymptotically distinguishable actual geometric AL packets separated by a vanishing metric difference, not merely a divergent overall scalar energy on a fixed background. It can be removed mathematically by inserting the geometry-dependent normal-order counterterm, but that alters the gravitational generator. A true gravitational Hamiltonian renormalization must say which geometric term is allowed and how it is calibrated; the coordinate-band leading shape dependence shows why a volume-only prescription is not automatically enough.

**Grade:** Lean verifies exact conditional isotropic phase simplification and the shear second-derivative numerator. The periodic sum-integral estimate, mass-log subtraction, actual full-geometry superposition and scalar decoupling estimates are analytical. This is a real controlled matter/geometry phase problem in the specified frozen-geometry regulator, not a statement of a full coupled anomaly or its solved counterterm.
