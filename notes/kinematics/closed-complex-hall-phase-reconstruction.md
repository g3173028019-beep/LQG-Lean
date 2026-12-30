[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Nonzero flux as well as curvature: the physical Gauss phase orbit from actual readouts

## Preparation and the question that a complex label alone does not settle

Use smooth shrinking circles as in shrinking-hall-loops-resolve-curvature.md, with finite positive metric-heat widths a_i ε⁴ in a finite shared-vertex bouquet. Finite-graph polar Hall labels are allowed to be genuinely complex: in the tangent limit write their coherent annihilation eigenvalues as ζ_i=x_i+i a_i p_i. Here x_i is the rescaled real log holonomy and p_i is the real, scaled source-frame electric momentum. This is a finite graph polar label, not an assertion that edge polar labels are holonomies of a single globally smooth *complex* connection. The convention for complex conjugating a holomorphic evaluation label versus its Riesz ket can reverse the sign of all p_i; we fix it by requiring P_i=−2i∇_Y and the phase +i⟨p_i,Y_i⟩/2 below.

The actual neutral Gauss-projected tangent wavefunction now differs from the real-center calculation:
  f(Y)=const ∫_(SO3) exp[−Σ |Y_i−R x_i|²/(4a_i)+i Σ (R p_i)·Y_i/2] dR.
This follows by analytic continuation of the genuine compact heat kernel with imaginary displacement O(√t). Locally its leading Euclidean Gaussian is entire in this displacement; relative bounded imaginary displacement leaves the real Gaussian pressure at infinity. On SU(2) one can equivalently use the periodized Gaussian divided by sinθ to obtain the uniform finite-derivative limit. A fixed phase independent of R does not matter. The neutral projected state is nonzero (its integral in Y has a nonzero R-independent Gaussian Fourier value). These are critical kinematical graph readouts; in fixed Planck units this is not a continuum classical limit for the full gravitational dynamics.

The actual left/right endpoint Gauss balance of a single loop uses (I−Ad_(U_i)^T)L_i. With U_i=exp(ε² x_i+o(ε²)) and L_i=p_i/(2ε²)+o(ε⁻²), the first nonvanishing total balance is proportional to
       μ = Σ_i x_i × p_i = 0 .
We restrict **the input classical phase data** to this real moment level. Gauss-projecting an arbitrary unclosed polar label does not make its original real and imaginary axes uniquely observable: gauge-invariant holomorphic data live on a complex quotient. Closure is what permits independent recovery of the actual real fields below.

## A physical way to get complete complex invariants

With Y_i the rescaled imaginary quaternion of the measured loop and P_i the rescaled real source grasp, any color-invariant polynomial q obeys
   q(Y_i+i a_iP_i) f = q(ζ_i) f
by differentiating a single orbit Gaussian before averaging. Thus the **real and imaginary Hermitian parts** give measurable expectations of every pair ζ_i·ζ_j and every oriented triple det(ζ_i,ζ_j,ζ_k). For a pair these are the Wilson Gram minus a_i a_j times the true electric dot-grasp, and the symmetrized mixed holonomy/flux insertions. For three distinct loops the real part is the magnetic triple minus its three double-grasp/magnetic terms. The imaginary part consists of the three single-grasp/double-holonomy terms minus the actual triple electric grasp. Products on different loops commute. This is the same finite-graph rescaled operator convergence as in shrinking-curvature-electric-magnetic-calibration.md, valid at any fixed bounded tangent complex label. No colored vector expectation by itself is declared Gauss invariant.

If the three chosen loops each continue smoothly through a six-valent crossing with independent spatial tangents, the signed AL volume grasp is, up to its known ordering and normalization, the determinant of the three *differences* of the positive/negative half-edge angular momenta. The incoming generator on a loop is the negative transported source generator. Near identity, after the above 2ε² rescaling, the differences tend to 2P_i, giving a physical signed-volume insertion for the cubic. The standard nonnegative volume is the square root of the modulus of that signed grasp; its mean alone cannot provide orientation. At this finite critical width we emphatically do not equate its mean to a classical sharp volume.

## Inverting the complex quotient without a rank or reality loophole

Let W be the 3×k complex matrix with columns ζ_i/√a_i = u_i+i v_i, so Σ u_i×v_i=μ. The preceding measurements give the symmetric complex Gram G=WᵀW and volume minors including their phase. Let H=W†W, the desired Hermitian Gram. The exact finite-matrix identity
  G†G−H² = W†(conjugate(W) Wᵀ−WW†)W = −2i W† [μ]_× W
uses [μ]_×x=μ×x. Hence on the true Gauss level,
            H = (G†G)^(1/2)
with the unique positive-semidefinite square root. No division by an eigenvalue gap, no distinct-singular-value assumption, and no chosen common color axis are needed. In particular, entrywise
  u_i·u_j=(Re H_ij+Re G_ij)/2,
  v_i·v_j=(Re H_ij−Re G_ij)/2,
  u_i·v_j=(Im G_ij+Im H_ij)/2,
  v_i·u_j=(Im G_ij−Im H_ij)/2.
So measurements that initially supply only a *holomorphic* Gram fix every pair of the real magnetic and electric vectors separately.

Their real Gram gives all these vectors up to O(3). To get the physical SO(3) rather than an unobserved reflection, note that WW† is real under μ=0. Its complex image span_C{ζ_i} is the complexification of its real image, exactly the real span of all u_i,v_i. At real rank three there is consequently a nonzero complex 3×3 minor of W. Reflection flips the sign of that actual complex volume, and a single such measured minor decides the correct orientation. At rank zero, one or two, a reflection can already be corrected on the unused real orthogonal complement; there is no physical chirality left over. This separates the real Gauss phase orbits at **all ranks**. Off the moment level there is a simple obstruction: complex orthogonal boosts preserve all holomorphic Gram and determinant data but need not preserve the original real field strengths.

This is useful for nondegenerate finite-cell geometry: one can compute the oriented electric triad determinant, |det p| and the contracted curvature ∑_cyc x_i·(p_j×p_k) of the *specified calibrated tensors*, rather than only their separately unoriented norms. To identify these with continuum densitized-triad and magnetic-curvature components one must separately specify face areas/orientations and the physical flux-to-grasp units. For actual small transverse electric faces the classical flux is O(ε²), whereas L_i in this moment scaling is O(ε⁻²); interpreting both at once involves a joint classical/regulator scaling (effective ℏ=O(ε⁴)), not a fixed-ℏ continuum construction. Nor does the single-bouquet balance Σ x_i×p_i=0 follow for arbitrary continuum data merely from the differential Gauss equation. This calculation by itself is **not** a Hamiltonian expectation, Wheeler–DeWitt solution or quantization of an inverse-volume factor.

**Verification.** Stock Lean ALClosedHallPhaseGram, SHA-256 172a637e294763527f80f26ed3730662512e09273c53cb322750ed1a0b9a51e6, checks the exact genuine complex/real one-column contraction, induction over arbitrarily many loops yielding the matrix Gauss defect, zero-defect closure, and inversion of all real pairings from G,H. The positive-semidefinite square root, full-rank orientation identification and finite-graph semiclassical limit are mathematical arguments here. Actual magnetic/electric cubic polarizations and compact quaternion trace formulas have separate receipts in ALHallElectricMagneticCalibration and ALHallShrinkingCurvatureOrientation. Primary framework: [Hall](https://doi.org/10.1006/jfan.1994.1064) and [Bahr–Thiemann](https://arxiv.org/abs/0709.4636).

