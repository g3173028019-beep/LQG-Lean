[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# No reflection law provides a uniformly stable scalar position clock through the late end

The [exact original position-clock classification](lqc-physical-clock-slice-reflection-classification.md) settles which matched two-sign states can be reconstructed at a given scalar time. We now have a result **for every fixed regular reflecting law U**, even one mixing arbitrarily many volume channels, rather than making a new reflection law for each desired node. For the physical incoming flux coordinate x∈K, ||x||=1, set τ=e^{aφ} and let Ψ_U be the true matched original wave. Then for every late lower clock bound T₀,

    inf_{τ>T₀, ||x||=1} || D^{1/2}√τ Ψ_U(φ;x) || = 0.

The vectors in this infimum can be taken in the strict graph scale Dom D^{1/2} of the physical flux, not merely in an abstract closure. Even after removing the trivial scalar prefactor τ⁻¹ᐟ², and using the **half-volume weighted position norm** in which the single-sign maps are isomorphisms, arbitrarily dark physical input states exist at arbitrarily late clocks. Plain unweighted position in K would have a trivial compact-embedding obstruction; this is not that claim. The theorem does not assert that any fixed physical state becomes dark infinitely often, or that every U has an exact position node at a finite clock.

## A boundary phase that must be spectrally unstable

Let D(z) on the normalized true number basis have entries z^n, n≥1, |z|≤1. On the circle the exact limiting node law from [the Dirichlet-cutoff theorem](lqc-future-clock-dirichlet-regulator-selection.md) is −D(e^{iθ}); θ is twice the phase dτ in that note. For every unitary U, put

    F(z)=−U*D(z),          M(z)=(I+F(z))(I−F(z))⁻¹,      |z|<1.

The operator family D(z) is analytic in norm inside the disk (uniform convergence of its diagonal derivative series on compact subdisks), ||F(z)||≤|z| and F(0)=0. The Cayley identity gives

    Re M(z)=(I−F(z)*)⁻¹(I−F(z)*F(z))(I−F(z))⁻¹ ≥ 0,
    M(0)=I.

Take any fixed nonzero vector x. The positive harmonic function Re<x,M(z)x> has a finite positive representing boundary measure μ_x of total mass ||x||² by the scalar Herglotz representation on the disk. This is not a spectral-density assumption about the full Hamiltonian; it is a consequence of its actual accumulating Dirichlet phases.

Suppose at some phase θ the bounded normal operator I−F(e^{iθ}) is bounded below by δ>0 (δ≤2). For a unit vector v put ε=||(I−F(re^{iθ}))v||. The original positive number weights give exactly

    ||[D(e^{iθ})−D(re^{iθ})]v||²
         ≤ 1−||D(re^{iθ})v||²
         ≤ 2ε  (if ε≤1),

because (1−r^n)²≤1−r^{2n} at every actual n. Thus δ≤ε+√(2ε), so ε≥δ²/8 (if ε>1 the same lower bound is automatic). Unlike merely applying continuity of inverses in operator norm, this bound is **uniform in the radial coordinate at each such stable θ**, with no assumed norm continuity of D on the circle. The radial inverse is therefore uniformly bounded; strong convergence F(re^{iθ})→F(e^{iθ}) gives strong convergence of the inverse at this fixed θ using the individual bounded inverse of the boundary normal operator. The limiting M(e^{iθ}) is skew-adjoint because F(e^{iθ}) is unitary. Its real quadratic readout hence tends to zero at every stable phase.

A nonzero representing measure cannot have this real radial limit zero everywhere: for its absolutely continuous part the normalized Poisson integral tends to the Radon–Nikodym density almost everywhere, and for its singular part the radial integral has infinite liminf at singular-measure-almost every point. For the latter statement the Poisson kernel is bounded below by C/(1−r) on an arc of radius 1−r, and differentiation of finite measures gives μ_x(arc)/arc length→∞ at singular-measure-almost every point. Thus μ_x assigns zero mass to the stable phase set. The exceptional set is Borel since the lower bound of I−F(e^{iθ}) is the infimum over a countable dense set of unit-vector norms continuous in θ. Total mass is positive. In particular there exists an actual fixed phase θ_* such that

    1 ∈ spectrum[−U*D(e^{iθ_*})].

That spectrum may be continuous or point; we do not infer an eigenvector from the positivity argument. Equivalently, there are unit flux vectors x_j with ||[U+D(e^{iθ_*})]x_j||→0. Approximate each by a strict incident vector and renormalize; regular U keeps its outgoing flux strict.

## Transfer to actual late position and a stable positive companion readout

For any one such fixed vector follow τ along a sequence with 2dτ mod 2π→θ_*. The already proved strong actual convergence U_D(τ)→−D(e^{iθ_*}) makes ||[U−U_D(τ)]x_j|| arbitrarily close to its limiting small value, at as large a clock as desired. The exact position identity is

    D^{1/2}√τ Ψ_U = D^{1/2} F_-(τ) D^{-1/2} [U−U_D(τ)] x,

where F_- maps the raw negative temporal trace to the rescaled u position. Its conjugated map on K is uniformly bounded and has uniformly bounded inverse at late τ by the actual K_{1/2} positive-mode construction used in the [cutoff theorem](lqc-future-clock-dirichlet-regulator-selection.md). Thus the vanishing infimum follows, without claiming uniformly small off-shell error for the infinite sequence of vectors simultaneously. The sequence of clock times can be chosen individually for each strict x_j.

The result has a direct positive finite-window interpretation. At the same strict incident flux and same scalar time the sign-reversed admissible law −U gives ||[−U−U_D]x_j||≥2−||[U−U_D]x_j||. Hence its true half-volume weighted position rate is bounded below, whereas that for U can be arbitrarily small. The measured positive rate integrates τ〈Ψ,DΨ〉, or dn times the actual geometric count, over a small gate about the specified time. For fixed strict preparation both waves are continuous there in this weighted norm, so their mean gated rates tend to the displayed pointwise squared readouts as the gate shrinks. For every fixed finite gate the actual [signed positive-band wave synthesis](lqc-physical-wave-from-true-signed-spectrum.md) provides normalizable approximants with strict control; no simultaneous shrinking of an unrestricted experimental energy width is asserted.

There is also a stable positive alternative inside each fixed matched theory, without changing its reflection: retain the two-component scalar Cauchy observation

    V_T x = ( D^{1/2}u(T), D^{-1/2}∂τ u(T) ),     u=√τ Ψ_U.

Its norm has a positive lower bound and a finite upper bound comparable to ||x||, uniformly at late T, by the actual two-sided Cauchy-to-trace isomorphism in X_{1/2} (interpolation of the uniform neighboring-scale evolution bounds). The physical input trace pair is (D^{-1/2}x,D^{-1/2}Ux), with squared K_{1/2} norm 2||x||² in the D scale. Hence as the weighted position becomes dark, the other component is nonzero with a uniform norm lower bound. The bounded positive Gram B_T=V_T*V_T is uniformly invertible; V_T B_T^-1/2 is an isometry onto its range in the two-component data space. Compressing the separate component/volume projections by this isometry defines a bona fide normalized positive observable measure on the chosen flux Hilbert coordinates. This is not a simultaneous sharp measurement of canonically conjugate position/momentum and does not claim that the original uncalibrated group average selects that Hilbert norm by itself.

Lean 4.37.1 LQCExponentialNoUniformLatePositionClock.lean checks the exact volume-channel radial norm inequality, the δ²/8 inverse modulus estimate, ordered Cayley numerator and opposite-phase positive response. The Herglotz boundary measure, all-volume strong phase limit, actual scalar propagation and physical POVM construction are analytic.
