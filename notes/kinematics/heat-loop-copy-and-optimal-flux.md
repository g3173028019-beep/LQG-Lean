[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual microscopic SU(2) loop readouts: copying a conjugacy class vs a colour frame

## Setup: all remote local tests, not just their first moment

On an actual finite AL graph take a macroscopic based cycle with product U and an independently based new small cycle L. Private chords exist after tree reduction; take the macroscopic electric test on its private chord, absent from L. Both variables then carry normalized Haar measure. Identifying their base vertices uses a chosen transport / common tree frame; only the class-only construction below works without that choice. A non-bare multiplication-module isometry is (Jψ)(U,L)=η(U,L)ψ(U), with ∫|η(U,L)|² dL=1. It specifies a fine vacuum, not a physical Hamiltonian.

Normalize the true central group heat kernel by K_s=∑_{j∈½ℕ}(2j+1)exp[−sj(j+1)]χ_j and the fluxes by iσ_a/2. Compare the two *positive* non-bare vacua
1. η_f²=K_s(U⁻¹L);
2. η_c²=H_s(U,L)=∫K_s(U⁻¹kLk⁻¹) dk=∑_j exp[−sj(j+1)]χ_j(U)χ_j(L).

Normalized Haar and positivity give isometries. Convolution transfers *every* fine magnetic matrix element Dʲ_ab(L) to exp[−sj(j+1)]Dʲ_ab(U) in the first case (individual magnetic entries are covariant, not Gauss singlets). Haar conjugation in the second retains only the normalized trace part. Yet the conditional laws of EVERY local class observable are identical. In particular for x=tr U/2, Y=tr L/2, z=exp(−s/4):
- mean z³x, second moment [1+z⁸(4x²−1)]/4 from ½⊗½=0⊕1;
- v(x)=(1−z⁸)/4+(z⁸−z⁶)x² and ∫v=(1−z⁶)/4;
- interior v(x)/s→(1−x²)/2, but v(±1)~3s²/8 by exact factor (1−z²)²(1+2z²+3z⁴)/4.

For continuous local class tests, heat approximate identity gives operator-norm convergence of the compressed multiplier. For a class threshold in the interior there is NO operator-norm convergence: its smoothed multiplier is continuous, whereas a step across a positive Haar density takes uniform essential distance at least 1/2 from any continuous function. At s↓0 the joint measures concentrate on the product-Haar-null diagonal (resp. equality of the two class angles); hence the normalized positive L² amplitudes converge weakly to 0 and have no normal vector limit. Proof: off any fixed tube the mass tends to zero, while on the tube collapse its Haar volume and apply Cauchy–Schwarz to any fixed L² test.

## The electric price at the disjoint macroscopic cut

Q(η)=∫∑_a ||X_aη(U,·)||² dU is the unscaled remote private-edge flux Casimir form; unitary changes from preceding/following edge products rotate the su(2) basis and leave this sum unchanged. For positive full heat copying,
Q_f(s)=∫|∇_J√K_s|²=−(1/4)∂_s∫K_s log K_s ~ 3/(8s).

In group polar angle r (unit S³), ∑X_a²=Δ_S³/4; the local heat density relative to normalized Haar is 2√π s^(−3/2) exp(−r²/s) (r/sin r) [1+O(s)] away from the cut, with differentiated remainder (periodized images). Under that density, E r²~3s/2 and |∇_J log K_s|²~r²/s². The complement of any fixed normal ball contributes exponentially little even to Fisher energy: the standard compact heat-kernel bound |∇log K_s|≤C/s there suffices. Primary references: [Brian Hall, Lie groups, Lie algebras, and representations/compact-group transform notes, §9](https://www.math.cinvestav.mx/~NorteSur/Taller10/notas/Hall.pdf) for SU(2) normalization (rescale time); [Turetsky, Short time behavior of logarithmic derivatives of the heat kernel](https://math.mit.edu/~rbm/abstracts/Turetsky/Turetsky.html) for uniform logarithmic derivative bounds.

For positive class-only copying, put U,L at angles θ,φ with dµ(θ)=2sin²θ dθ/π. Summing characters by Poisson gives
H_s=e^(s/4) √(π/s)/(2sinθ sinφ) ∑_{k∈ℤ}[e^(−(θ−φ−2πk)²/s)−e^(−(θ+φ−2πk)²/s)].
On compact interior θ strips, near θ the conditional φ density is e^(s/4) exp[−(φ−θ)²/s] sinφ/(√(πs)sinθ) up to exponentially small images. The score is 2(φ−θ)/s−cotθ+negligible. Since ∑(X_aθ)²=1/4, the remote energy is (1/16)∫H_s(∂θlog H_s)² dµdµ, hence conditional energy ~1/(8s). Away from the diagonal use the pointwise Cauchy–Schwarz bound |∇√(∫p_k dk)|² ≤∫|∇√p_k|² dk restricted to those L: their full heat distance is at least |φ−θ|. The same bound integrated over all L gives conditional Q_c(s;U)≤Q_f(s), uniformly, including singular central classes. Discard arbitrarily small end strips by Haar mass, proving
Q_c(s)~1/(8s),   Q_f(s)/Q_c(s)→3.

This cost Q_c(s) is the exact minimum at every s among *all* normalized fine fields giving the specified conditional law of the conjugacy class of L, not merely among amplitudes depending on θ,φ. Disintegrate L and any extra spectator degrees over φ. At each U,φ the fibre norm prescribed by the law is √H_s(U,φ). The Hilbert-space norm contraction for Sobolev derivatives bounds its derivative by that of any candidate; the class-only positive field achieves equality. The same variational argument with disintegration over L says positive full coding minimizes flux cost for its own complete matrix/polarization law. Three times as much leading electric cost is needed for the full colour data, unobservable in a single-loop class measurement.

## Normality and sharp coarse spectroscopy

More generally, a bounded self-adjoint hidden-only instrument A on the fine multiplicity space gives m(U)=〈η_U,Aη_U〉 and v(U)=||(A−m)η_U||². Multiplicativity on the algebra generated by A demands both first and second moments m,m². Then η_U must be a normalized eigenvector with eigenvalue m(U). Even in nonseparable AL, strongly measurable η_U is essentially separably valued. A separable subspace cannot contain an uncountable orthonormal set; distinct eigenvalues are orthogonal. Thus only essentially countably valued m can have sharp normal readout. In particular a diffuse macroscopic Wilson cannot. This is a different obstruction from reproducing its first moment alone.

Discrete sharp signals can be programmed in L²: η=χ₀(L) on x<0 and χ_{1/2}(L) on x≥0 makes a microscopic Casimir spectral projection distinguish the sign of the macroscopic Wilson. But a nontrivial sharp signal cannot vary with a connected *finite-energy* remote chord: for η∈H¹ in that variable, ∂m=2Re〈∂η,(A−m)η〉, hence ∑|∂m|²≤4v∑||∂η||² a.e.; v=0 forces constancy along that group variable. In particular this sharp sign switch has infinite remote Casimir energy. The same inequality with an unbiased m=x and uniformly bounded noise v≤δ² implies Q≥3/(64δ²), since ∑|X_ax|²=(1−x²)/4 and ∫x²=1/4. No assumption of unbiasedness is made for the original heat predictor.

**Formal boundary.** Stock target ALHeatLoopLocalChannel (source SHA 2137214fbe334e682144b599b45c3f32218e295c737d424c0c1d067d1270274e) checks the actual 0/½/1 response algebra, central cancellation, unit-quaternion remote derivative magnitude, and finite Gram plus sharp-eigenreadout derivative identities. Haar, Fisher, Sobolev and small-heat results above are analytic arguments, not receipts for a compiled Hilbert-valued Mathlib theorem. Does not rescue a graph-changing or dust Hamiltonian.
