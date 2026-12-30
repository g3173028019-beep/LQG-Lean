[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A fully normalized, polarization-resolved continuum response of the original geometry

The [positive-volume marker law](hll-actual-physical-volume-poisson.md) leaves its all-channel rate γ as a finite local contraction with a strict lower bound. A **local, more selective but still physical measurement** resolves four genuinely different area-and-intertwiner configurations. It fixes the rate and the coherent state of the marked geometries exactly. Only one of four symmetry polarizations is produced in the joint clock/refinement limit. This is not the claim that other, unmeasured volume channels vanish.

Use the same finite-ℏ, zero-initial-volume array of vertical fundamental Wilson lines and the same freely evolving, full signed Han–Liu gravity-plus-Gaussian-scalar source. Let N be a multiple of 32, M=N³ and take sites w separated by D=32 on the material torus. Around each use the radius-9 cubical patch with vertex w at its center. Its geometric event is specified on this patch only, with no condition at other measured or unmeasured patches at the final time.

## Four gauge-invariant marked configurations with a common exterior

In the Gauss spin-network basis, fixing the spins on edges crossing a patch boundary gives the physical interior/exterior tensor factorization
```
H_Gauss = ⨁_(boundary spins j) H_in(j) ⊗ H_out(j).
```
One sees this directly by assigning intertwiner magnetic factors to their vertices and matching the unique spin label on every crossing edge. Work in the boundary-spin sector of the initial vertical ring array. The four normalized interior templates T_q, q∈{++,−+,−−,+−}, add a fundamental horizontal xy plaquette at w, in the indicated quadrant, with the actual four-valent vertical-triplet/horizontal-triplet total singlet at the central w. The three other corners keep their original vertical singlet and acquire the horizontal singlet of the loop. All remaining local spins and intertwiners, including the boundary labels, stay as in the initial array. The central full AL volume in each template is exactly v_q>0 from [the elementary operator computation](../phenomenology/han-liu-plaquette-pure-geometry.md). All four are orthogonal and differ only inside the patch.

Define the bounded matrix units |T_q⟩⟨T_r|⊗I_out on that boundary sector and zero on the rest, tensored with the scalar identity. These are gauge-invariant material-patch geometrical observables. They need the interior and its incident boundary labels, not measurements or postselection on the outside. In particular the diagonal projectors are local spin/intertwiner tests and off-diagonals are *coherent* geometrical tests; the latter are not obtainable just by classical post-processing of four area readings. The disjoint padded patches and their incident edge sets commute. No specific laboratory implementation of an arbitrary local matrix unit is assumed.

The H component selected by this four-dimensional subspace is **completely known**:
```
P_T,w H Ψ_N = (∑_q h_q T_q) ⊗ Ψ_(exterior,w) ⊗ η .
```
Indeed the changed central horizontal half-edge forces the contributing local source to touch w. Its center is within four steps of w and its entire original support is contained within eight; all its possible extra flips, including those from either K, would be visible inside the radius-9 template. A single Euclidean corner is the only sector capable of reaching each template. A term grasping a different corner of the same plaquette has the vertical singlet, not triplet, at w and is orthogonal. Inserting the same four area/tensor changes makes precisely the old normalized exterior, independent of q. This is not an inference from a four-state truncation of H.

The quadrants use a common phase convention fixed by the proper rotations diag(ε_x,ε_y,ε_xε_y) about w, which independently reverse the horizontal coordinate signs while preserving orientation. The four rotations act freely and transitively on the quadrant labels. They preserve the signed source on its core and the entire ring array including the scalar Gaussian: reversing a vertical Wilson line leaves its fundamental character unchanged. Define each T_q by rotating the same first template. Then all four h_q are literally the same h, |h|=m, rather than four merely equal probabilities with unknown relative phases.

## Sharp rates and a phase-sensitive selection rule at finite scaled time

Let b be any unit vector in C⁴. At each sparse patch measure the projector onto the normalized geometry T_b=Σ_q b_q T_q (tensored with the exterior identity and zero on other boundary sectors). The original array is in its kernel, and
```
||P_b,w H Ψ_N||² = m² |∑_q conjugate(b_q)|² .
```
This exact full-source identity has no uncomputed background contraction. Sparse separation ensures one H letter cannot change the required central edge in two monitored patches. The local finite-range/Wick/Hermite proof of [the genuine finite-time counting law](hll-actual-physical-volume-poisson.md) applies to these bounded projectors: volume phases there are replaced by the corresponding patch phases, which still preserve the algebraic spin-network × scalar test domain and increase the source locality radius by only a fixed amount. Bounded spin-block substitutions replace finitely many fixed local spins with those of another finite template, so the uniform finite-degree word bounds remain valid. In particular under U_N(t/N^(3/2)) at fixed t, the count in a region R is Poisson with **exact limiting mean**
```
m² t² |R| |∑_q conjugate(b_q)|² /(32³ ℏ²).
```
Subregions are independent at one time in this limit. The bright combination b=(1,1,1,1)/2 carries the entire resolved rate 4m² t² |R|/(32³ ℏ²), where 4m²=(3/8)r²|β|ℏ/κ with r fixed by the five-half-spin radical. Any b orthogonal to this combination is dark: the probability of finding even one such marked geometry tends to zero for each finite t in this scaling. Each of the four directly measured constituent area patterns nevertheless has strictly positive limiting rate. A classical incoherent mixture of the four equiprobable plaquette outcomes would give the same rate in every b and cannot reproduce the actual geometric readout.

More generally allow a unitary g(x)∈U(4) on these four patch templates, identity elsewhere including the vacuum template. For any finite family of such physical tests the ordered source covariance is
```
K(g,k)=s_H²−4m²/32³+
        (1/32³) ∫ ⟨h₄, g(x)† k(x) h₄⟩ dx,      h₄=(h,h,h,h).
```
The same finite polynomial-vector spectral approximation as [for the two-time history](hll-actual-physical-volume-history.md) gives convergence of bounded free-evolution/patch-probe words to the Gaussian Fock comparison with marked one-particle space L²(T³,C⁴). No new microscopic source or pulses are needed to state the free final-time selection rule. The continuum comparison describes only these specified observations on these preparations and this fluctuation time. It neither identifies all LQG degrees of freedom with these oscillators nor gives fixed-unscaled-time dynamics.

**Formal scope.** The companion core Lean checks the symmetry-orbit permutation, equality of four bright amplitudes and exact dark cancellations (including the three nontrivial quadrant characters), plus the source/patch separation. Reduction of the true finite region in the Gauss Hilbert space and the bounded dynamical scaling limit are analytic.
