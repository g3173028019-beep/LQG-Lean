[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Same true source geometry and harmonic phase; one charged probe is reflectionless and one is not

This is the continuum spacetime of the independently solved all-original-edge electrovac, together with the independently converged transverse probe eigenvalues (continuum-regge-eprl-landau-refinement.md). It describes the smooth charged-scalar time evolution of that limit. It does NOT equate the complete unfiltered 4D finite-lattice retarded amplitude with a continuum one; the rigorous finite 4D toron result is in continuum-regge-eprl-toron-berry.md.

In the cosmological patch ds²=−dt²+cos²(E₀t)dX²+dY²+dZ², choose A_X=e sin(E₀t)/E₀, spatially compact X and charge probe with k_X=0, with zero X Wilson angle at the central slice. Set y=atanh(sin E₀t). Separating the j-th physical transverse eigenmode of charge b=|qB| yields the true charged Klein–Gordon equation
 ψ_yy+[α²+(β−α²)sech²y]ψ=0,   α=q e/E₀²,  β=[μ²+(2j+1)b]/E₀².
This uses two-dimensional conformal time, including the varying A_X; treating it as a neutral constant KK mass gives a different equation.

At the self-dual flux unit q² hbar=2π, the pairs (m,n)=(3,4) and (4,3) have equal total Q², hence exactly the same sourced background, torus area and quantized harmonic Maxwell phase. Fix q/E₀=5, probe rest μ²/E₀²=5, j=0. Since (e,B)=E₀(m,n)/5, the first pair gives α=3, b/E₀²=4, β=9; its frequency squared is identically 9 throughout the patch. The swapped pair gives α=4, b/E₀²=3, β=8; its frequency squared is 16−8 sech²y. It is strictly positive for all real y. Thus the difference is NOT a tachyonic artifact or a new instability of the underlying metric.

A test needing no asymptotic horizon convention: choose the canonical instantaneous positive-frequency mode at y=0, measure the negative-frequency occupation at tanh y=1/4 in that slice's instantaneous canonical oscillator basis. The whole interval obeys |E₀t|≤asin(1/4)<0.253, well inside the actual fixed-four-volume continuum solution. The (3,4) answer is exactly zero. For (4,3) the rigorously enclosed answer PER selected lowest mode is
  0.0002034641785 < N < 0.0002034641786.
The inverse observable is fixed, including the particle basis. For real canonical solutions u,v with (u,u')=(1,0),(v,v')=(0,1) at 0, Wronskian one, this is
  N=[(ω_f u−ω₀v')²+(u'+ω₀ω_f v)²]/(4ω₀ω_f),
  ω₀=√8, ω_f=√(17/2).
The actual independent Taylor recurrence at z=tanh y is
 (k+2)(k+1)c_(k+2)=(2k²−8)c_k−[(k−2)(k−1)+8]c_(k−2).
With negative terms zero, both real solutions have |c_k|≤2^k by induction. A length-92 rational sum at z=1/4 has value and z-derivative tails bounded by 2/2^92 and 8·93/2^92; multiply the derivative by 15/16 to get d/dy. This supplies absolute interval evidence, not a floating zero/inaccuracy distinction. The result is per mode; the two lowest Landau multiplicities themselves are respectively 4 and 3.

One can also examine the **chosen cosmological patch's** in/out frequency convention at y→±∞; do not interpret it as the static global AdS vacuum pair-creation rate or as behavior past the compact-circle endpoints. The exactly soluble equation has l=−1/2+sqrt(1/4+β−α²), w=(1+tanh y)/2. The incoming solution is proportional to exp(−iαy) ₂F₁(−l,1+l;1−iα;w). Its outgoing negative-frequency amplitude is Γ(1−iα)Γ(iα)/[Γ(−l)Γ(1+l)], by the ₂F₁ connection formula. Taking the norm with the Gamma reflection identity gives |sin πl|²/sinh²(πα). First pair: zero. Second pair: cosh²(π√31/2)/sinh²(4π)≈0.000480303. This patch continuation is a smooth-target result; the finite-interval readout above does not require taking these horizon limits. Independently, for transverse finite mesh replacing (2j+1)b by its true λ_(j,h), the pulsed oscillator coefficients differ by O(h²). For the continuum-base/semi-discrete transverse evolution this perturbs the first amplitude by O(h²), its occupation by O(h⁴), and preserves the strictly positive second measurement for sufficiently fine meshes by ordinary finite-time ODE stability. This is distinct from convergence of a full four-dimensional discrete gauge/matter path integral.

Source continuum-regge-eprl-flux-scattering.py; stock LQG.Continuum.ReggeFluxSwapProduction compiled-source SHA256 4e43265200d3f19d14fb2e913ee8481d7be98855570bd63c656fbecadd876f84 checks the actual two frequency profiles, rational interval end arithmetic and series majorant. Negative-frequency mixing in reflectionless one-dimensional potentials is standard, e.g. [Lagogiannis, Maloney and Wang](https://arxiv.org/abs/1106.2846) in a different (de Sitter) geometry; their global vacuum is not imported here.
