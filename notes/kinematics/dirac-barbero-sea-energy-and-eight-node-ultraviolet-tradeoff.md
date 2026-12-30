[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# UV Fock audit of the actual Dirac-hopping defect: finite false number, logarithmic true energy, and an on-site repair tradeoff

Take the same exactly flat torsion-free Kasner/Milne torus slice at a=1 and its two candidate *instantaneous* massive Dirac generators. Write b=γk/2≠0, m>0. The standard geometric half-density Hamiltonian is H₀=α·p+mβ; the h→0 limit of the bare real-Barbero spatial hop is H_b=H₀−bγ⁵. The single p=0 error of the previous note is not the whole issue. On a fixed compact three-torus the two instantaneous Dirac-sea Fock representations are equivalent yet the bare-A sea has infinite physical normal-ordered instantaneous energy: precisely a logarithmic UV divergence. On the *original*, even periodic centered lattice, the universal log coefficient can be counted at all eight Brillouin nodes. A constant correction that cures the geometrically physical node doubles, rather than cancels, the whole-lattice coefficient. An intrinsic parallel-transporter neighbor correction removes the actual logarithmic term at all nodes.

This is a comparison of the specified background spectral seas on the same slice, not a statement that either instantaneous sea is the full Minkowski/Hadamard vacuum on an arbitrarily changing slice or that a covariantly renormalized stress tensor has been computed. The previous physical rest-sector time-evolution check is independent. No dynamical LQG fermion operator was postulated here beyond the explicitly tested graph hop.

## Continuum projector angle and a physical one-species lower bound

For momentum magnitude P=|p| and helicity s=±1 the two reduced chiral Hamiltonian vectors have squared lengths E²=m²+P² and F_s²=m²+(P−sb)². Their dot product is D_s=m²+P(P−sb). The positive-energy probability of the bare negative state in that helicity relative to the true mass shell is

    n_s=(1−D_s/(E F_s))/2
       =m² b²/[2 E F_s (E F_s+D_s)].

The numerator identity (EF_s)^2−D_s²=m²b² is exact. For m>0 the denominator is positive. In particular n_s=m²b²/(4P⁴)+O(P^−5) for large P. In the finite-volume continuum ∑_(p,s) n_s therefore converges in three spatial dimensions. The usual fermionic Hilbert–Schmidt polarization criterion ([Shale and Stinespring](https://iumj.org/article/1579/)) allows the two sea representations to be implemented in the same Fock space; that is *not* finite energy. Relative true normal-ordered energy per helicity is 2E n_s, including the particle and hole energy without double counting. Up to a large physical momentum cutoff Λ, per unit proper volume,

    energy_b(Λ)/Vol = [m² b²/(2π²)] log(Λ/Λ₀)+O(1).

The factor follows from summing the two helicities and integrating the leading m² b²/P³ with d³p/(2π)³. For a fixed rectangular torus the difference from the logarithmic shell integral is bounded by comparing reciprocal-lattice cells away from the origin. Λ₀ is any fixed positive scale. Thus this wrong sea is a normal state but outside the form domain of the physical normal-ordered energy. This distinction already holds for a single continuum Dirac species, independently of lattice doubling.

## Return to the actual finite periodic graph, not merely independent formal doublers

Compare H_{Γ,h} and H_{A,h} on precisely the same periodic cubic lattice and spin structure at this slice. Let z_i=hp_i, P=|(sin z_i)_i|/h, θ=γkh/2, b_h=sin θ/h. Optional on-site correction +λb_h γ⁵ parameterizes λ=0 (bare) and λ=1 (physical zero-node repair). Write first the simplified *ideal comparison* with the same kinetic vector as H_{Γ,h} and axial coefficient b_eff=b_h(cos z₁−λ); the actual A hop differs from this only by (cos θ−1) α₁ sin z₁/h.

Let P₀, P₁ denote the physical and compared negative spectral projectors at a fixed graph momentum. Since the physical ± branches have the same E=sqrt(m²+P²), the exact relative energy there is E tr[(P₁−P₀)²]. The ideal difference has norm ≤C/(1+P)² by the helicity formula uniformly in bounded b_eff. The difference of the *true A projector* from the ideal one is ≤C h²: the perturbation is O(h²P), and the Dirac gap from zero is bounded below by c(1+P), using m>0 and bounded axial coefficient. Consequently replacing the ideal energy by the true A energy changes the total by at most

    C sum_p E [h²/(1+P)²+h⁴]/Vol = O(1).

For the cross term, sin z has isolated simple lattice zeros and 1/|sin z| is locally integrable in three dimensions; equivalently group the discrete points into shells around each of the eight nodes. The square term uses E=O(1/h) and O(h^−3) points. Low finite-P shells are harmless. Thus none of the logarithmic coefficient has been lost in approximating the actual finite polarization directions.

For the ideal per-mode energy the exact helicity expression has the uniform expansion m² b_h²(cos z₁−λ)²/P³+O((1+P)^−4) away from a fixed small-P zone. Its summable remainder contributes O(1) per unit volume, including as h varies. Near a Brillouin node z⁰∈{0,π}³ on the periodic z torus, |sin z|=|z−z⁰|(1+O(|z−z⁰|²)), and cos z₁=ε₁+O(|z−z⁰|²), ε₁=±1. The corrections integrate to finite terms, and the lattice logarithm is the ordinary ∑_|n|≤1/h |n|^−3=4π log(1/h)+O(1) with spatial box measure restored. Away from these eight neighborhoods the physical-zone integral is bounded. Therefore on the full even centered lattice

    energy_(A,h,λ)/Vol
      = [m²b²/(2π²)] [4(1−λ)²+4(−1−λ)²] log(L₀/h)+O(1)
      = [m²b²/(2π²)] ·8(1+λ²) log(L₀/h)+O(1),

for fixed reference length L₀. There are four nodes at each sign ε₁. At λ=1 the physical node is correctly repaired, as are its other ε₁=+1 companions, but the four ε₁=−1 nodes instead have twice the bare axial offset and hence four times their own logarithmic energy. The coefficient for all eight goes from 8 to 16. This does not contradict low-momentum convergence: restrict to the ordinary continuum component |p|≤h^−α, 0<α<1. The bare defect alone still contributes the single-species coefficient times α log(1/h), whereas after the correct on-site repair projector differences there are O(h²), giving total O(h⁴ h^(−4α))→0. The obstruction at λ=1 for the full lattice is genuinely from the unwanted nodes.

A simple way to cancel the axial logarithm on *all* momenta of this selected vacuum is to supply b_h γ⁵ cos z₁, not a constant, via the Hermitian symmetric average of the two neighboring spinors transported back using the intrinsic Γ along the first axis. This remains internally covariant under changes of triad frame. The remaining kinetic cos θ−1 effect has bounded, not proved vanishing, whole-zone integrated energy; using the intrinsic geometric hop exactly removes that too. None of these replacements by itself removes naive fermion doubling or settles a Wilson-mass/chiral regulator on generic quantum graphs.

**Verification.** ALDiracBarberoSea.lean verifies the exact helicity Gram and positive rationalization numerator, all-node energy polynomial including its 8-versus-16 samples, and the opposite-translation trigonometric algebra of the intrinsic average. The spectral-projector bounds, compact-torus sum, Fock criterion and continuum asymptotics are analytical. This is a selected massive matter regularization test, not a rejection of full canonical gravity with fermions.
