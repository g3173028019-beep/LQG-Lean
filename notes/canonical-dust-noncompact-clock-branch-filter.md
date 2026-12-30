[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual noncompact Gaussian/Brown clock averages make the parity-support obstruction stable at low energy

The preceding 3^m theorem concerns exact joint gravitational zeros and counts nonzero components with no probability floor. For a **finite-resolution compact geometric preparation** there is a stronger stable result: a normalized state with a significant probability of this geometry and small first energies under BOTH original clocks cannot hide all but a vanishing tail of its probability in any fewer than 3^m parity patterns. The proof uses the actual two noncompact real proper-time evolutions, without pretending that they commute or form a two-parameter representation. It identifies a real-data filter converging to the normalizable joint vacuum, not a normalization for continuum scattering states.

Fix the original finite graph, action and m disjoint star neighborhoods as before. Let R be a fixed finite-rank geometric projection with range in the simultaneous six-half-spin star sector for all m sites. A concrete example is the whole fixed all-spin-1/2 edge block; an additional bounded total-area or sufficiently regular finite-volume cap also works if the resulting projection is finite rank. For any selected set S of fewer than 3^m LOCAL JOINT parity words on these patches let B_S be its parity projection. These projections fix allowed patterns and do not alter either Hamiltonian. On the full graph there are finitely many possible S sets, albeit astronomically many; the estimates are theoretical, not an instruction to enumerate them.

## A bounded filter entirely from the two actual clock groups

Let F=G,B and U_F(t)=exp(−it H_F/ħ) for the two true positive self-adjoint physical Hamiltonians. For any one fixed physical time width T>0 define

    A_F(T)=∫_R exp[−t²/(2T²)] U_F(t) dt/(√(2π)T)
          =exp[−T² H_F²/(2ħ²)].

The first integral exists strongly (Bochner on each vector), and the second is its exact bounded spectral multiplier. In particular 0≤A_F≤I and its 1-eigenspace is precisely ker H_F, with no aliasing of other energies. These are not signed local-volume group actions or newly postulated gravitational clocks. Use the positive palindromic contraction K_S=B_S A_G A_B A_G B_S. Its 1-eigenspace is exactly Ran B_S∩ker H_G∩ker H_B: for a fixed vector, ||A_B^(1/2) A_G B_S ψ||=||ψ|| forces equality through each of the three successive contraction bounds, first B_S ψ=ψ, then A_G ψ=ψ, then A_B ψ=ψ. The converse is immediate. By the spectral theorem K_S^N converges strongly to this actual intersection projection as N→∞. With B_S=I the construction gives the unfiltered joint normalizable zero projection. This is not an unrestricted Haar integral over two noncommuting gravity generators, nor a claim about a distributional zero-energy fiber.

By the exact local branching theorem no vector in the intersection at |S|<3^m can have a nonzero R component. Thus R times that limiting projector is ZERO, not just norm <1. Finite rank of R upgrades its product convergence to operator norm (take the adjoint and apply strong convergence uniformly to the unit sphere of Ran R). As the range of S at this fixed graph is finite, the common physical modulus

    ω(N) = max_{|S|<3^m} ||R K_S^N||  → 0

is well defined. There is no assumption of a uniform spectral gap, nor a claim that N is small or the convergence moduli are uniform over lattice sizes. Restricting R to finite rank is substantive: a bare half-star test with every remote spin unrestricted is not compact by itself.

## Stable probability lower bound for actual finite first energies

For a normal state ρ of trace one write E_F=Tr(ρ H_F), in the closed-form sense, and p_out(S)=Tr[ρ(I−B_S)]. For z≥0 the elementary inequality (1−e^(−z²/2))²≤z follows by splitting z≤1 and z≥1. Spectral positivity then gives ||(I−A_F)ρ^(1/2)||_HS≤√(T E_F/ħ). Also ||(I−B_S)ρ^(1/2)||_HS=√p_out. Telescoping I−K_S through the FIVE factors, always leaving ρ^(1/2) on the right, and then I−K_S^N through N contractions, gives

    √Tr(Rρ) ≤ ω(N) + N [2√p_out(S)+2√(T E_G/ħ)+√(T E_B/ħ)].

No bound on the energy after a parity projection or after evolving by the other clock was assumed. For any required fixed geometric probability η>0 choose a finite N* with ω(N*)≤√η/2. Whenever Tr(Rρ)≥η one obtains the uniform strict tradeoff

    √p_out(S) ≥ [√η/(4N*) −√(T E_G/ħ)−½√(T E_B/ħ)]_+.

The right side is strictly positive at sufficiently small first energies, for EVERY |S|<3^m including whichever patterns happen to have the largest probabilities. Hence no sequence of such states at fixed graph with both energies tending to zero and geometry probability bounded below can concentrate asymptotically in <3^m parity outcomes. Unlike pure support counting, an arbitrarily small added amplitude is no longer a loophole at the specified geometric resolution. The constant depends on the actual spectra and R; it is not a numerical parity-entropy bound. Existence of noncollapsed normalizable exact zeros at arbitrary parity remains open; if R has no joint vacuum overlap at all, no such energy-small family can retain finite R probability.

**Scope.** This is an analytic real-clock averaging and stability result, derived from the genuine original self-adjoint clocks and the certified local precursor CubicDustParityBranching; it adds no new Lean leaf, no time integrations were simulated, and no claim is made that the functional analysis above has been formalized in Lean.
