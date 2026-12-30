[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Quantitative near-common-vacuum volume obstruction at distinct cosmological couplings, without unbounded domain assumptions

The original local signed primitives depend explicitly on the cosmological coefficient multiplying the true AL volume. An earlier exact statement showed that a common exact physical zero-energy state at two distinct Gaussian or three distinct Brown values must have zero volume at every site. Here the new actual positive-form/spectral tools yield a stronger APPROXIMATE statement: low mean positive physical energies for the same state at distinct values force its actual local volume Born distribution toward zero, provided the local spin tails are tight. The proof does not assume high energy moments, exact signed constraint eigenstates, or a common unbounded operator product domain. It is a precise spectral sensitivity of the original physical clock family, not a claim that Λ changes during a single free evolution.

## True local words at fixed distinct coefficients and safe spin-domain test

Use the actual original HLL scalar C_0 (now indexing the base cosmological coefficient as zero), AL positive volume V_v, and original vector words D_a unaffected by this additive volume term. In physical units let C_l,0=C_0,0+l V_v denote the exact original local signed scalar WORD on finite-spin core D with cosmological coefficient l (including the convention-specific gravitational prefactor in l). Let C_l be its specified minimal closed scalar. For Gaussian use h_l^G=(T_l^*T_l)^(1/4) with T_l closure of C_l,0^t C_l,0; its true positive form obeys h_l^G≥|C_l| by the earlier Gaussian vacuum bridge. For Brown use its original T_l=closure[(C_l,0)^t C_l,0−Σ_a D_a^t D_a/4], and h_l^B=(T_l^* T_l)^(1/4). All statements here are about these actual closed operators and the whole physical total H_l form sum for the indicated coefficient, not any guessed sign extension.

At a chosen vertex let P_J be the exact simultaneous spin cap on a finite collar large enough to contain its whole original local signed words and AL volume. In the full finite or Haar-sector tensor product this is a local projection, commuting with gauge and V_v. The finite local capped vectors lie in the domains of each required formal adjoint (with arbitrary passive spectator vector outside the collar); on these inputs the norm of the actual original signed primitive and its formal adjoint is bounded by some finite polynomial B_J in 1+J at fixed microscopic ħ and fixed l values. This follows from the actual finite holonomy shifts, flux and volume upper bounds already used in the spin estimate, including all nested Lorentzian insertions. We do NOT require the unknown original low-energy state to be in any of these signed operator domains. Instead all testing is against the finite-spin local collar, using bounded extensions of the appropriate capped operator adjoints. For mixed states the same estimates below are Hilbert–Schmidt norm estimates on a purification, with the same local caps; use vector notation for clarity.

## Two distinct Gaussian coefficients: low mean energy controls local volume

Let ψ be an arbitrary unit state for which the actual Gaussian mean total energies at l_1≠l_2 are finite and bounded by E_1,E_2 respectively. These are evaluations of different original positive Hamiltonians on the SAME state; we do not claim `H_l` with different l act simultaneously in a single physical clock experiment. By exact positive form domination and site positivity,

    〈ψ, |C_(l_i)| ψ〉 ≤ E_i.

For any δ_i>0 let Q_i=1_[0,δ_i](|C_(l_i)|). Its complement has probability at most E_i/δ_i. The vector Q_i ψ belongs to Dom C_(l_i), with ||C_(l_i) Q_i ψ||≤δ_i by the spectral theorem of its absolute magnitude. On every η in the local capped test sector, duality with the actual scalar adjoint then gives

    |〈C_(l_i)^* η,ψ〉|
      ≤ |〈η,C_(l_i) Q_i ψ〉|
            +||C_(l_i)^*η|| ||(1−Q_i)ψ||
      ≤ ||η||[δ_i+B_J sqrt(E_i/δ_i)].

This uses only the absolute scalar operator, not self-adjointness of its signed expression or application of the unbounded C_l to a norm remainder. On the local capped test domain the ORIGINAL affine cosmological difference is exactly

    C_(l_1)^*η−C_(l_2)^*η=(l_1−l_2)V_v η,

because the finite formal adjoints are the actual restrictions there. Consequently taking supremum over unit η in the local cap (V_v preserves that cap) gives the genuine compressed volume bound

    |l_1−l_2| ||V_v P_J ψ||
         ≤ δ_1+δ_2+B_J [sqrt(E_1/δ_1)+sqrt(E_2/δ_2)].         (1)

The right side can for instance be made O(B_J^(2/3)(E_1^(1/3)+E_2^(1/3))) by selecting δ_i=(B_J² E_i)^(1/3) for positive E_i, with the corresponding limiting argument when E_i=0. There is no hidden higher energy moment. Since the actual local volume spectral projections commute exactly with the local spin cap, for any v_*>0

    Pr_ψ{V_v≥v_*} ≤ Pr_ψ{1−P_J}
                           + v_*^(-2) ||V_v P_J ψ||².          (2)

Thus for a sequence of actual states at FIXED ħ and fixed couplings with both mean energies tending to zero and uniform tightness of local spin probability on this collar, the volume tends to zero in probability. Choose J large to suppress its outside probability uniformly, then let the energy means tend to zero at that fixed finite polynomial B_J. In particular a state whose local proper volume reading retains a positive probability bounded below, while its actual collar spin tail is uniformly tight, cannot have arbitrarily small positive total proper mass under BOTH distinct Gaussian cosmological coefficients at once. The same inequalities give an explicit lower energy requirement from any selected positive-volume event and spin cap. The conclusion remains valid for mixed states by Hilbert–Schmidt estimates on the purification; no finite total volume moment is assumed.

## Three distinct Brown coefficients: squared primitive and volume squared

For Brown there is no unconditional h_B≥|C_l| comparison, and cancellation at a null signed radicand is physically significant. Instead use the exact ORIGINAL signed primitive's quadratic dependence on l, keeping order of the cross terms:

    T_l,0 = T_0,0 + l(C_0,0^t V_v + V_v C_0,0) + l² V_v².

Here the vector-square subtraction is the same for all l. For three distinct fixed values l_−=l−Δ, l, l_+=l+Δ with Δ≠0, the true finite-core second difference (and its formal adjoint restriction) is

    T_(l_+)^* η−2T_l^* η+T_(l_−)^* η = 2 Δ² V_v² η

on every local capped test. There is no replacement of the two noncommuting mixed terms by twice a product; they cancel algebraically because both are linear in l. For arbitrary three distinct values use the coefficients of quadratic Lagrange interpolation, giving the same nonzero V² extraction with the corresponding finite constants. The symmetric spacing is displayed for simplicity.

Let the state's actual original Brown mean total energies at these three fixed coefficients be bounded by E_+,E_0,E_−. Define Q_i=1_[0,δ_i](h_l^B), the actual local positive-root spectral cutoffs. Then ||(1−Q_i)ψ||≤sqrt(E_i/δ_i). Moreover Q_i ψ lies in the actual T_l domain, because its graph norm is ||T_l Q_i ψ||=||(T_l^*T_l)^1/2 Q_iψ||=||(h_l^B)² Q_iψ||≤δ_i². This uses the actual specified adjoint-product fourth root, not a positive signed T_l assumption. The same finite-adjoint tester estimate gives

    |〈T_l_i^* η,ψ〉| ≤ ||η|| [δ_i²+B'_J sqrt(E_i/δ_i)],

with B'_J a finite local signed-primitive norm polynomial in the spin cap. Substitution into the exact second difference and dual norm over capped η yield

    2Δ² ||V_v² P_J ψ||
      ≤ δ_+²+2δ_0²+δ_−²
        +B'_J [sqrt(E_+/δ_+)+2sqrt(E_0/δ_0)+sqrt(E_−/δ_−)].  (3)

For fixed J choose δ_i=(B'_J² E_i)^(1/5) (or its limiting zero case), bounding each portion by order (B'_J² E_i)^(2/5). The actual volume filter splits as before, now

    Pr{V_v≥v_*} ≤ Pr{1−P_J}+ v_*^(-4) ||V_v² P_J ψ||².

Thus for a uniform local spin-tight sequence with all three genuine positive Brown mean energies tending to zero, the physical local volume must vanish in probability. This conclusion does not assume signed radicand positivity, a common domain for the three unbounded signed operators, or a measurement of any of their signs. It exactly reflects their quadratic coupling dependence and the true fourth-root spectral relation. In the case of only two Brown values, the linear interpolation cannot eliminate the unknown mixed-order term, and no such implication is asserted.

## Interpretation in the true form dynamics

These bounds concern local volume compatibility of near-vacuum states across a finite set of different physical theories' already-specified cosmological values, with fixed original microscopic action units and positive form realizations. If a chosen actual state undergoing free propagation at a given coupling is also proposed to have low energies when tested against another one (or two), the estimates apply to that same true state at that proper time without requiring conservation of the other couplings' energies. No varying-Λ evolution or simultaneous joint spectral measurement is assumed. Fixed-coupling near-vacuum states can of course retain volume in suitable large-scale regimes, as previously demonstrated; the obstruction requires more than one fixed coupling and local spin-tightness. Very large-spin volume-zero or near-degenerate tails can make the estimates ineffective without the stated cap information, so they are not a spurious claim of a universal volume expectation bound from total energy alone.

**Proof scope:** stock Lean checks the exact finite affine and quadratic second differences, detector cap algebra and the two tester budgets. All actual adjoint-product domains, positive Gaussian magnitude order, bounded spectral projections and local-volume norm/probability conclusions are analytical operator proofs above.
