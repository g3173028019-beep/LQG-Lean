[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A resolved proper-time fringe of created AL volume, and the first physical difference of Gaussian and Brown clocks on all positive-volume spin shells

Keep ħ and β>0 fixed and λ=2Λ/κ finite before the controlled |λ|→∞ asymptotic. This refines the nonzero true-time transition to an explicit **time-resolved probability law**, and independently extracts the first genuine difference of the two dust reference choices without assuming that a signed radicand commutes with the scalar or volume.

## One actual triaxial site, and a resolved forward-time measurement

A slightly re-routed finite theta network avoids an extraneous active far endpoint. Put c=(0,0,0) and u=(L,L,0), L≥3. The three paths from c to u are:
* +x by L then +y by L, with j=1;
* +y by L then +x by L, with j=1/2;
* +z by L, +x by L+1, +y by L, −z by L, and −x by one, with j=1/2.

The paths meet only at their two ends. The endpoint u now receives −y,−x,+x: its entire z axis is absent. Consequently on the normalized trivalent input θ the ONLY originally active star is c. The projected exterior-face state φ from canonical-dust-spontaneous-volume.md changes the four empty links of the negative y,z square; there are still only bivalent sites elsewhere and the same inactive u. Thus H_λθ=h_{c,λ}θ and H_λφ=h_{c,λ}φ. On θ the total AL volume is zero; on φ it is v=ν sqrt(2), all at c. The exact nonzero k=⟨φ,C_cθ⟩ and the six-index matrix proof are unchanged.

Write ε=1/λ, G=H_λ/|λ| and τ=t_phys |λ|/ħ. The two original local spectral bounds in the earlier note now control the TOTAL operator on the two relevant inputs:
    ||Gθ||=O(sqrt(|ε|)),    ||(G−v)φ||=O(|ε|),
    ⟨φ,Gθ⟩=ε k+O(|ε|^(3/2)).
At fixed τ the left testing unitary on φ can be replaced by its known volume phase with vector error at most |τ| ||(G−v)φ||. Integrating the original right-side evolution of θ once (θ⊥φ) gives
    ⟨φ,exp(−iτG)θ⟩ = (k/(λ v)) [exp(−iτv)−1] + O_T(|λ|^(−3/2)),  |τ|≤T.
Indeed the integrand has a fixed scalar ⟨φ,Gθ⟩ times exp(−isv), and the replacement error is bounded by s ||(G−v)φ|| ||Gθ||. This is an estimate between genuine total unitaries, not an evolution of a two-state model. All constants for fixed T are uniform over sufficiently large spectator graphs.

Consequently the EXCLUSIVE exterior-face probability reads
    4 k² sin²(τv/2)/(λ² v²) + O_T(|λ|^(−5/2)).
At t_phys=πħ/(|λ|v) the old zero-volume state has positive probability (at least this exclusive probability) of the unforced total-volume event ν sqrt(2). At the first return time 2πħ/(|λ|v), the exclusive-channel probability is O(|λ|^(−3)); other channels need not return. Both dusts have the same leading universal fringe. There is no claim of an O(1) transition probability at infinite cosmological coupling or of a fringe formula for weak Λ.

## Strong first correction for arbitrary positively volumed finite-spin input at one site

Let C include the full Euclidean and Lorentzian scalar but not λV. Let D=Σ_a (C_a/2)†(C_a/2), positive on the core. In a local clock with α=0 (Gaussian) or α=1 (Brown) use
    T_λ=λ²V²+λ B+T₀,  B=VC+C†V,  T₀=C†C−αD.
Set F=h_λ/|λ| and A=F⁴. On finite PW vectors A acts by (V²+εB+ε²T₀)², with first coefficient A₁=V²B+BV². The two clocks share A₁. Since these positive self-adjoint A converge on the finite spin core of the essentially self-adjoint V⁴, A→V⁴ in strong resolvent sense. Equivalently, apply the resolvents at −1 on the dense range of (V⁴+1) on that core and use their uniform norm bound 1. Finite PW is a core for V⁴ by its direct sum of finite magnetic matrices.

For an initial finite eigenvector χ of V with eigenvalue w>0 and for j=1,2,3, use the bounded continuous divided difference R_{w,j}(x)=(x^(j/4)−w^j)/(x−w⁴), continuously extended at w⁴. At infinity it tends to zero. Exact scalar spectral calculus and the finite-words expansion therefore give STRONG first variations
    (F^j−w^j)χ/ε → R_{w,j}(V⁴) A₁χ .
This is valid although A₁χ may contain zero-volume sectors. In particular
    (h_λ−|λ|w)χ = sgn(λ) (V+w)^−1 (VC+w C†)χ + o(1).
Thus the finite-shell matrix from initial w to test v≥0 is (v C_{vw}+w (C†)_{vw})/(v+w), not simply a symmetric ordering on every transition. For v=0 or w=0 the coefficient selects one directed scalar; for a common positive shell it equals the symmetric scalar there. This is a strong formula on one input at a time; no norm expansion on an unrestricted infinite-energy space or on two zero-volume endpoints is claimed.

## The next dust-dependent term has an exact sign and the right matrix denominator

Let φ,χ have finite spin and local AL volumes v,w>0 (no simplicity of eigenvalues needed). Use P_w(X)=X³+wX²+w²X+w³. Exactly on these matrix elements
    ⟨φ,(A−w⁴)χ⟩
    = P_w(v)⟨φ,(F−w)χ⟩
      + ⟨(P_w(F)−P_w(v))φ,(F−w)χ⟩ .
The last term is ε² times an inner product of the strong first variations above plus o(ε²). Its coefficient is IDENTICAL for both dusts. On the left the Gaussian-minus-Brown difference of the signed-square A has leading ε²(V²D+DV²), directly by multiplying the original symmetric core words. Since P_w(v)=(v+w)(v²+w²), we obtain the true positive-shell result
    lim |λ| ⟨φ,(h_G,λ−h_B,λ)χ⟩ = ⟨φ,Dχ⟩/(v+w).

For a finite input supported only on positive local volumes, this defines the positive quadratic form
    ∫₀^∞ Σ_a ||(C_a/2) exp(−sV)ψ||² ds.
This uses finitely many input spin blocks and a positive minimum V for that input, not a uniform spectral gap. A physically strict example is the fully occupied two-square half-spin contact of canonical-dust-local-clock-molecule.md, with just one active c and exact local volume v_*. On its exterior plaquette the previously checked coframe has at least one nonzero traceless Pauli component. In the vector clover, for distinct a,j the matrices τ_a σ_j extract these same components (up to the Levi-Civita sign); the three independent Haar-vector moments on the newly empty-link plaquette eliminate cancellation. Thus Σ_a ||C_a χ/2||²>0. All other stars annihilate that input for both dusts. The measured TRUE mean-mass difference on the same preparation therefore obeys
    lim |λ| (⟨H_G⟩−⟨H_B⟩)=Σ_a||C_a χ/2||²/(2 v_*)>0.
This comparison is entirely at finite spin, includes both noncommuting scalar and vector operators, and is a positive physical reference-matter distinction. It is not complete dynamical equivalence of the clocks or a limit in observed Λ.

The Lean leaf verifies the nonsingular two-shell polynomial identities, cancellation of the common second-order remainder and the two fringe endpoints. The unbounded fourth-root expansions, proper-time integration, definite volume channel and strict sign are explicitly analytic.
