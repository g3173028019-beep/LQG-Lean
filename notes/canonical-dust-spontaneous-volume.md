[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original HLL proper time creates a sharp positive local and total AL volume from an exact zero-volume trivalent input

This is an **unforced change of the microscopic geometry**, not a clock phase inferred using a decoding pulse. At any fixed β>0 and ħ>0 there is a finite trivalent SU(2) network of exactly zero volume whose free evolution under either the Gaussian or Brown HLL Hamiltonian has a strictly positive probability of a particular nonzero volume, for sufficiently large |2Λ/κ|. The same nonzero physical time and probability lower bound apply on arbitrarily large surrounding cubic graphs after fixing the couplings. The proof handles the non-polynomial physical fourth root rather than replacing it by the scalar constraint. No result at Λ=0, quantitatively small Λ, or a smooth classical geometry is inferred from this strong-cosmological-coupling statement.

## Calculating the actual volume of an exterior-plaquette output

Use the gauge-invariant three-path θ of canonical-dust-trivalent-clock-volume.md, stretching each straight segment to a fixed length L beyond twice the local-root support radius, to separate its two endpoints. At the origin, A=J₀+J₁ is the actual spin-one +x leg (the two halves are symmetric), J₂,J₃ are the y,z half-spins, and the two negatively oriented transverse edges are initially empty. As before the old θ has zero local and total volume exactly. Let C be the full HLL scalar WITHOUT λV but WITH its Lorentz term, and project C_c θ to the parity of the exterior (−y,−z) plaquette. All terms except this Euclidean face drop out by the original one- versus two-face grading. Old edge spin Casimirs are unchanged in the conjugated coframe; the four new edges have spin 1/2.

Here is the additional calculation needed for an actual volume-transition statement. Unfolding the two exterior fundamental indices at c gives auxiliary labels 4,5 with the usual SU(2) epsilon cup. Invariance converts the traceless matrix component to the triplet of this pair; explicitly the projector is (1+P₄₅)/2, while its singlet is the trace. The other three new corners are bivalent. Orientation changes swap the two new legs or give an overall sign; on the triplet this does not change the conclusion. Use the normalized old trivalent singlet times the 45 cup, with an immaterial common scalar suppressed. In the total-M=0 magnetic basis of triples of down-spin labels from {0,…,5}, call this f. Write D_abc=[P_ab,P_bc] and X_±=−(D₀₂₃+D₁₂₃±D₄₂₃)². The preceding two cyclic spectra {0,3},{0,19} computed for auxiliary spin up apply to the other component of the cup as well by SU(2) covariance (the old state is a singlet). The two physical root rows before the triplet projection are thus 3^(−3/4)X_+f and 19^(−3/4)X_-f. The exact SIX-index contraction in the Lean leaf now gives

    (1+P₄₅) X_+ f = w ≠0,    (1+P₄₅) X_- f = −3w.

In particular the true physical exterior output is a nonzero multiple of a single definite old-plus-new intertwiner w, independent of β and Λ after normalization. On the new five-valent star the centered *physical* grasp is Q_new=(i/4)D_new, where D_new sums D_abc with a=0,1, b=2,4 and c=3,5 and with the negative signs on 4,5. This is A·[(J₂−J₄)×(J₃−J₅)], not the old trivalent grasp. Two further exact integer matrix actions give

    −D_new² w=64w,     Q_new²w=4w,     V_c w=v w,   v=ν sqrt(2)>0.

Call the normalized exterior spin network φ, with sign chosen so k=⟨φ,C_c θ⟩>0. The result is an actual finite positive local scalar matrix element, not only a nonzero commutator: all four added edges are fundamental, all other corners are bivalent, and the remote endpoint is still trivalent. Therefore V_tot φ=V_c φ=vφ, while V_tot θ=0.

## From an actual scalar matrix element to the TRUE physical fourth root

Fix the vertex c and write V=V_c, λ=2Λ/κ, B=VC+C†V. The signed HLL radicand on the finite PW core is
    T_λ=λ²V²+λ B+T₀,
where T₀=C†C−α Σ C_a†C_a/4 with α=0 or 1. All displayed finite words and their formal adjoints preserve the finite PW span. No self-adjointness of the algebraic signed radicand is presumed. For the positive physical h_λ=(closure(T_λ)†closure(T_λ))^(1/4), its fourth power acts as T_λ² on THIS core since T_λ is symmetric there and takes core vectors to core vectors. For ε=1/λ set F_ε=h_λ/|λ| and A_ε=F_ε⁴. On core vectors
    A_ε=(V²+ε B+ε²T₀)².
In particular A_ε θ=ε V³ Cθ+O(ε²) in norm, whereas (A_ε−v⁴)φ=O(ε). All constants here are finite original matrix-word norms on bounded-spin input.

Take actual spectral calculus, not a Fréchet expansion around the singular zero of x^(1/4). Since |x^(1/4)−v|≤|x−v⁴|/v³ for x≥0 and v>0, F_εφ=vφ+O(ε). For the zero-volume input, ||F_εθ||²≤⟨θ,A_εθ⟩^(1/2)=||(V²+ε B+ε²T₀)θ||=O(|ε|). Now use the commutation of A_ε with its own spectral root between the two core vectors:

    v⁴ ⟨φ,F_ε θ⟩
      = ⟨F_εφ,A_ε θ⟩ + ⟨(v⁴−A_ε)φ,F_εθ⟩
      = ε v⁴ ⟨φ,Cθ⟩ + O(|ε|^(3/2)).

All pairings are justified on Dom A_ε by the spectral theorem. This proves, for BOTH unreplaced physical clocks,

    ⟨φ,h_λ θ⟩ = sgn(λ) k + O(|λ|^(−1/2)).

The finite constant is uniform in the enclosing graph because only a fixed neighborhood of c enters. The sign of the signed radicand at λ=0 is not assumed. The result is an off-diagonal matrix element of the true positive root, not just a transition under C, V or a monitored effective generator.

## Positive-volume probability at fixed genuine proper time

Every initial site other than the two trivalent endpoints has a completely missing material axis, so its local root annihilates θ. At the remote endpoint even the WHOLE rooted operator preserves an exterior plaquette link near c as a spectator; θ and φ have different spins on it. Thus ⟨φ,H_λ θ⟩=⟨φ,h_λ θ⟩ for the unsmeared total closed-graph Hamiltonian. Choose one sufficiently large but finite |λ| that its modulus is ≥g=k/2. At fixed parameters and ħ, both initial and testing spin networks obey ||H_λ θ|| ||H_λ φ||≤M with finite M independent of the ambient period: there are finitely many active stars and each local fourth-root norm on such fixed finite-spin types is bounded by its original signed finite-word norm.

For u=t/ħ, the cross-spectral inequality |exp(−iuE)−1+iuE|≤u²E²/2 implies, by placing one H on each domain vector,
    |⟨φ,exp(−iuH_λ)θ⟩ + iu⟨φ,H_λ θ⟩| ≤ u² M/2.
There is no assumption that θ∈Dom(H_λ²). Take u=g/M>0. Measuring the actual commuting central and total AL volumes at the single proper time t=ħg/M gives

    Pr_θ,t(V_c=V_tot=ν sqrt(2)) ≥ |⟨φ,exp(−iuH_λ)θ⟩|² ≥ g⁴/(4M²)>0.

There is no preparation-time positive-volume component to condition on: the initial θ has all AL volumes exactly zero, and NO kick is applied during or after the evolution. A zero-volume spin network is not the zero-spin vacuum; it already carries genuine edge spins and closed holonomies. This finite microscopic transition does not assert a cosmological bounce or dynamical generation of a smooth spacetime.

The Lean leaf certifies the full six-magnetic-index exterior projection, its nonzero definite positive AL eigenvalue, and the nonsingular fourth-power identity. The asymptotic physical-root transfer and exact finite-time Born bound are the separate analytic proof above.
