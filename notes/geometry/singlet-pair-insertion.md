[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Physical insertion of a zero-total-flux pair: tracking signed AL and unsigned RS separately

Start from an arbitrary finite SU(2) Gauss vertex. Append two *nonzero* equal-spin-j legs coupled to their magnetic singlet |s⟩. The map I:ψ↦ψ⊗|s⟩ is gauge-invariant and isometric. It adds physical area; it is NOT the usual cylindrical embedding by a trivial-representation edge. Let Q=Σ_{a<b<c} w_abc q_abc, using tangents of the base legs as before. Put the new legs +,− after them, K and L their fluxes.

On any base wave the exact magnetic action is
 Q_ext Iψ = I Q ψ + Σ_r (W^r−iZ^r)ψ ⊗ K^r|s⟩,
 W=Σ_{a<b}(w_ab+−w_ab−)(J_a×J_b),  Z=Σ_a w_a+− J_a .
The two-new-leg contact contribution does NOT vanish individually on a singlet: (K×L)^r|s⟩=−Σ ε_rbc K^bK^c|s⟩=−iK^r|s⟩, using SU(2). One-new-leg terms use L|s⟩=−K|s⟩. K^r|s⟩ are mutually orthogonal, each has norm²=j(j+1)/3, each is orthogonal to the injected singlet. Consequently
 I*Q_ext I=Q,
 I*Q_ext² I=Q²+[j(j+1)/3]Σ_r (W^r−iZ^r)* (W^r−iZ^r).
The fourth moment of physical AL volume, V_AL⁴=(κ³/8)²Q², therefore cannot decrease under this specific operation on any base density matrix. The signed mean alone sees none of the new volume. The positive excess is also the leading pair-singlet leakage coefficient under the signed flow e^(−itQ_ext): t²(j(j+1)/3)Σ|| (W−iZ)ψ||²+O(t³).

For co-oriented tangents W=Z=0 (also possible in an entire common sign-cell arrangement where W=0 and Z is a multiple of the Gauss generator). Then Q_ext I=IQ on every Gauss state; since Q_ext is self-adjoint the finite subspace is reducing, and *every* AL spectral projection intertwines. This is not merely equality of traces. If the base is itself a two-leg spin-k singlet, Q=0 while the exact new signed variance is C_j C_k σ²/3, where σ=w_12+−w_12−+w_1+−−w_2+−. For j=k=1/2 maximal tetrahedral signs this gives 3, although both total pair fluxes are zero. Thus a global zero Gauss charge does not imply no local quantum fluctuation.

Same physical move with j=1/2, n pre-existing half legs and any other fixed distinguished spins: the exact heavy-only RS polynomial R_n=A₃ n³+A₂ n²+nB_H+D_H from volume-heavy-reduction.md gives ON EVERY injected state
 R_{n+2}I−I R_n = I{[(6n²+12n+8)/(16√3)+(4n+4)Σ_A√C_A/8] I_H + 2B_H}.
No tangent condition for RS. Hence even when AL is exactly blind at all spectral orders, the nontrivial pair produces an extensive unsigned response; subtracting both universal powers leaves exactly twice the heavy shape operator. The polynomial compares the same heavy representation on both sides, since the new pair has total spin zero. This is a response to an actual additional spin excitation and not a claim of regulator inconsistency.
