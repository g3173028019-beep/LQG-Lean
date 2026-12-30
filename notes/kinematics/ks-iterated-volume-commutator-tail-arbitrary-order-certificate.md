[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Arbitrary-order finite noncommutative tail expansion certified in Lean

The previous full-grid scalar/HH convergence estimates used arbitrary fixed high moments of the normalized volume/cubic deviations and their behavior under multiplication by a finite fundamental graph word. To avoid leaving the central noncommutative binomial argument as a handwritten fixed-order example, this leaf checks the exact arbitrary-order expansion in a generic (not commutative) ring, using a recursive Pascal word list with multiplicities, and proves its positive scalar norm majorant exactly at every order. It also checks the general odd-center projection compression algebra. These certificates are intended for the actual finite spin-window operator algebra in the preceding AL constraint proofs; boundedness on those spin windows and Hilbert norms remain analytical operator facts, not postulated field commutativity.

For A,B in any associative ring, put ad_A B=AB−BA, and enumerate the list of pairs (r,s) in layer n by starting at (0,0) and replacing each (r,s) by (r+1,s),(r,s+1). The exact local ladder
    A [(ad_A)^r B A^s] =
      (ad_A)^(r+1) B A^s + (ad_A)^r B A^(s+1)
is an associative algebra identity with no commuting assumption. The arbitrary-n theorem in Lean then gives
    A^n B = Σ_(r,s in layer n) (ad_A)^r B A^s .
In the commuting coefficient ring the same list has exact mass
    Σ_(r,s) u^r v^s=(u+v)^n
proved by induction in Lean. This is an actual all-order expansion, not a degree-four example or a calibrated scalar approximation.

Apply it to the finite enlarged spin-window algebra with A=Q̂_scaled−q (scalar q commutes) and B any fixed finite fundamental holonomy word. On a normalized full-graph packet assume the actual established moments ||A^sψ||≤C_s e^s for s≤n and the actual finite normalized flux commutator estimates ||(ad_A)^r B||≤C_r ε^r on the appropriately enlarged finite spin windows. These hold for the true cubic Q by the genuine [flux,flux] and [flux,U] normalized algebra and finite fundamental shifts; all terms stay inside the fixed enlarged window. Then the proved word expansion and ordinary triangle inequality give
    ||A^n Bψ|| ≤ C_n Σ_(r,s) ε^r e^s = C_n (ε+e)^n .
A bounded normalized spectral volume factor commutes with A and can be inserted into this argument; a fixed finite word of such volume factors and multipliers obeys the same order-n moment bound by repeating the argument with a uniform constant for that fixed word. For a locally bounded f with f=0 on a neighborhood of q in the bounded normalized Q spectrum, the actual spectral inequality ||f(Q)ψ||≤C_{f,n}||A^nψ|| proves arbitrary-order tails. This is the high-order estimate used to compare nonsmooth actual V commutators against smooth localized ones; it is independent of how many lattice vertices exist. In the HH commutator the maximum raw divisions η^-15 were controlled by choosing n=48, not by dividing a vague o(1) state-projection error by η. The finite algebra underlying that estimate is now fully arbitrary-order Lean checked rather than merely verbal.

For the fixed-η cylindrical obstruction, suppose C is the center-flip involution on an absent link and P is the cylinder projection. The exact relation PC=CP=P and CX=−XC imply PXP=−PXP, hence vanishing on the actual complex Hilbert-space operator algebra. The Lean lemma proves the general ring identity PXP+PXP=0 without a spurious characteristic assumption; the actual complex setting has no two-torsion. In the graph proof, C is the genuine Haar-preserving U→−U operator, volume commutes with C because flux left/right derivations do, while a fundamental holonomy word with one occurrence is odd. This upgrades the compression step to an actual operator-algebra certificate in addition to the earlier quaternion argument.

**Grade:** exact all-order noncommutative expansion, exact arbitrary-order positive scalar sum and general odd compression checked in Lean. Actual enlarged bounded spin windows, Haar center action and Hilbert/spectral inequalities are analytical ingredients already proved in this project. No assertion that the nonlinear constraint commutators themselves have been completely reduced to finite algebra at fixed η.
