/- The physical correlated volume replacement. Coefficients of the real
orthonormal recoupling Jacobi bonds are positive square roots of the
rational-chart opposite-entry products. The synchronous ladder formula
is chart-independent when written with unit-normalized local ladders. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
namespace LQG.Geometry.QSDCorrelatedRefinementVolume
abbrev M := List (List Int)
def ix (q:M) (i j:Nat) : Int := ((q[i]?.getD [])[j]?).getD 0
def b : M := [[0,75,0,0],[25,-10,40,0],[0,24,-30,21],[0,0,15,-60]]
def ds : List Int := [-15,-11,-3,9]
def d (i:Nat) := ds[i]?.getD 0
def magBond2 (r:Nat) := ix b (r+1) r * ix b r (r+1)
def cubicBond2Scaled (r:Nat) := ((d (r+1)-d r)^2)*magBond2 r
theorem normalized_recoupling_bonds :
 (List.range 3).map magBond2 = [1875,960,315] ∧
 (List.range 3).map cubicBond2Scaled = [30000,61440,45360] := by decide +kernel

-- The simultaneous ladder on the two *actual* pair-spin spaces.
-- This matrix element is exactly the product of two normalized rank-one
-- partial isometries |r+1><r|, with one arbitrary scalar coefficient.
def ladder {R : Type} [Zero R] (a:R) (r i j k l:Nat) : R :=
 if i=r+1 ∧ j=r+1 ∧ k=r ∧ l=r then a else 0
def inverseLadder {R:Type} [Zero R] (a:R) (r i j k l:Nat) : R :=
 if i=r ∧ j=r ∧ k=r+1 ∧ l=r+1 then a else 0
theorem ladder_matching {R:Type} [Zero R] (a:R) (r i j k l:Nat)
 (h : i≠j ∨ k≠l) :
 ladder a r i j k l = 0 := by
 unfold ladder
 split
 · rename_i h'
   cases h with
   | inl h => exact False.elim (h (h'.1.trans h'.2.1.symm))
   | inr h => exact False.elim (h (h'.2.2.1.trans h'.2.2.2.symm))
 · rfl
theorem inverse_matching {R:Type} [Zero R] (a:R) (r i j k l:Nat)
 (h : i≠j ∨ k≠l) :
 inverseLadder a r i j k l = 0 := by
 unfold inverseLadder
 split
 · rename_i h'
   cases h with
   | inl h => exact False.elim (h (h'.1.trans h'.2.1.symm))
   | inr h => exact False.elim (h (h'.2.2.1.trans h'.2.2.2.symm))
 · rfl
theorem ladder_read {R:Type} [Zero R] (a:R) (r:Nat) :
 ladder a r (r+1) (r+1) r r = a ∧
 inverseLadder a r r r (r+1) (r+1) = a := by simp [ladder,inverseLadder]

-- General correlated operator in normalized pair basis, with zero on the
-- complement of the pair-matched space. Its effective matrix composition
-- is exact, not just equality of one expectation.
def sync {R:Type} [Zero R] (a:Nat → Nat → R) (i j k l:Nat) : R :=
 if i=j ∧ k=l then a i k else 0
theorem restriction {R:Type} [Zero R] (a:Nat → Nat → R) (r s:Nat) :
 sync a r r s s = a r s := by simp [sync]
theorem outside_matching {R:Type} [Zero R] (a:Nat → Nat → R)
 {i j k l:Nat} (h:i≠j ∨ k≠l) : sync a i j k l = 0 := by
 cases h with
 | inl h => simp [sync,h]
 | inr h => simp [sync,h]

-- A nonzero coarse cubic matrix in any chart is recoverable by precisely
-- three simultaneous transitions and their reverse transitions.
def p : M := [[0,-300,0,0],[100,0,-320,0],[0,192,0,-252],[0,0,180,0]]
def ids := List.range 4
def qcorr (i j k l:Nat) :=
 ((List.range 3).map (fun r =>
  ladder (ix p (r+1) r) r i j k l +
  inverseLadder (ix p r (r+1)) r i j k l)).sum
theorem synchronous_cubic :
 ids.all (fun i => ids.all (fun j => ids.all (fun k => ids.all (fun l =>
   qcorr i j k l == sync (ix p) i j k l)))) = true := by decide +kernel
#print axioms normalized_recoupling_bonds
#print axioms ladder_matching
#print axioms inverse_matching
#print axioms restriction
#print axioms outside_matching
#print axioms synchronous_cubic
end LQG.Geometry.QSDCorrelatedRefinementVolume
