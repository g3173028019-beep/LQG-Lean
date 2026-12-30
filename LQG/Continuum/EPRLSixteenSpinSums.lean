import Init.Grind

namespace LQG.Continuum.EPRLSixteenSpinSums

/-! Finite endpoint certificate and dyadic summation arithmetic for
the genuine 16-variable all-scale sub-sums of the 12-cell amplitude. -/
def sumN : List Nat → Nat := List.sum
def levelTail (l : List Nat) (t : Nat) : Nat := (l.filter (fun x=>decide (t≤x))).length

def strips : Nat → List Nat → Nat
| 0, _ => 0
| t+1, l => strips t l+levelTail l (t+1)

theorem stripCons (x : Nat) (xs : List Nat) (T : Nat) :
 strips T (x::xs)=strips T xs+min x T := by
 induction T with
 | zero => simp [strips]
 | succ t ih =>
   by_cases h:t+1≤x
   · have h0:t≤x:=by omega
     simp [strips,ih,levelTail,h,Nat.min_eq_right h,Nat.min_eq_right h0]
     omega
   · have h0:x≤t:=by omega
     have h1:x≤t+1:=by omega
     simp [strips,ih,levelTail,h,Nat.min_eq_left h1,Nat.min_eq_left h0]
     omega

theorem treeLayerCake (l : List Nat) (T : Nat) (bound : ∀x∈l,x≤T) :
 strips T l=l.sum := by
 induction l with
 | nil =>
   induction T with
   | zero => rfl
   | succ t ih => simpa [strips,levelTail] using ih (by simp)
 | cons x xs ih =>
   have h:=bound x (by simp)
   have tsum:=ih (fun a ha=>bound a (by simp [ha]))
   rw [stripCons,tsum,Nat.min_eq_left h,List.sum_cons]
   omega

theorem pinTripleCounts :
 12+12+19+208+564+154=969 ∧ 208+564+154=926 ∧ (19:Nat)-3=16 := by decide +kernel

theorem cutLegBudget (f a b B : Nat) (h:f≤a+b+B) :
 f≤2*max a b+B := by omega

theorem badTierBudget (good bad n δ cap err : Int)
    (lengthBound:good+bad=n) (badBound:bad≤cap) (δpos:0≤δ) (errpos:0≤err) :
 δ*n-(δ+err)*cap≤δ*good-err*bad := by
 subst n
 have h:=Int.mul_le_mul_of_nonneg_left badBound (show 0≤δ+err by omega)
 simp only [Int.add_mul,Int.mul_add] at h ⊢
 omega

end LQG.Continuum.EPRLSixteenSpinSums
