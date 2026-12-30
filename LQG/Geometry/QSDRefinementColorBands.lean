/- Edge colors encode the intrinsic dual-graph address without altering
   the intended area by more than one coding interval. The whole strip
   of allowed filter/readout color shifts has the same unique address.
   This works for any finite number of faces, not a finite sample. -/
namespace LQG.Geometry.QSDRefinementColorBands

def code (b m q i : Nat) := b * (m*q+i)

theorem stable_label {b m q r i j s t : Nat}
    (hb : 0 < b) (hi : i<m) (hj : j<m) (hs : s<b) (ht : t<b)
    (e : code b m q i+s=code b m r j+t) : i=j ∧ s=t := by
  have h := congrArg (fun x : Nat => x % b) e
  simp only [code, Nat.mul_add_mod, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at h
  have hbase : code b m q i=code b m r j := by
    rw [h] at e
    exact Nat.add_right_cancel e
  have haddr := Nat.mul_left_cancel hb hbase
  have hmod := congrArg (fun x : Nat => x % m) haddr
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
  exact ⟨hmod,h⟩

theorem bounded_rounding (b m x i : Nat) (hb : 0<b) (hm : 0<m) (hi : i<m) :
    let y:=code b m (x/(b*m)) i
    y ≤ x+b*m ∧ x ≤ y+b*m := by
  dsimp
  have hpos : 0 < b*m := Nat.mul_pos hb hm
  have hmod : x%(b*m) < b*m := Nat.mod_lt _ hpos
  have hdiv := Nat.mod_add_div x (b*m)
  have ho := Nat.mul_le_mul_left b (Nat.le_of_lt hi)
  unfold code
  rw [Nat.mul_add, ← Nat.mul_assoc]
  omega

#print axioms stable_label
#print axioms bounded_rounding
end LQG.Geometry.QSDRefinementColorBands
