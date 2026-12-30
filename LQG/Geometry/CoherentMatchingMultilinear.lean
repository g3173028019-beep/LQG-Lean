import LQG.Geometry.CoherentMatchingTensor

/-! The matching expression is separately linear in EVERY density-matrix
slot. This proves that agreement in magnetic components fixes the actual
tensor product matrix element, not only its values on diagonal spinors. -/
namespace LQG.Geometry.CoherentMatchingMultilinear
open Lean.Grind
open LQG.Geometry.CoherentMatchingTensor
open LQG.Geometry.AllHalfMagneticProjector
variable {R:Type} [CommRing R]

def blend (a b:R) (u v:Site R) : Site R := fun z=>a*u z+b*v z
def Linear (f:Site R→R) := ∀(a b:R)(u v:Site R), f (blend a b u v)=a*f u+b*f v

theorem bond_l (y:Site R) : Linear (fun x=>bond x y) := by
  intro a b u v;unfold blend bond;grind
theorem bond_r (x:Site R) : Linear (fun y=>bond x y) := by
  intro a b u v;unfold blend bond;grind
theorem lin_add {f g:Site R→R} (hf:Linear f) (hg:Linear g) : Linear (fun v=>f v+g v) := by
  intro a b u v;dsimp only;rw [hf,hg];grind
theorem lin_left (c:R) {f:Site R→R} (hf:Linear f) : Linear (fun v=>c*f v) := by
  intro a b u v;dsimp only;rw [hf];grind
theorem lin_right (c:R) {f:Site R→R} (hf:Linear f) : Linear (fun v=>f v*c) := by
  intro a b u v;dsimp only;rw [hf];grind
theorem lin_list {A:Type} (xs:List A) (f:A→Site R→R) (hf:∀i,Linear (f i)) :
    Linear (fun v=>(xs.map (fun i=>f i v)).sum) := by
  induction xs with
  | nil => intro a b u v;simp;grind
  | cons h t ih =>
    simp only [List.map_cons,List.sum_cons]
    exact lin_add (hf _) ih

theorem add_lists (u v:List R) : (u++v).sum=u.sum+v.sum := by
  induction u with
  | nil => simp;grind
  | cons h t ih => simp [ih];grind

theorem split_slot (n:Nat) (h x:Site R) (p t:List (Site R)) :
    haf bond (n+1) (h::(p++x::t)) =
    ((holesG p).map (fun j=>bond h j.1*haf bond n (j.2++x::t))).sum+
    (bond h x*haf bond n (p++t)+
    ((holesG t).map (fun j=>bond h j.1*haf bond n (p++x::j.2))).sum) := by
  simp only [haf,holesG_append,holesG,List.map_append,List.map_cons,List.map_map,Function.comp_def,
    add_lists,List.sum_cons]

/-- No symmetry of the external packet, equality of spinors, closure
assumption, or semiclassical limit is used. -/
theorem linear_at (n:Nat) (p t:List (Site R)) :
    Linear (fun x=>haf bond n (p++x::t)) := by
  induction n generalizing p t with
  | zero => cases p <;> intro a b u v <;> simp [haf] <;> grind
  | succ n ih =>
    cases p with
    | nil =>
      simp only [List.nil_append,haf]
      exact lin_list (holesG t) _ (fun j=>lin_right _ (bond_l j.1))
    | cons h p =>
      simp only [List.cons_append,split_slot]
      apply lin_add
      · exact lin_list (holesG p) _ (fun j=>lin_left _ (ih j.2 t))
      · apply lin_add
        · exact lin_right _ (bond_r h)
        · exact lin_list (holesG t) _ (fun j=>lin_left _ (ih p j.2))

theorem coordinate_expansion (f:Site R→R) (hf:Linear f) (x:Site R) :
    f x = x (false,false)*f (basis (false,false))+x (false,true)*f (basis (false,true))+
      (x (true,false)*f (basis (true,false))+x (true,true)*f (basis (true,true))) := by
  let l:=blend (x (false,false)) (x (false,true)) (basis (false,false)) (basis (false,true))
  let r:=blend (x (true,false)) (x (true,true)) (basis (true,false)) (basis (true,true))
  have hx:blend 1 1 l r=x := by
    funext q;rcases q with ⟨a,b⟩;cases a <;> cases b <;> simp [l,r,blend,basis] <;> grind
  have ex:=hf 1 1 l r
  rw [hx] at ex;dsimp [l,r] at ex
  rw [hf,hf] at ex
  grind
#print axioms linear_at
#print axioms coordinate_expansion
end LQG.Geometry.CoherentMatchingMultilinear
