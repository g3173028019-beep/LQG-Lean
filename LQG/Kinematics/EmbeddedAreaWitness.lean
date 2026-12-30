import LQG.Kinematics.SpatialGraphLift
import LQG.Kinematics.SeparatingAreaWitness
/-! Realize the sharp separating-area example on two disjoint triangles
at heights 0 and 1, connected by the unique vertical edge cutting the
plane z=1/2. The lifted state has actual global Gauss invariance and norm
one. The area below remains the stated cylindrical area restriction. -/
noncomputable section
namespace LQG.Kinematics.Graph.Spin.Cut.DoubleTriangle
open PL PL.Wilson MeasureTheory Matrix
set_option backward.isDefEq.respectTransparency false

def location : Fin 6→Point := ![p₀ 0,p₁ 0,p₂ 0,p₀ 1,p₁ 1,p₂ 1]
def tag : Fin 7→ℝ×Fin 3 := ![(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0)]
private theorem tag_inj : Function.Injective tag := by
  intro e f eq
  have a:=congrArg Prod.fst eq; have b:=congrArg Prod.snd eq
  fin_cases e <;> fin_cases f <;> norm_num [tag] at *
private theorem ring_line (e:Fin 7) (h:e≠6) :
    Lift.axis net location e=support (tag e).1 (tag e).2 := by
  fin_cases e <;> first | rfl | contradiction

private theorem bridge_diff (f:Fin 7) (hf:f≠6) : Lift.axis net location 6≠Lift.axis net location f := by
  intro eq
  rw [ring_line f hf] at eq
  have a:p₀ 0∈support (tag f).1 (tag f).2 := eq ▸ left_mem_affineSpan_pair _ _ _
  have b:p₀ 1∈support (tag f).1 (tag f).2 := eq ▸ right_mem_affineSpan_pair _ _ _
  have x:= (on_support a).1; have y:= (on_support b).1
  simp only [p₀,Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_one] at x y
  change (0:ℝ)=(tag f).1 at x; change (1:ℝ)=(tag f).1 at y; linarith

theorem distinct : Function.Injective (Lift.axis net location) := by
  intro e f eq
  by_cases a:e=6 <;> by_cases b:f=6
  · exact a.trans b.symm
  · subst e; exact (bridge_diff f b eq).elim
  · subst f; exact (bridge_diff e a eq.symm).elim
  · rw [ring_line e a,ring_line f b] at eq
    exact tag_inj (support_injective eq)

theorem proper (e:Fin 7) : (Lift.edge net location e).1≠(Lift.edge net location e).2 := by
  intro eq
  have a:=congrFun eq 0; have b:=congrFun eq 1; have c:=congrFun eq 2
  fin_cases e <;> norm_num [Lift.edge,location,net,p₀,p₁,p₂] at *

theorem location_sides (v:Fin 6) : side v=decide ((1:ℝ)/2<(location v) 2) := by
  fin_cases v <;> norm_num [side,location,p₀,p₁,p₂]

def state := Lift.lift net location distinct proper ((Block.gaussBasis net index).val)
theorem state_unit : ‖state‖=1 := by
  rw [state,(Lift.lift net location distinct proper).norm_map]
  exact (Block.gaussBasis net).orthonormal.norm_eq_one index
theorem state_invariant : state∈PL.Wilson.fixedSpace := Lift.lift_fixed _ _ distinct proper _
theorem unique_crossing : (partition net fun v=>decide ((1:ℝ)/2<(location v) 2))={6} := by
  simpa only [←location_sides] using crossing

#print axioms distinct
#print axioms unique_crossing
#print axioms state_unit
#print axioms state_invariant
end LQG.Kinematics.Graph.Spin.Cut.DoubleTriangle
