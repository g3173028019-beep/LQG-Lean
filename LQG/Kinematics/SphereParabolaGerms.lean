import LQG.Kinematics.GeneralAnalyticSurface
/-! A single analytic surface and a single regular curved edge can
intersect four times. This example uses the round sphere centered at
(0,3,0) of radius √5 and the actual planar parabola (t,t²,0). -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.SphereCuts
open PL Set
set_option backward.isDefEq.respectTransparency false
abbrev C:=parabola.analytic
abbrev S:=GeneralSurface.sphere ![0,3,0] (Real.sqrt 5)
theorem height_eq (u:ℝ):height S C u=(u+2)*(u+1)*(u-1)*(u-2):=by
  simp [height,S,GeneralSurface.sphere,C,aSite,Curve.analytic,parabola,evalFn,Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)]
  ring
theorem proper:¬contained S C:=by
  intro all;have h:=congrFun all 0;change height S C 0=0 at h;rw [height_eq] at h;norm_num at h
theorem roots (z:ℝ):height S C z=0 ↔ z=(-2:ℝ) ∨ z=(-1:ℝ) ∨ z=1 ∨ z=2:=by
  rw [height_eq];simp only [mul_eq_zero];constructor
  · rintro (((a|a)|a)|a) <;> first | exact Or.inl (by linarith) | exact Or.inr (Or.inl (by linarith)) | exact Or.inr (Or.inr (Or.inl (by linarith))) | exact Or.inr (Or.inr (Or.inr (by linarith)))
  · rintro (rfl|rfl|rfl|rfl) <;> norm_num
def clear {a b:ℝ} (x:∀ t∈Ioo a b, t≠-2 ∧ t≠-1 ∧ t≠1 ∧ t≠2):∀t∈Ioo a b,height S C t≠0:=by
  intro t ht eq
  rcases (roots t).mp eq with e|e|e|e
  · exact (x t ht).1 e
  · exact (x t ht).2.1 e
  · exact (x t ht).2.2.1 e
  · exact (x t ht).2.2.2 e
theorem freeL:∀t∈Ioo (-3:ℝ) (-2),height S C t≠0:=clear (by rintro t ⟨l,r⟩;exact ⟨by linarith,by linarith,by linarith,by linarith⟩)
theorem freeA:∀t∈Ioo (-2:ℝ) (-1),height S C t≠0:=clear (by rintro t ⟨l,r⟩;exact ⟨by linarith,by linarith,by linarith,by linarith⟩)
theorem freeB:∀t∈Ioo (-1:ℝ) 1,height S C t≠0:=clear (by rintro t ⟨l,r⟩;exact ⟨by linarith,by linarith,by linarith,by linarith⟩)
theorem freeC:∀t∈Ioo (1:ℝ) 2,height S C t≠0:=clear (by rintro t ⟨l,r⟩;exact ⟨by linarith,by linarith,by linarith,by linarith⟩)
theorem freeR:∀t∈Ioo (2:ℝ) 3,height S C t≠0:=clear (by rintro t ⟨l,r⟩;exact ⟨by linarith,by linarith,by linarith,by linarith⟩)
theorem outer:plusLeft S C (-2) ∧ plusRight S C 2:=by
  rw [germ_left (show (-5/2:ℝ)∈Ioo (-3) (-2) by constructor <;> norm_num) freeL,germ_right (show (5/2:ℝ)∈Ioo 2 3 by constructor <;> norm_num) freeR,height_eq,height_eq];norm_num
theorem left:¬plusRight S C (-2) ∧ ¬plusLeft S C (-1):=by
  have m:(-3/2:ℝ)∈Ioo (-2) (-1):=by constructor <;> norm_num
  rw [germ_right m freeA,germ_left m freeA,height_eq];norm_num
theorem middle:plusRight S C (-1) ∧ plusLeft S C 1:=by
  have m:(0:ℝ)∈Ioo (-1) 1:=by constructor <;> norm_num
  rw [germ_right m freeB,germ_left m freeB,height_eq];norm_num
theorem right:¬plusRight S C 1 ∧ ¬plusLeft S C 2:=by
  have m:(3/2:ℝ)∈Ioo 1 2:=by constructor <;> norm_num
  rw [germ_right m freeC,germ_left m freeC,height_eq];norm_num
theorem adapted {a b:ℝ} (f:∀t∈Ioo a b,height S C t≠0):∀x∈Ioo a b,x∉contacts S (C,a,b):=by
  intro x hx e;exact f x hx (((is_contact (q:=(C,a,b)) proper).mp e).2)
#print axioms roots
#print axioms middle
end LQG.Kinematics.Graph.Curved.SphereCuts
