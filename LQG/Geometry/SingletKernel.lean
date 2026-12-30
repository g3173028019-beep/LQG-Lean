import LQG.Geometry.PauliGrasp

namespace LQG.Geometry.SingletKernel
noncomputable section
open LQG.Geometry.TetraGrasp LQG.Geometry.PauliGrasp
def P (v : K4) : K4 := fun a b c d =>
  (if a then v false b c d else 0) + (if b then v a false c d else 0)
  + (if c then v a b false d else 0) + (if d then v a b c false else 0)
def M (v : K4) : K4 := fun a b c d =>
  (if a then 0 else v true b c d) + (if b then 0 else v a true c d)
  + (if c then 0 else v a b true d) + (if d then 0 else v a b c true)
structure Closed (f : K4) : Prop where
  z : ∀ a b c d, (signZ a + signZ b + signZ c + signZ d)*f a b c d = 0
  p : ∀ a b c d, P f a b c d = 0
  m : ∀ a b c d, M f a b c d = 0

theorem pair_closed (u v : ℂ) : Closed (sample (pair u v)) := by
  constructor <;> intro a b c d <;> cases a <;> cases b <;> cases c <;> cases d <;>
    simp [P,M,signZ,sample,pair,eps,basis] <;> ring

theorem gauss_exact {f : K4} (h : Closed f) :
    f = sample (pair (f true false true false) (f true true false false)) := by
  have e1 := h.p true true true false
  have e2 := h.p true true false true
  have e3 := h.p true false true true
  have e4 := h.p false true true true
  simp [P] at e1 e2 e3 e4
  have ed : f false true true false = -f true false true false-f true true false false := by linear_combination e1
  have ec : f true false false true = -f true false true false-f true true false false := by
    linear_combination (1/2 : ℂ)*e1 + (1/2 : ℂ)*e2 + (1/2 : ℂ)*e3 - (1/2 : ℂ)*e4
  have ee : f false true false true = f true false true false := by linear_combination e2-ec
  have ef : f false false true true = f true true false false := by linear_combination e3-ec
  funext a b c d
  by_cases hz : signZ a+signZ b+signZ c+signZ d=0
  · cases a <;> cases b <;> cases c <;> cases d <;> norm_num [signZ] at hz
    all_goals simp [sample,pair,basis,eps,ec,ed,ee,ef] <;> ring
  · have hzero : f a b c d=0 := (mul_eq_zero.mp (h.z a b c d)).resolve_left hz
    rw [hzero]
    cases a <;> cases b <;> cases c <;> cases d <;> norm_num [signZ] at hz
    all_goals simp [sample,pair,basis,eps] <;> ring

def kernelCoordinates : {f : K4 // Closed f} ≃ ℂ × ℂ where
  toFun f := (f.1 true false true false,f.1 true true false false)
  invFun v := ⟨sample (pair v.1 v.2),pair_closed _ _⟩
  left_inv f := Subtype.ext (gauss_exact f.2).symm
  right_inv := by rintro ⟨u,v⟩; simp [sample,pair,basis,eps]

#print axioms pair_closed
#print axioms gauss_exact
#print axioms kernelCoordinates
end
end LQG.Geometry.SingletKernel
