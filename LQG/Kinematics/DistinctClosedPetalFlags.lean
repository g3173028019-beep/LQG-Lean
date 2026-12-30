import LQG.Kinematics.UncoloredAnalyticGraphModuli
/-! Distinctness of all twenty physical carrier-point flags of the five
closed petals. Carrier identification is tested as unparametrized support
equality, not equality of an arbitrarily selected chart. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Tangents
open PL Set
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
theorem dir_distinct (s:ℝ):Function.Injective (dirs s):=by
  intro i j e;have y:=congrFun e 1;have z:=congrFun e 2
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [dirs,vector] at z <;> norm_num [dirs,vector] at y)
theorem shape_distinct {s:ℝ} {i j:Fin 5} {a b:ℝ} (e:(leaf s i a).line=(leaf s j b).line):i=j ∧ a=b:=by
  have p:(leaf s i a).path=(leaf s j b).path:=by
    funext t
    have hit:(leaf s i a).path t∈(leaf s j b).line.val:=e ▸ mem_range_self t
    obtain ⟨w,eq⟩:=hit;have wt:w=t:=congrFun eq 0;subst w;exact eq.symm
  have h:=congrArg (fun f:ℝ→Point=>deriv f 0) p
  change deriv (leaf s i a).path 0=deriv (leaf s j b).path 0 at h
  rw [jet,jet] at h;have ij:=dir_distinct s h;subst j
  have val:=congrFun (congrFun p (1/2)) 2
  change dirs s i 2*bump (1/2)+a*bump (1/2)^2=dirs s i 2*bump (1/2)+b*bump (1/2)^2 at val
  norm_num [bump] at val;exact ⟨rfl,by linarith⟩
theorem all_twenty_distinct (s:ℝ):Function.Injective (petalFlag s):=by
  rintro ⟨i,l,v⟩ ⟨j,m,w⟩ eq
  have ec:(leaf s i (if l then 1 else 0)).line=(leaf s j (if m then 1 else 0)).line:=by
    cases v <;> cases w <;> exact congrArg Flag.c eq
  obtain ⟨ij,ab⟩:=shape_distinct ec;subst j
  have lm:l=m:=by cases l <;> cases m <;> first | rfl | norm_num at ab
  subst m
  have vw:v=w:=by
    have ep:=congrArg (fun k:Flag=>k.x 0) eq;cases v <;> cases w <;> first | rfl | norm_num [petalFlag,flagAt,flagEnd,corner] at ep
  subst w;rfl
def atIndex (s:ℝ) (k:PetalIndex):inventory s:=⟨petalFlag s k,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩⟩
theorem atIndex_injective (s:ℝ):Function.Injective (atIndex s):=fun _ _ e=>all_twenty_distinct s (congrArg Subtype.val e)
theorem atIndex_onto (s:ℝ):Function.Surjective (atIndex s):=by
  rintro ⟨j,h⟩;obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp h;exact ⟨k,rfl⟩
#print axioms shape_distinct
#print axioms all_twenty_distinct
end LQG.Kinematics.Graph.AnalyticLines.Tangents
