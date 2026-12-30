import LQG.SpinFoam.MelonSchurCycle
/-! Exact finite-spin contraction of all sixteen SU₂ coherent frames.
They are shared across the two vertex integrals; none has been sampled,
fixed to a preferred axis or replaced by a rank estimate. -/
namespace LQG.SpinFoam.Melon
open Complex MeasureTheory Finset Edge LQG.Kinematics LQG.Kinematics.Graph
open scoped ComplexConjugate
noncomputable section
def openSink(A B:Boundary)(x:XY)(e:External):ℂ:=conj (herm (nodeRay x.1 e true) (A.sink e))*herm (nodeRay x.2 e true) (B.sink e)
def openReturn(γ:ℝ)(A B:Boundary)(x:XY)(e:External):ℂ:=relativeBoost γ x e*openSink A B x e*physicalOverlap x e false
def flagFace:Flag→Face:=Sum.elim (fun i=>i.1.val) Subtype.val
def flagSide:Flag→Bool:=Sum.elim Prod.snd (fun _=>false)
def flagFun(x:XY)(n:Spins)(b:External→ℕ)(p:Flag)(g:SU2):ℂ:=coherentFlag x (flagFace p) (flagSide p) g ^flagSpin n b p
def flagCoeff(x:XY)(n:Spins)(b:External→ℕ)(p:Flag):ℂ:=physicalOverlap x (flagFace p) (flagSide p)^flagSpin n b p
def groupBase(γ:ℝ)(n:Spins)(b:External→ℕ)(A B:Boundary)(x:XY):ℂ:=
  (↑(mass x.1*mass x.2):ℂ)*(∏i:Internal,relativeBoost γ x i ^n i)*(∏e:External,(relativeBoost γ x e*openSink A B x e)^b e)
lemma ext_cycle(γ:ℝ)(A B:Boundary)(u:Rays)(x:XY)(e:External):
    cycle γ A B (u,x) e=(relativeBoost γ x e*openSink A B x e)*coherentFlag x e false (u (.inr e)):=by
  simp only [cycle,spinor_wedge,front,back,dif_neg e.2,map_mul,relativeBoost,openSink,coherentFlag]
  rw [herm_swap (ray _) (nodeRay _ _ _)];ring
lemma all_flags(γ:ℝ)(n:Spins)(b:External→ℕ)(A B:Boundary)(u:Rays)(x:XY):
    barePair γ n b A B (u,x)=groupBase γ n b A B x*∏p:Flag,flagFun x n b p (u p):=by
  rw [pair_factor,extFactor];unfold groupBase
  simp only [ext_cycle,cycle_shared, Fintype.prod_sum_type,Fintype.prod_prod_type,Fintype.prod_bool,flagFun,flagFace,flagSide,flagSpin,Sum.elim_inl,Sum.elim_inr,Prod.snd,Prod.fst,mul_pow,prod_mul_distrib,pairMass₀];ring
lemma integrated_flags(x:XY)(n:Spins)(b:External→ℕ):
    (sewWeight n b:ℂ)*(∫u:Rays,∏p:Flag,flagFun x n b p (u p) ∂U)=∏p:Flag,flagCoeff x n b p:=by
  rw [show U=Measure.pi (fun _:Flag=>H) from rfl,integral_fintype_prod_eq_prod (flagFun x n b),sewWeight,ofReal_prod,←prod_mul_distrib]
  exact prod_congr rfl (fun p _=>dim_resolution x (flagFace p) (flagSide p) (flagSpin n b p))
def reducedVec(γ:ℝ)(n:Spins)(b:External→ℕ)(A B:Boundary)(x:XY):ℂ:=
  ↑(mass x.1*mass x.2)*(∏i:Internal,returnPhase γ x i^n i)*∏e:External,openReturn γ A B x e^b e
theorem eliminate_flags(γ:ℝ)(n:Spins)(b:External→ℕ)(A B:Boundary)(x:XY):
    (sewWeight n b:ℂ)*(∫u:Rays,barePair γ n b A B (u,x) ∂U)=reducedVec γ n b A B x:=by
  simp_rw [all_flags];rw [integral_const_mul,mul_left_comm,integrated_flags]
  unfold reducedVec groupBase returnPhase openReturn
  simp only [Fintype.prod_sum_type,Fintype.prod_prod_type,Fintype.prod_bool,flagCoeff,flagFace,flagSide,flagSpin,Sum.elim_inl,Sum.elim_inr,Prod.fst,Prod.snd,mul_pow,prod_mul_distrib];ring
#print axioms eliminate_flags
end
end LQG.SpinFoam.Melon
