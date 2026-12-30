import LQG.Kinematics.FlagSpinDensity
import LQG.Kinematics.SpinGaugeNetwork
/-! Pulling any finite graph magnetic product through genuine relative
flag transports uses finitely many flag spins, even with repeated or
shared endpoint flags. No independence of the original edge list. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.FlagPW
open PL MeasureTheory Spin Spin.PW
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
variable {I E:Type*} [Fintype I] [Fintype E]
def site (i:I) (l:Label):C(I→SU2,ℂ):=(coefficientC l).comp ⟨_,continuous_apply i⟩
theorem site_in (i:I) (l:Label):site i l∈graphAlgebra I:=by
  let s:I→FunSpace:=fun j=>if j=i then coefficientC l else 1
  have eq:site i l=tensor I s:=by
    ext w;change coefficient l (w i)=∏j,(if j=i then coefficientC l else (1:FunSpace)) (w j)
    rw [Finset.prod_eq_single i]
    · rw [if_pos rfl];rfl
    · intro j _ ne;rw [ite_eq_right ne];rfl
    · simp
  rw [eq];apply tensor_in_span
  intro j;by_cases z:j=i
  · rw [show s j=coefficientC l from ite_eq_left z];exact Submodule.subset_span ⟨l,rfl⟩
  · rw [show s j=1 from ite_eq_right z];exact one_mem_span
def link (p q:I):C(I→SU2,SU2):=⟨fun w=>(w p)⁻¹*w q,(continuous_apply p).inv.mul (continuous_apply q)⟩
def relativeCoeff (p q:I) (l:Label):C(I→SU2,ℂ):=(coefficientC l).comp (link p q)
theorem relative_in (p q:I) (l:Label):relativeCoeff p q l∈graphAlgebra I:=by
  let a (k:Spin.I l.twiceJ):C(I→SU2,ℂ):=site p ⟨l.twiceJ,k,l.src⟩
  let b (k:Spin.I l.twiceJ):C(I→SU2,ℂ):=site q ⟨l.twiceJ,k,l.tgt⟩
  have eq:relativeCoeff p q l=∑k,star (a k)*b k:=by
    ext w;change D l.twiceJ ((w p)⁻¹*w q) l.src l.tgt=_
    rw [Dmul,Dinv,Matrix.mul_apply];simp only [ContinuousMap.sum_apply];rfl
  rw [eq];exact (graphAlgebra I).sum_mem (fun k _=>(graphAlgebra I).mul_mem ((graphAlgebra I).star_mem' (site_in _ _)) (site_in _ _))
def products (p q:E→I) (s:E→Label):C(I→SU2,ℂ):=∏e,relativeCoeff (p e) (q e) (s e)
theorem products_in (p q:E→I) (s:E→Label):products p q s∈graphSpan I:=
  (graphAlgebra I).prod_mem (fun e _=>relative_in (p e) (q e) (s e))
theorem polynomial_pull (J:Finset Inc) {f:C(J→SU2,ℂ)} (h:f∈graphSpan J):pull J (embed f)∈magnetic:=by
  induction h using Submodule.span_induction with
  | mem x hx=>
    obtain ⟨s,rfl⟩:=hx
    have hm:basis (extend J s)∈magnetic:=Submodule.subset_span ⟨_,rfl⟩
    rw [←chart_basis] at hm
    have hi:=magnetic.smul_mem (scale J s)⁻¹ hm
    simpa only [state,map_smul,smul_smul,inv_mul_cancel₀ (scale_ne _ _),one_smul] using hi
  | zero=>simp only [map_zero];exact magnetic.zero_mem
  | add x y _ _ h k=>simpa only [map_add] using magnetic.add_mem h k
  | smul c x _ h=>simpa only [map_smul] using magnetic.smul_mem c h
#print axioms relative_in
#print axioms products_in
#print axioms polynomial_pull
end LQG.Kinematics.Graph.Curved.Atlas.FlagPW

