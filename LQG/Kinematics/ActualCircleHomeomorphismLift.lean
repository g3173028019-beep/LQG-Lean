import LQG.Kinematics.ClosedCircleReparametrizedLaw
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Algebra.Group.Int.Units
/-! The degree-±1 lift used by the AL law is not an extra dressing on a
spatial circle: it exists for *every* actual circle homeomorphism. The lifts
of h and h⁻¹ are based at matching points; uniqueness of covering lifts
makes them actual inverses. The product of the two deck degrees is one. -/
noncomputable section
namespace LQG.Kinematics.Graph.ClosedCircle.ActualLift
open Set MeasureTheory
abbrev Torus:=AddCircle (1:ℝ)
def π₁ (s:ℝ):Torus:=s
theorem cover:IsCoveringMap π₁:=AddCircle.isCoveringMap_coe 1
theorem per (s:ℝ):π₁ (s+1)=π₁ s:=AddCircle.coe_add_period 1 s
private theorem based_transport (h:Torus≃ₜTorus) (x y:ℝ) (p:π₁ y=h (π₁ x)):
    ∃f:C(ℝ,ℝ),f x=y ∧ ∀s,π₁ (f s)=h (π₁ s):=by
  let F:C(ℝ,Torus):=⟨fun t=>h (π₁ t),h.continuous.comp cover.continuous⟩
  obtain ⟨f,⟨base,square⟩,_⟩:=cover.existsUnique_continuousMap_lifts F x y p
  exact ⟨f,base,fun t=>congrFun square t⟩
theorem deck_integer (h:Torus→Torus) (f:C(ℝ,ℝ)) (square:∀x,π₁ (f x)=h (π₁ x)):
    ∃d:ℤ,∀s (n:ℤ),f (s+n)=f s+((d*n:ℤ):ℝ):=by
  let Δ:=fun x:ℝ=>f (x+1)-f x
  have z (s:ℝ):π₁ (Δ s)=0:=by
    change ((f (s+1)-f s:ℝ):Torus)=0
    rw [AddCircle.coe_sub]
    change π₁ (f (s+1))-π₁ (f s)=0
    rw [square,square,per,sub_self]
  have cont:Continuous Δ:=(f.continuous.comp (continuous_id.add continuous_const)).sub f.continuous
  have const (s:ℝ):Δ s=Δ 0:=cover.const_of_comp cont (fun x y=>(z x).trans (z y).symm) s 0
  obtain ⟨d,hd⟩:=(AddCircle.coe_eq_zero_iff 1).mp (z 0)
  have d0:(d:ℝ)=Δ 0:=by simpa only [zsmul_eq_mul,mul_one] using hd
  have step (s:ℝ):f (s+1)=f s+d:=by have e:Δ s=(d:ℝ):=(const s).trans d0.symm;dsimp [Δ] at e;linarith
  have positive (k:ℕ) (s:ℝ):f (s+k)=f s+d*(k:ℝ):=by
    induction k with
    | zero=>simp
    | succ k ih=>rw [Nat.cast_succ,←add_assoc,step,ih];ring
  refine ⟨d,?_⟩
  intro s n
  cases n with
  | ofNat k=>simpa using positive k s
  | negSucc k=>
    have e:=positive (k+1) (s-(k+1:ℕ))
    rw [sub_add_cancel] at e
    push_cast at e ⊢
    rw [show s+(-(k:ℝ)-1)=s-((k:ℝ)+1) by ring] <;> linarith

/-- Continuity of the inverse is a consequence of lifting the inverse
homeomorphism: it is not a premise about a chosen angular branch. -/
theorem actual (h:Torus≃ₜTorus) :
    ∃F:Lift,Continuous F.f ∧ Continuous F.f.symm ∧ ∀s,π₁ (F.f s)=h (π₁ s):=by
  obtain ⟨z,hz⟩:=QuotientAddGroup.mk_surjective (h (π₁ 0))
  obtain ⟨f,f₀,hf⟩:=based_transport h 0 z hz
  obtain ⟨g,g₀,hg⟩:=based_transport h.symm z 0 (by rw [←h.symm_apply_apply (π₁ 0),←hz])
  have left:g ∘ f=id:=by
    apply cover.eq_of_comp_eq (g.continuous.comp f.continuous) continuous_id _ (0:ℝ)
    · funext s;change π₁ (g (f s))=π₁ s;rw [hg,hf,h.symm_apply_apply]
    · change g (f 0)=0;rw [f₀,g₀]
  have right:f ∘ g=id:=by
    apply cover.eq_of_comp_eq (f.continuous.comp g.continuous) continuous_id _ z
    · funext s;change π₁ (f (g s))=π₁ s;rw [hf,hg,h.apply_symm_apply]
    · change f (g z)=z;rw [g₀,f₀]
  obtain ⟨d,df⟩:=deck_integer h f hf
  obtain ⟨e,dg⟩:=deck_integer h.symm g hg
  have fone:f 1=f 0+(d:ℝ):=by simpa using df 0 1
  have gone:g (f 0+d)=g (f 0)+((e*d:ℤ):ℝ):=dg _ _
  have q:g (f 1)=1:=congrFun left 1
  have q0:g (f 0)=0:=congrFun left 0
  rw [fone,gone,q0,zero_add] at q
  have ed:e*d=1:=by exact_mod_cast q
  let F:Lift:=⟨⟨f,g,fun s=>congrFun left s,fun s=>congrFun right s⟩,d,
    Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm e d ▸ ed),df⟩
  exact ⟨F,f.continuous,g.continuous,hf⟩

theorem actual_law (h:Torus≃ₜTorus):
    ∃F:Lift,(∀s,π₁ (F.f s)=h (π₁ s)) ∧ MeasurePreserving F.pull law law:=by
  obtain ⟨F,_,_,reads⟩:=actual h;exact ⟨F,reads,F.pull_law⟩
#print axioms deck_integer
#print axioms actual
#print axioms actual_law
end LQG.Kinematics.Graph.ClosedCircle.ActualLift
