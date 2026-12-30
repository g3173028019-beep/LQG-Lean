import LQG.SpinFoam.FiveSimplexBoundary
import LQG.SpinFoam.BoundaryGaugePhase

/-! On ∂Δ⁵ every normal flag occurs exactly twice: once at each adjacent
4-simplex, with mutually dual phase. This is a check on actual gluing, not
a claim that 120 distinct boundary normals can be independently integrated. -/
namespace LQG.SpinFoam.Magnetic.SphereFour
open LQG.Kinematics LQG.Kinematics.Graph Edge Complex Finset
open scoped ComplexConjugate
noncomputable section

abbrev Occ:=Node×(Face×Bool)
def occurrence (o:Occ):Flag×Bool:=
  if o.2.2 then (frontFlag o.1 o.2.1,decide (o.1<o.1.succAbove o.2.1.1.1))
    else (backFlag o.1 o.2.1,decide (o.1<o.1.succAbove o.2.1.1.2))

private def code (a:Flag×Bool):Finset Node×Node×Bool:=(a.1.1.val,a.1.2.val,a.2)
private theorem code_inj:Function.Injective code:=by
  rintro ⟨⟨⟨t,ht⟩,⟨u,hu⟩⟩,b⟩ ⟨⟨⟨t',ht'⟩,⟨u',hu'⟩⟩,b'⟩ h
  change (t,u,b)=(t',u',b') at h
  obtain ⟨rfl,rfl,rfl⟩:t=t' ∧ u=u' ∧ b=b':=by simpa using h
  rfl

set_option maxRecDepth 4096 in
/-- Each of 60 flags has one positive and one negative use in the 6×10×2 spinor slots. -/
theorem occurrence_bijection : Function.Bijective occurrence:=by
  have all : ∀a:Flag×Bool,∃o:Occ,code (occurrence o)=code a:=by decide
  have sur : Function.Surjective occurrence:=fun a=>let ⟨o,ho⟩:=all a;⟨o,code_inj ho⟩
  apply (Fintype.bijective_iff_surjective_and_card occurrence).mpr
  exact ⟨sur,by rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,flag_count,face_count];decide⟩

def scalar (z:ℂ)(forward:Bool):ℂ:=if forward then z else conj z
def twist (A:Flag→SU2)(s:Flag→ℂ)(U:∀f,s f*conj (s f)=1)(a:Flag):SU2:=
   A a * Lightlike.SU2.torus (s a) (U a)
theorem ray_twist (A:Flag→SU2)(s:Flag→ℂ)(U:∀f,s f*conj (s f)=1)(a:Flag):
   ray (twist A s U a)=scale (s a) (ray (A a)):=by
  simp [twist,ray,Lightlike.SU2.torus,scale,mul_comm]

theorem orient_twist (A:Flag→SU2)(s:Flag→ℂ)(U:∀f,s f*conj (s f)=1)(a:Flag)(v w:Node):
  orientRay v w (twist A s U a)=scale (scalar (s a) (decide (v<w))) (orientRay v w (A a)):=by
  by_cases e:v<w <;> simp only [orientRay,e,ite_true,ite_false,decide_true,decide_false,ray_twist,scalar,reverse_scale_factor,Bool.false_eq_true]

private theorem product_phase (s:Flag→ℂ)(U:∀f,s f*conj (s f)=1)(n:Triangle→ℕ):
  (∏v:Node,∏e:Face,
    (scalar (s (frontFlag v e)) (decide (v<v.succAbove e.1.1)) *
     scalar (s (backFlag v e)) (decide (v<v.succAbove e.1.2)))^(n (triangle v e)))=1:=by
  let val(b:Flag×Bool):ℂ:=(scalar (s b.1) b.2)^(n b.1.1)
  have loc(v:Node)(e:Face):(scalar (s (frontFlag v e)) (decide (v<v.succAbove e.1.1)) *
     scalar (s (backFlag v e)) (decide (v<v.succAbove e.1.2)))^(n (triangle v e))=
       ∏ k:Bool,val (occurrence (v,e,k)):=by rw [Fintype.prod_bool,mul_pow];rfl
  simp_rw [loc]
  have rect(v:Node):(∏e:Face,∏k:Bool,val (occurrence (v,e,k)))=∏q:Face×Bool,val (occurrence (v,q)):=
    (Fintype.prod_prod_type (f:=fun q:Face×Bool=>val (occurrence (v,q)))).symm
  simp_rw [rect]
  rw [←Fintype.prod_prod_type (f:=fun o:Node×(Face×Bool)=>val (occurrence o))]
  have E:=Fintype.prod_equiv (Equiv.ofBijective occurrence occurrence_bijection) (fun o=>val (occurrence o)) val (fun _=>rfl)
  rw [E,Fintype.prod_prod_type]
  apply prod_eq_one;intro f _
  rw [Fintype.prod_bool]
  change (s f)^(n f.1)*(conj (s f))^(n f.1)=1
  rw [←mul_pow,U f,one_pow]

theorem closed_ray_phase (p γ:ℝ)(n:Triangle→ℕ)(A:Flag→SU2)(s:Flag→ℂ)(U:∀f,s f*conj (s f)=1)(cross:Node→ℕ):
  foamTerm p (fun _=>γ) n (data n (twist A s U)) cross = foamTerm p (fun _=>γ) n (data n A) cross:=by
  let a(v:Node)(e:Face):=scalar (s (frontFlag v e)) (decide (v<v.succAbove e.1.1))
  let b(v:Node)(e:Face):=scalar (s (backFlag v e)) (decide (v<v.succAbove e.1.2))
  have loc(v:Node):adjustedVertex p γ (data n (twist A s U) v) (cross v)=
      (∏e,(a v e*b v e)^(n (triangle v e)))*adjustedVertex p γ (data n A v) (cross v):=
    vertex_gauge_phase p γ (data n A v) (data n (twist A s U) v) (a v) (b v) (fun _=>rfl)
      (fun e=>orient_twist A s U (frontFlag v e) _ _) (fun e=>orient_twist A s U (backFlag v e) _ _) _
  unfold foamTerm
  simp only [loc,prod_mul_distrib]
  rw [show (∏v:Node,∏e:Face,(a v e*b v e)^(n (triangle v e)))=1 from product_phase s U n,one_mul]

#print axioms occurrence_bijection
#print axioms closed_ray_phase
end
end LQG.SpinFoam.Magnetic.SphereFour
