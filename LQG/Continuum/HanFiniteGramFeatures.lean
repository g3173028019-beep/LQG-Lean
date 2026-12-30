import LQG.Continuum.MatrixWeyl
/-! Explicit finite Gram certificates for reflection kernels. A positive
sum of products of actual half-layer readouts is represented with its
own finite features rather than postulated reflection positivity. -/
noncomputable section
open Complex Finset
open scoped ComplexConjugate
namespace LQG.Continuum.HanReflect
variable {X:Type*}[TopologicalSpace X]
def PD (K:X→X→ℂ):Prop:=∃(ι:Type)(F:Fintype ι),letI:=F
  ∃(c:ι→ℝ)(u:ι→C(X,ℂ)),(∀i,0 ≤ c i) ∧ ∀x y,K x y=∑i,(c i:ℂ)*u i x*conj (u i y)
theorem atom (v:C(X,ℂ)):PD (fun x y=>v x*conj (v y)):=by
  refine ⟨Unit,inferInstance,fun _=>1,fun _=>v,by simp,?_⟩;intro x y;simp
theorem unit_PD:PD (fun (_ _:X)=>(1:ℂ)):=by simpa using atom (1:C(X,ℂ))
theorem scale_PD {A:X→X→ℂ}(h:PD A){w:ℝ}(p:0 ≤ w):PD (fun x y=>(w:ℂ)*A x y):=by
  obtain ⟨I,iF,c,u,z,H⟩:=h;letI:=iF
  refine ⟨I,iF,fun i=>w*c i,u,fun i=>mul_nonneg p (z i),?_⟩
  intro x y;dsimp only;rw [H,Finset.mul_sum];apply sum_congr rfl;intro i _;push_cast;ring
theorem add_PD {A B:X→X→ℂ}(h:PD A)(k:PD B):PD (fun x y=>A x y+B x y):=by
  obtain ⟨I,iF,c,u,z,H⟩:=h;letI:=iF;obtain ⟨J,jF,d,v,w,G⟩:=k;letI:=jF
  refine ⟨I⊕J,inferInstance,Sum.elim c d,Sum.elim u v,?_,?_⟩
  · rintro (i|j);exacts [z i,w j]
  · intro x y;dsimp only;rw [Fintype.sum_sum_type,H,G];rfl
theorem mul_PD {A B:X→X→ℂ}(h:PD A)(k:PD B):PD (fun x y=>A x y*B x y):=by
  obtain ⟨I,iF,c,u,z,H⟩:=h;letI:=iF;obtain ⟨J,jF,d,v,w,G⟩:=k;letI:=jF
  refine ⟨I×J,inferInstance,fun p=>c p.1*d p.2,fun p=>u p.1*v p.2,fun p=>mul_nonneg (z _) (w _),?_⟩
  intro x y;dsimp only;rw [Fintype.sum_prod_type,H,G,Finset.sum_mul];apply sum_congr rfl;intro i _
  rw [Finset.mul_sum];apply sum_congr rfl;intro j _;simp only [ContinuousMap.mul_apply,Complex.ofReal_mul,map_mul];ring
theorem flip_PD {A:X→X→ℂ}(h:PD A):PD (fun x y=>A y x):=by
  obtain ⟨I,iF,c,u,z,H⟩:=h;letI:=iF
  refine ⟨I,iF,c,fun i=>⟨fun x=>conj (u i x),Complex.continuous_conj.comp (u i).continuous⟩,z,?_⟩
  intro x y;dsimp only;rw [H];apply sum_congr rfl;intro i _
  change _=(c i:ℂ)*conj (u i x)*conj (conj (u i y));rw [starRingEnd_self_apply];ring
theorem zero_PD:PD (fun (_ _:X)=>(0:ℂ)):=by simpa using (scale_PD (X:=X) unit_PD (w:=0) (le_refl 0))
theorem product_PD {ι:Type*}(s:Finset ι)(F:ι→X→X→ℂ)(h:∀i∈s,PD (F i)):PD (fun x y=>∏i∈s,F i x y):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using (unit_PD (X:=X))
  | @insert i s hi ih=>
    simp only [prod_insert hi]
    exact mul_PD (h i (mem_insert_self ..)) (ih (fun j hj=>h j (mem_insert_of_mem hj)))
theorem sum_PD {ι:Type*}(s:Finset ι)(F:ι→X→X→ℂ)(h:∀i∈s,PD (F i)):PD (fun x y=>∑i∈s,F i x y):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using (zero_PD (X:=X))
  | @insert i s hi ih=>
    simp only [sum_insert hi]
    exact add_PD (h i (mem_insert_self ..)) (ih (fun j hj=>h j (mem_insert_of_mem hj)))
theorem pow_PD {F:X→X→ℂ}(h:PD F)(n:ℕ):PD (fun x y=>(F x y)^n):=by
  induction n with
  | zero=>simpa using (unit_PD (X:=X))
  | succ n ih=>simp only [pow_succ];exact mul_PD ih h
#print axioms mul_PD
#print axioms flip_PD
#print axioms product_PD
end LQG.Continuum.HanReflect
