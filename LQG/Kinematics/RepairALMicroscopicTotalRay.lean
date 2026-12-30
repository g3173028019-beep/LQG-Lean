import LQG.Kinematics.RepairALFourRayGauss

/-! The microscopic signed AL sum has exactly the original four total
rays, including arbitrary numbers of contact-order loop endpoints.
The regrouping uses the oriented determinant and genuinely commuting
distinct endpoint matrices. No assumption on the number of loops or
the microscopic ordering is required. -/
noncomputable section
namespace LQG.Kinematics.ALFourRay
open LQG.Geometry.PauliGrasp LQG.Geometry.ALGauss
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.FluxTetrahedron
open Matrix Finset

section Oriented
variable {E : Type} [Fintype E] [LinearOrder E]

private theorem jac_swap_first (a b c:V) : jac b a c= -jac a b c := by
  simp [jac,cross_apply,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail]
  ring
private theorem jac_swap_last (a b c:V) : jac a c b= -jac a b c := by
  simp [jac,cross_apply,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail]
  ring
private theorem jac_repeat (a b c:V) (h:a=b∨a=c∨b=c) : jac a b c=0 := by
  rcases h with rfl|rfl|rfl <;>
    simp [jac,cross_apply,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail] <;> ring

private theorem orient_swap_first (T:E→V) (i j k:E) :
    orientation T (j,i,k)= -orientation T (i,j,k) := by
  unfold orientation
  rw [jac_swap_first (T i) (T j) (T k)]
  simp only [neg_pos,neg_lt_zero]
  by_cases h : 0<jac (T i) (T j) (T k) <;>
    by_cases h' : jac (T i) (T j) (T k)<0 <;> simp [h,h'] <;> linarith
private theorem orient_swap_last (T:E→V) (i j k:E) :
    orientation T (i,k,j)= -orientation T (i,j,k) := by
  unfold orientation
  rw [jac_swap_last (T i) (T j) (T k)]
  simp only [neg_pos,neg_lt_zero]
  by_cases h : 0<jac (T i) (T j) (T k) <;>
    by_cases h' : jac (T i) (T j) (T k)<0 <;> simp [h,h'] <;> linarith

private theorem microscopic_swap_last (n:E→ℕ) (i j k:E) (h:j≠k) :
    grasp (geomLegs n) (i,k,j)= -grasp (geomLegs n) (i,j,k) := by
  let J := geomLegs n
  have move (a b c:Axis) : J i a*J k b*J j c=J i a*J j c*J k b := by
    rw [Matrix.mul_assoc,legs_commute n k j h.symm b c,← Matrix.mul_assoc]
  change grasp J (i,k,j)=_
  simp only [grasp,move]
  noncomm_ring

private theorem microscopic_swap_first (n:E→ℕ) (i j k:E) (h:i≠j) :
    grasp (geomLegs n) (j,i,k)= -grasp (geomLegs n) (i,j,k) := by
  let J := geomLegs n
  have move (a b c:Axis) : J j a*J i b*J k c=J i b*J j a*J k c := by
    rw [legs_commute n j i h.symm a b]
  change grasp J (j,i,k)=_
  simp only [grasp,move]
  noncomm_ring

def microscopicTerm (n:E→ℕ) (T:E→V) (t:Triple E) : M n :=
  (orientation T t:ℂ) • grasp (geomLegs n) t

theorem microscopic_term_zero (n:E→ℕ) (T:E→V) (i j k:E)
    (h:T i=T j∨T i=T k∨T j=T k) :
    microscopicTerm n T (i,j,k)=0 := by
  have hz := jac_repeat (T i) (T j) (T k) h
  simp [microscopicTerm,orientation,hz]

theorem microscopic_term_swap_first (n:E→ℕ) (T:E→V) (i j k:E) :
    microscopicTerm n T (j,i,k)=microscopicTerm n T (i,j,k) := by
  by_cases h:i=j
  · subst j; rfl
  · unfold microscopicTerm
    rw [orient_swap_first,microscopic_swap_first n i j k h,Complex.ofReal_neg,neg_smul,smul_neg,neg_neg]

theorem microscopic_term_swap_last (n:E→ℕ) (T:E→V) (i j k:E) :
    microscopicTerm n T (i,k,j)=microscopicTerm n T (i,j,k) := by
  by_cases h:j=k
  · subst k; rfl
  · unfold microscopicTerm
    rw [orient_swap_last,microscopic_swap_last n i j k h,Complex.ofReal_neg,neg_smul,smul_neg,neg_neg]
end Oriented

section SymmetricTriple
variable {E A:Type} [Fintype E] [LinearOrder E] [AddCommMonoid A]
private def s12 : Triple E ≃ Triple E where
  toFun t := (t.2.1,t.1,t.2.2)
  invFun t := (t.2.1,t.1,t.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
private def s23 : Triple E ≃ Triple E where
  toFun t := (t.1,t.2.2,t.2.1)
  invFun t := (t.1,t.2.2,t.2.1)
  left_inv _ := rfl
  right_inv _ := rfl
private def sortedTerm (f:Triple E→A) (t:Triple E) : A :=
  if t.1<t.2.1 ∧ t.2.1<t.2.2 then f t else 0

/-- Six distinct orderings contribute equally to the unordered sum.
Repeated labels vanish; genuine orientation and flux swaps establish
the required symmetric weighted integrand below. -/
private theorem ordered_sum_six (f:Triple E→A)
    (hs1:∀ i j k, f (j,i,k)=f (i,j,k))
    (hs2:∀ i j k, f (i,k,j)=f (i,j,k))
    (hz:∀ i j k, i=j∨i=k∨j=k→f (i,j,k)=0) :
    (∑ t:Triple E, f t)=6 • (∑ t∈triples (ι:=E), f t) := by
  let a := sortedTerm f
  have hp (i j k:E) : f (i,j,k)=
      a (i,j,k)+a (i,k,j)+a (j,i,k)+a (j,k,i)+a (k,i,j)+a (k,j,i) := by
    have h1:=hs1 i j k
    have h2:=hs2 i j k
    have h3:=hs2 j i k
    have h4:=hs1 i k j
    have h5:=hs1 j k i
    rcases lt_trichotomy i j with h_ij|h_eij|h_ji <;>
      rcases lt_trichotomy i k with h_ik|h_eik|h_ki <;>
      rcases lt_trichotomy j k with h_jk|h_ejk|h_kj <;>
      simp only [a,sortedTerm,Prod.fst,Prod.snd] <;>
      grind [lt_irrefl,lt_asymm,lt_trans,add_zero,zero_add]
  have hsum : (∑ t:Triple E, f t)=(∑ t:Triple E, (
      a t+a (s23 t)+a (s12 t)+a (s23 (s12 t))+
      a (s12 (s23 t))+a (s12 (s23 (s12 t))))) := by
    apply Finset.sum_congr rfl
    rintro ⟨i,j,k⟩ _
    exact hp i j k
  rw [hsum]
  simp only [Finset.sum_add_distrib]
  have e1 := (s23 (E:=E)).sum_comp a
  have e2 := (s12 (E:=E)).sum_comp a
  have e3 := (s12 (E:=E)).sum_comp (a∘s23)
  have e4 := (s23 (E:=E)).sum_comp (a∘s12)
  have e5 := (s12 (E:=E)).sum_comp (a∘s12∘s23)
  simp only [Function.comp_apply] at e3 e4 e5
  simp only [e1,e2,e3,e4,e5]
  have h : ∑ t:Triple E, a t=∑ t∈triples (ι:=E),f t := by
    simp [a,sortedTerm,triples,Finset.sum_filter]
  rw [h]
  abel
end SymmetricTriple

variable {E:Type} [Fintype E] [LinearOrder E]
theorem microscopic_all_six (n:E→ℕ) (T:E→V) :
    (∑ t:Triple E, microscopicTerm n T t)=6 • actualQ n T :=
  ordered_sum_six (microscopicTerm n T) (microscopic_term_swap_first n T)
    (microscopic_term_swap_last n T)
    (fun i j k h=>microscopic_term_zero n T i j k
      (by rcases h with rfl|rfl|rfl <;> simp))


def rayMap (r:E→Fin 4) (t:Triple E):Triple (Fin 4) := (r t.1,r t.2.1,r t.2.2)
def groupedTerm (n:E→ℕ) (r:E→Fin 4) (τ:Fin 4→V) (t:Triple (Fin 4)):M n :=
  (orientation τ t:ℂ) • grasp (rayLegs n r) t

private theorem grouped_term_zero (n:E→ℕ) (r:E→Fin 4) (τ:Fin 4→V) (i j k:Fin 4)
    (h:i=j∨i=k∨j=k) :
    groupedTerm n r τ (i,j,k)=0 := by
  have hz : jac (τ i) (τ j) (τ k)=0 :=
    jac_repeat _ _ _ (by rcases h with rfl|rfl|rfl <;> simp)
  simp [groupedTerm,orientation,hz]

private theorem grouped_term_swap_first (n:E→ℕ) (r:E→Fin 4) (τ:Fin 4→V) (i j k:Fin 4) :
    groupedTerm n r τ (j,i,k)=groupedTerm n r τ (i,j,k) := by
  by_cases h:i=j
  · subst j; rfl
  · unfold groupedTerm
    rw [orient_swap_first,swap_grasp_first n r i j k h,Complex.ofReal_neg,neg_smul,smul_neg,neg_neg]

private theorem grouped_term_swap_last (n:E→ℕ) (r:E→Fin 4) (τ:Fin 4→V) (i j k:Fin 4) :
    groupedTerm n r τ (i,k,j)=groupedTerm n r τ (i,j,k) := by
  by_cases h:j=k
  · subst k; rfl
  · unfold groupedTerm
    rw [orient_swap_last,swap_grasp_last n r i j k h,Complex.ofReal_neg,neg_smul,smul_neg,neg_neg]

private theorem grouped_all_six (n:E→ℕ) (r:E→Fin 4) (τ:Fin 4→V) :
    (∑ t:Triple (Fin 4), groupedTerm n r τ t)=6 • groupedOrientation n r τ := by
  rw [ordered_sum_six (groupedTerm n r τ) (grouped_term_swap_first n r τ)
    (grouped_term_swap_last n r τ) (grouped_term_zero n r τ)]
  have ht : triples (ι:=Fin 4) = {(0,1,2),(0,1,3),(0,2,3),(1,2,3)} := by decide
  rw [ht]
  simp [groupedTerm,groupedOrientation]
  abel

/-- Exact expansion of each genuine grouped flux product into all
its microscopic constituent fluxes. -/
theorem grasp_ray_expand (n:E→ℕ) (r:E→Fin 4) (a b c:Fin 4) :
    grasp (rayLegs n r) (a,b,c)=
      ∑ i∈Finset.univ.filter (fun e=>r e=a),
      ∑ j∈Finset.univ.filter (fun e=>r e=b),
      ∑ k∈Finset.univ.filter (fun e=>r e=c), grasp (geomLegs n) (i,j,k) := by
  have hrev (F:E→E→E→M n) :
      (∑ k∈Finset.univ.filter (fun e=>r e=c),
        ∑ j∈Finset.univ.filter (fun e=>r e=b),
        ∑ i∈Finset.univ.filter (fun e=>r e=a), F i j k)=
      ∑ i∈Finset.univ.filter (fun e=>r e=a),
        ∑ j∈Finset.univ.filter (fun e=>r e=b),
        ∑ k∈Finset.univ.filter (fun e=>r e=c), F i j k := by
    rw [Finset.sum_comm]
    calc
      _=(∑ j∈Finset.univ.filter (fun e=>r e=b),
        ∑ i∈Finset.univ.filter (fun e=>r e=a),
        ∑ k∈Finset.univ.filter (fun e=>r e=c), F i j k) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_comm]
      _=_ := Finset.sum_comm
  simp only [rayLegs,grasp,Finset.sum_mul,Finset.mul_sum,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,hrev]

private theorem grouped_fiber (n:E→ℕ) (r:E→Fin 4) (τ:Fin 4→V)
    (a b c:Fin 4) :
    (∑ t∈Finset.univ.filter (fun t:Triple E=>rayMap r t=(a,b,c)),
      microscopicTerm n (τ∘r) t)=groupedTerm n r τ (a,b,c) := by
  have hs :
    (∑ t∈Finset.univ.filter (fun t:Triple E=>rayMap r t=(a,b,c)),
      microscopicTerm n (τ∘r) t)=
    ∑ i:E,∑ j:E,∑ k:E, if r i=a ∧ r j=b ∧ r k=c then
      (orientation τ (a,b,c):ℂ) • grasp (geomLegs n) (i,j,k) else 0 := by
    rw [Finset.sum_filter,Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    by_cases ha:r i=a <;> by_cases hb:r j=b <;> by_cases hc:r k=c <;>
      simp [rayMap,microscopicTerm,orientation,Function.comp_apply,ha,hb,hc]
  rw [hs]
  unfold groupedTerm
  rw [grasp_ray_expand]
  simp only [Finset.smul_sum,Finset.sum_filter,smul_ite,smul_zero]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi:r i=a
  · simp only [hi,true_and,if_true,Finset.smul_sum,smul_ite,smul_zero]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj:r j=b
    · simp only [hj,true_and,if_true]
    · simp [hj]
  · simp [hi]

/-- Actual microscopic AL cubic equals its four-total-ray grouped
matrix before applying the quantum Gauss law, in any edge order. -/
theorem microscopic_grouped_eq (n:E→ℕ) (r:E→Fin 4) (τ:Fin 4→V) :
    actualQ n (τ∘r)=groupedOrientation n r τ := by
  have hf := Finset.sum_fiberwise (Finset.univ : Finset (Triple E)) (rayMap r)
    (microscopicTerm n (τ∘r))
  have hh : (∑ t:Triple E, microscopicTerm n (τ∘r) t)=
      ∑ q:Triple (Fin 4), groupedTerm n r τ q := by
    rw [← hf]
    apply Finset.sum_congr rfl
    rintro ⟨a,b,c⟩ _
    exact grouped_fiber n r τ a b c
  rw [microscopic_all_six,grouped_all_six] at hh
  ext i j
  have he := congrArg (fun M:M n => M i j) hh
  simp only [Matrix.smul_apply,nsmul_eq_mul] at he
  exact mul_left_cancel₀ (by norm_num : (6:ℂ)≠0) he

/-- The precise original AL signed cubic on true Gauss vectors. -/
theorem microscopic_four_ray_reduce (n:E→ℕ) (r:E→Fin 4) (τ:Fin 4→V)
    (v:XStar n) (hv:gauss (geomLegs n) v) :
    actualQ n (τ∘r) *ᵥv=(sigma τ:ℂ) • (grasp (rayLegs n r) (0,1,2)*ᵥv) := by
  rw [microscopic_grouped_eq]
  exact groupedOrientation_reduce n r τ v hv

#print axioms microscopic_grouped_eq
#print axioms microscopic_four_ray_reduce

#print axioms microscopic_all_six
end LQG.Kinematics.ALFourRay
