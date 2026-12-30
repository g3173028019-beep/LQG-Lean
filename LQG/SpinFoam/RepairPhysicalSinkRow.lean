import LQG.SpinFoam.RepairPhysicalCoupledProjector
namespace LQG.SpinFoam.Edge
open Matrix Finset Complex MeasureTheory
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open scoped Matrix ComplexConjugate ComplexOrder
noncomputable section
set_option maxHeartbeats 420000
attribute [local irreducible] D

abbrev TripleIx(a b c:ℕ):=TwoIx a b×Fin (c+1)

def tripleAction(a b c:ℕ)(g:SU2):Matrix (TripleIx a b c) (TripleIx a b c) ℂ :=
    Matrix.of fun x y=>twoAction a b g x.1 y.1*D c g x.2 y.2

lemma tripleAction_cont(a b c:ℕ):Continuous (tripleAction a b c):=by
  apply continuous_matrix
  intro x y
  exact ((twoAction_cont a b).matrix_elem ..).mul ((Dc c).matrix_elem ..)

lemma tripleAction_mul(a b c:ℕ)(g h:SU2):tripleAction a b c (g*h)=tripleAction a b c g*tripleAction a b c h:=by
  ext x y
  simp only [tripleAction,Matrix.of_apply,twoAction_mul,Dmul,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  ring

def tripleMarginal(a b c d:ℕ):Matrix (TripleIx a b c) (TripleIx a b c) ℂ:=
  Matrix.of fun x y=>∑z:Fin (d+1),
    edgeProjector (fourSpins a b c d)
      (fourIx a b c d x.1 (x.2,z)) (fourIx a b c d y.1 (y.2,z))

def tripleComponent(a b c l:ℕ):Matrix (TripleIx a b c) (TripleIx a b c) ℂ:=
  Matrix.of fun x y=>∫g:SU2,character l g*tripleAction a b c g x y ∂H

theorem triple_marginal_component(a b c d:ℕ):
    tripleMarginal a b c d=tripleComponent a b c d:=by
  ext x y
  have h(z:Fin (d+1)):Integrable (fun g=>action (fourSpins a b c d) g
    (fourIx a b c d x.1 (x.2,z)) (fourIx a b c d y.1 (y.2,z))) H:=
    (action_cont ..).integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold tripleMarginal edgeProjector tripleComponent
  simp only [Matrix.of_apply]
  rw [←integral_finsetSum univ (fun z _=>h z)]
  apply integral_congr_ae
  apply ae_of_all
  intro g
  change (∑z:Fin (d+1),action (fourSpins a b c d) g
      (fourIx a b c d x.1 (x.2,z)) (fourIx a b c d y.1 (y.2,z)))=_
  simp only [character,Matrix.trace,Matrix.diag_apply,tripleAction,Matrix.of_apply,Finset.sum_mul]
  apply sum_congr rfl
  intro z _
  simp only [action,Matrix.of_apply,Fin.prod_univ_four]
  change D a g x.1.1 y.1.1*D b g x.1.2 y.1.2*D c g x.2 y.2*D d g z z=_
  unfold twoAction
  simp only [Matrix.of_apply]
  ring
lemma tripleComponent_cont (a b c l:ℕ)(x y:TripleIx a b c):
    Continuous (fun g=>character l g*tripleAction a b c g x y) :=
  (char_cont _).mul ((tripleAction_cont a b c).matrix_elem _ _)

lemma tripleComponent_integrable (a b c l:ℕ)(x y:TripleIx a b c):
    Integrable (fun g=>character l g*tripleAction a b c g x y) H :=
  (tripleComponent_cont ..).integrable_of_hasCompactSupport (.of_compactSpace _)

lemma tripleComponent_product_entry (a b c l k:ℕ)(x y:TripleIx a b c):
    (tripleComponent a b c l*tripleComponent a b c k) x y=
      ∫g:SU2,character l g*(∫u:SU2,character k (g⁻¹*u)*tripleAction a b c u x y ∂H) ∂H:=by
  classical
  have hcont(z:TripleIx a b c):Continuous (fun g:SU2=>
      character l g*tripleAction a b c g x z*(∫h,character k h*tripleAction a b c h z y ∂H)) :=
    (tripleComponent_cont ..).mul continuous_const
  simp only [Matrix.mul_apply,tripleComponent,Matrix.of_apply,←integral_mul_const]
  rw [←integral_finsetSum univ (fun z _=>(hcont z).integrable_of_hasCompactSupport (.of_compactSpace _))]
  apply integral_congr_ae
  apply ae_of_all
  intro g
  change (∑z:TripleIx a b c,character l g*tripleAction a b c g x z*(∫h,character k h*tripleAction a b c h z y ∂H))= _
  simp only [mul_assoc]
  rw [←Finset.mul_sum]
  congr 1
  simp_rw [←integral_const_mul]
  rw [←integral_finsetSum univ (fun z _=>
    (tripleComponent_integrable a b c k z y).const_mul (tripleAction a b c g x z))]
  have he(h:SU2):(∑z:TripleIx a b c,tripleAction a b c g x z*(character k h*tripleAction a b c h z y))=
      character k h*tripleAction a b c (g*h) x y:=by
    rw [tripleAction_mul,Matrix.mul_apply,Finset.mul_sum]
    exact sum_congr rfl fun z _=>by ring
  simp_rw [he]
  let f(u:SU2):ℂ:=character k (g⁻¹*u)*tripleAction a b c u x y
  have eq (h:SU2):f (g*h)=character k h*tripleAction a b c (g*h) x y:=by simp [f,←mul_assoc]
  simp_rw [←eq]
  exact integral_mul_left_eq_self (μ:=H) f g

theorem actual_tripleComponent_mul (a b c l k:ℕ):
    tripleComponent a b c l*tripleComponent a b c k=
      if l=k then ((k:ℂ)+1)⁻¹ • tripleComponent a b c k else 0:=by
  classical
  ext x y
  rw [tripleComponent_product_entry]
  let f (g u:SU2):ℂ:=character l g*(character k (g⁻¹*u)*tripleAction a b c u x y)
  have hc:Continuous (fun p:SU2×SU2=>f p.1 p.2):=
    ((char_cont _).comp continuous_fst).mul
     (((char_cont _).comp (continuous_fst.inv.mul continuous_snd)).mul
       (((tripleAction_cont a b c).matrix_elem _ _).comp continuous_snd))
  have hi:Integrable (fun p:SU2×SU2=>f p.1 p.2) (H.prod H):=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [←integral_const_mul]
  change (∫g,∫u,f g u ∂H ∂H)=_
  rw [integral_integral_swap hi]
  have hf (u:SU2):(∫g,f g u ∂H)=
      (if l=k then character k u/((k:ℂ)+1) else 0)*tripleAction a b c u x y:=by
    unfold f
    simp_rw [←mul_assoc]
    rw [integral_mul_const,actual_character_convolution]
  simp_rw [hf]
  split_ifs with h
  · simp only [Matrix.smul_apply,tripleComponent,Matrix.of_apply,smul_eq_mul]
    simp_rw [div_eq_mul_inv,show ∀ g:SU2,character k g*((k:ℂ)+1)⁻¹*tripleAction a b c g x y=
      ((k:ℂ)+1)⁻¹*(character k g*tripleAction a b c g x y) from fun g=>by ring,integral_const_mul]
  · simp


lemma tripleAction_inv (a b c:ℕ)(g:SU2):tripleAction a b c g⁻¹=(tripleAction a b c g)ᴴ:=by
  ext x y
  simp [tripleAction,twoAction_inv,actualD_inv,Matrix.conjTranspose_apply]

theorem actual_tripleComponent_sa (a b c k:ℕ):(tripleComponent a b c k)ᴴ=tripleComponent a b c k:=by
  ext x y
  change star (∫g,character k g*tripleAction a b c g y x ∂H)=_
  rw [Complex.star_def,←integral_conj]
  calc
    _ = ∫g:SU2,character k g⁻¹*tripleAction a b c g⁻¹ x y ∂H:=by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change star (character k g*tripleAction a b c g y x)=character k g⁻¹*tripleAction a b c g⁻¹ x y
      rw [actual_character_inv,tripleAction_inv,Matrix.conjTranspose_apply]
      rw [star_mul',real_character]
    _ = _ := integral_inv_eq_self (fun g:SU2=>character k g*tripleAction a b c g x y) H

def tripleProjector (a b c k:ℕ):Matrix (TripleIx a b c) (TripleIx a b c) ℂ :=
  ((k:ℂ)+1) • tripleComponent a b c k

theorem tripleProjector_sa(a b c k:ℕ):(tripleProjector a b c k)ᴴ=tripleProjector a b c k:=by
  simp [tripleProjector,Matrix.conjTranspose_smul,actual_tripleComponent_sa]

theorem tripleProjector_mul(a b c l k:ℕ):
    tripleProjector a b c l*tripleProjector a b c k=
      if l=k then tripleProjector a b c k else 0:=by
  unfold tripleProjector
  rw [Matrix.smul_mul,Matrix.mul_smul,actual_tripleComponent_mul]
  split_ifs with h
  · subst l
    simp only [smul_smul]
    have hn:(k:ℂ)+1≠0:=by exact_mod_cast (Nat.succ_ne_zero k)
    rw [mul_inv_cancel₀ hn,mul_one]
  · simp

theorem tripleProjector_idem(a b c k:ℕ):tripleProjector a b c k*tripleProjector a b c k=tripleProjector a b c k:=by simp [tripleProjector_mul]


lemma tripleComponent_real_projector(a b c k:ℕ):
    tripleComponent a b c k=((k:ℝ)+1)⁻¹ • tripleProjector a b c k:=by
  unfold tripleProjector
  rw [←algebraMap_smul ℂ]
  change tripleComponent a b c k = (((((k:ℝ)+1)⁻¹:ℝ):ℂ)) • (((k:ℂ)+1) • tripleComponent a b c k)
  simp only [Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,smul_smul]
  have hn:(k:ℂ)+1≠0:=by exact_mod_cast (Nat.succ_ne_zero k)
  rw [inv_mul_cancel₀ hn,one_smul]

def sinkProjection(a b c:ℕ)(bin:Finset ℕ):Matrix (TripleIx a b c) (TripleIx a b c) ℂ:=
  ∑n∈bin,tripleProjector a b c n

lemma sinkProjection_sa(a b c:ℕ)(bin:Finset ℕ):
    (sinkProjection a b c bin)ᴴ=sinkProjection a b c bin:=by
  unfold sinkProjection
  simp [Matrix.conjTranspose_sum,tripleProjector_sa]

lemma sinkProjection_idem(a b c:ℕ)(bin:Finset ℕ):
    sinkProjection a b c bin*sinkProjection a b c bin=sinkProjection a b c bin:=by
  classical
  unfold sinkProjection
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum,tripleProjector_mul]
  apply sum_congr rfl
  intro n hn
  simp [hn]

lemma tripleProjector_psd(a b c k:ℕ):(tripleProjector a b c k).PosSemidef:=by
  have h:=Matrix.posSemidef_conjTranspose_mul_self (tripleProjector a b c k)
  simpa only [tripleProjector_sa,tripleProjector_idem] using h

lemma sinkComplement_psd(a b c:ℕ)(bin:Finset ℕ):
    (1-sinkProjection a b c bin).PosSemidef:=by
  have h:=Matrix.posSemidef_conjTranspose_mul_self (1-sinkProjection a b c bin)
  simpa only [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,sinkProjection_sa,sub_mul,mul_sub,
    Matrix.one_mul,Matrix.mul_one,sinkProjection_idem,sub_self,sub_zero] using h

/-- Genuine full sink-side all-color normalized tag row squared norm
≤ 1/minimal actual outgoing dimension. The source is the physical
triple magnetic carrier, with all original invariant tags retained. -/
theorem actual_sink_row_psd(a b c L:ℕ)(bin:Finset ℕ)(hbin:∀n∈bin,L≤n):
    (((L:ℝ)+1)⁻¹ • (1:Matrix (TripleIx a b c) (TripleIx a b c) ℂ)-
      ∑n∈bin,tripleMarginal a b c n).PosSemidef:=by
  simp_rw [triple_marginal_component,tripleComponent_real_projector]
  let W:=((L:ℝ)+1)⁻¹
  let f(n:ℕ):Matrix (TripleIx a b c) (TripleIx a b c) ℂ:=
    (W-((n:ℝ)+1)⁻¹) • tripleProjector a b c n
  have hw:0≤W:=by unfold W;positivity
  have hp:(∑n∈bin,f n).PosSemidef:=by
    apply Matrix.posSemidef_sum
    intro n hn
    apply (tripleProjector_psd ..).smul
    apply sub_nonneg.mpr
    unfold W
    apply inv_anti₀ (by positivity)
    have h:(L:ℝ)≤(n:ℝ):=by exact_mod_cast hbin n hn
    linarith
  have hc:=(sinkComplement_psd a b c bin).smul hw
  have he:W • (1:Matrix (TripleIx a b c) (TripleIx a b c) ℂ)-∑n∈bin,((n:ℝ)+1)⁻¹ • tripleProjector a b c n=
      W • (1-sinkProjection a b c bin)+∑n∈bin,f n:=by
    unfold sinkProjection f
    simp only [smul_sub,Finset.smul_sum,sub_smul,Finset.sum_sub_distrib]
    abel
  rw [he]
  exact hc.add hp

#print axioms triple_marginal_component
#print axioms actual_tripleComponent_mul
#print axioms actual_sink_row_psd
end
end LQG.SpinFoam.Edge
