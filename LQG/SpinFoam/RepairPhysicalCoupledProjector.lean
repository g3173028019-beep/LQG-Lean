import Mathlib.LinearAlgebra.Matrix.PosDef
import LQG.SpinFoam.RepairTwoMarginal
import LQG.SpinFoam.RepairCharacterConvolution
namespace LQG.SpinFoam.Edge
open Matrix Finset Complex MeasureTheory
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open scoped Matrix ComplexConjugate ComplexOrder
noncomputable section
set_option maxHeartbeats 420000
attribute [local irreducible] D

lemma component_cont (a b l:ℕ)(x y:TwoIx a b):
    Continuous (fun g=>character l g*twoAction a b g x y) :=
  (char_cont _).mul ((twoAction_cont a b).matrix_elem _ _)

lemma component_integrable (a b l:ℕ)(x y:TwoIx a b):
    Integrable (fun g=>character l g*twoAction a b g x y) H :=
  (component_cont ..).integrable_of_hasCompactSupport (.of_compactSpace _)

lemma component_product_entry (a b l k:ℕ)(x y:TwoIx a b):
    (characterComponent a b l*characterComponent a b k) x y=
      ∫g:SU2,character l g*(∫u:SU2,character k (g⁻¹*u)*twoAction a b u x y ∂H) ∂H:=by
  classical
  have hcont(z:TwoIx a b):Continuous (fun g:SU2=>
      character l g*twoAction a b g x z*(∫h,character k h*twoAction a b h z y ∂H)) :=
    (component_cont ..).mul continuous_const
  simp only [Matrix.mul_apply,characterComponent,Matrix.of_apply,←integral_mul_const]
  rw [←integral_finsetSum univ (fun z _=>(hcont z).integrable_of_hasCompactSupport (.of_compactSpace _))]
  apply integral_congr_ae
  apply ae_of_all
  intro g
  change (∑z:TwoIx a b,character l g*twoAction a b g x z*(∫h,character k h*twoAction a b h z y ∂H))= _
  simp only [mul_assoc]
  rw [←Finset.mul_sum]
  congr 1
  simp_rw [←integral_const_mul]
  rw [←integral_finsetSum univ (fun z _=>
    (component_integrable a b k z y).const_mul (twoAction a b g x z))]
  have he(h:SU2):(∑z:TwoIx a b,twoAction a b g x z*(character k h*twoAction a b h z y))=
      character k h*twoAction a b (g*h) x y:=by
    rw [twoAction_mul,Matrix.mul_apply,Finset.mul_sum]
    exact sum_congr rfl fun z _=>by ring
  simp_rw [he]
  let f(u:SU2):ℂ:=character k (g⁻¹*u)*twoAction a b u x y
  have eq (h:SU2):f (g*h)=character k h*twoAction a b (g*h) x y:=by simp [f,←mul_assoc]
  simp_rw [←eq]
  exact integral_mul_left_eq_self (μ:=H) f g

theorem actual_component_mul (a b l k:ℕ):
    characterComponent a b l*characterComponent a b k=
      if l=k then ((k:ℂ)+1)⁻¹ • characterComponent a b k else 0:=by
  classical
  ext x y
  rw [component_product_entry]
  let f (g u:SU2):ℂ:=character l g*(character k (g⁻¹*u)*twoAction a b u x y)
  have hc:Continuous (fun p:SU2×SU2=>f p.1 p.2):=
    ((char_cont _).comp continuous_fst).mul
     (((char_cont _).comp (continuous_fst.inv.mul continuous_snd)).mul
       (((twoAction_cont a b).matrix_elem _ _).comp continuous_snd))
  have hi:Integrable (fun p:SU2×SU2=>f p.1 p.2) (H.prod H):=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [←integral_const_mul]
  change (∫g,∫u,f g u ∂H ∂H)=_
  rw [integral_integral_swap hi]
  have hf (u:SU2):(∫g,f g u ∂H)=
      (if l=k then character k u/((k:ℂ)+1) else 0)*twoAction a b u x y:=by
    unfold f
    simp_rw [←mul_assoc]
    rw [integral_mul_const,actual_character_convolution]
  simp_rw [hf]
  split_ifs with h
  · simp only [Matrix.smul_apply,characterComponent,Matrix.of_apply,smul_eq_mul]
    simp_rw [div_eq_mul_inv,show ∀ g:SU2,character k g*((k:ℂ)+1)⁻¹*twoAction a b g x y=
      ((k:ℂ)+1)⁻¹*(character k g*twoAction a b g x y) from fun g=>by ring,integral_const_mul]
  · simp


lemma twoAction_inv (a b:ℕ)(g:SU2):twoAction a b g⁻¹=(twoAction a b g)ᴴ:=by
  ext x y
  simp [twoAction,actualD_inv,Matrix.conjTranspose_apply]

theorem actual_component_sa (a b k:ℕ):(characterComponent a b k)ᴴ=characterComponent a b k:=by
  ext x y
  change star (∫g,character k g*twoAction a b g y x ∂H)=_
  rw [Complex.star_def,←integral_conj]
  calc
    _ = ∫g:SU2,character k g⁻¹*twoAction a b g⁻¹ x y ∂H:=by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change star (character k g*twoAction a b g y x)=character k g⁻¹*twoAction a b g⁻¹ x y
      rw [actual_character_inv,twoAction_inv,Matrix.conjTranspose_apply]
      rw [star_mul',real_character]
    _ = _ := integral_inv_eq_self (fun g:SU2=>character k g*twoAction a b g x y) H

def coupledProjector (a b k:ℕ):Matrix (TwoIx a b) (TwoIx a b) ℂ :=
  ((k:ℂ)+1) • characterComponent a b k

theorem coupledProjector_sa(a b k:ℕ):(coupledProjector a b k)ᴴ=coupledProjector a b k:=by
  simp [coupledProjector,Matrix.conjTranspose_smul,actual_component_sa]

theorem coupledProjector_mul(a b l k:ℕ):
    coupledProjector a b l*coupledProjector a b k=
      if l=k then coupledProjector a b k else 0:=by
  unfold coupledProjector
  rw [Matrix.smul_mul,Matrix.mul_smul,actual_component_mul]
  split_ifs with h
  · subst l
    simp only [smul_smul]
    have hn:(k:ℂ)+1≠0:=by exact_mod_cast (Nat.succ_ne_zero k)
    rw [mul_inv_cancel₀ hn,mul_one]
  · simp

theorem coupledProjector_idem(a b k:ℕ):coupledProjector a b k*coupledProjector a b k=coupledProjector a b k:=by simp [coupledProjector_mul]

lemma coupledProjector_trace (a b k:ℕ):
    (coupledProjector a b k).trace=((k:ℂ)+1)*
      ∑i:Channel a b,(if k=sizeAt a b i then (1:ℂ) else 0):=by
  classical
  simp only [coupledProjector,Matrix.trace_smul,smul_eq_mul]
  congr 1
  unfold characterComponent Matrix.trace
  simp only [Matrix.diag_apply,Matrix.of_apply]
  rw [←integral_finsetSum univ (fun x _=>component_integrable a b k x x)]
  have he(g:SU2):(∑x:TwoIx a b,character k g*twoAction a b g x x)=
      character k g*(character a g*character b g):=by
    rw [←mul_sum]
    congr 1
    simp only [twoAction,Matrix.of_apply,Fintype.sum_prod_type,character,Matrix.trace,Matrix.diag_apply,
      Finset.mul_sum,Finset.sum_mul]
    rw [sum_comm]
  simp_rw [he,character_fusion,mul_sum]
  rw [integral_finsetSum (f:=fun i:Channel a b=>fun g:SU2=>character k g*character (sizeAt a b i) g) univ (fun i _=>
    ((char_cont k).mul (char_cont (sizeAt a b i))).integrable_of_hasCompactSupport (.of_compactSpace _))]
  apply sum_congr rfl
  intro i _
  simpa only [real_character] using character_orthonormal k (sizeAt a b i)

#print axioms coupledProjector_sa
#print axioms coupledProjector_mul
#print axioms coupledProjector_trace


theorem projector_absent (a b k:ℕ)(h:∀i:Channel a b,k≠sizeAt a b i):coupledProjector a b k=0:=by
  have ht:(coupledProjector a b k).trace=0:=by
    rw [coupledProjector_trace]
    simp [h]
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [coupledProjector_sa,coupledProjector_idem,ht]

lemma channel_size_inj (a b:ℕ):Function.Injective (sizeAt a b):=by
  intro i j h
  have hi:=i.isLt
  have hj:=j.isLt
  apply Fin.ext
  unfold sizeAt at h
  omega

def pairedProjection (a b c d:ℕ):Matrix (TwoIx a b) (TwoIx a b) ℂ :=
  ∑k:Channel c d,coupledProjector a b (sizeAt c d k)

theorem pairedProjection_sa(a b c d:ℕ):(pairedProjection a b c d)ᴴ=pairedProjection a b c d:=by
  unfold pairedProjection
  simp [Matrix.conjTranspose_sum,coupledProjector_sa]

theorem pairedProjection_idem(a b c d:ℕ):
    pairedProjection a b c d*pairedProjection a b c d=pairedProjection a b c d:=by
  classical
  unfold pairedProjection
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum,coupledProjector_mul]
  have h(i j:Channel c d):sizeAt c d i=sizeAt c d j ↔ i=j:=
    ⟨fun hh=>channel_size_inj c d hh,congrArg _⟩
  simp_rw [h]
  simp

lemma projector_psd(a b k:ℕ):(coupledProjector a b k).PosSemidef:=by
  have h:=Matrix.posSemidef_conjTranspose_mul_self (coupledProjector a b k)
  simpa only [coupledProjector_sa,coupledProjector_idem] using h

lemma complement_psd(a b c d:ℕ):
    (1-pairedProjection a b c d).PosSemidef:=by
  have h:=Matrix.posSemidef_conjTranspose_mul_self (1-pairedProjection a b c d)
  simpa only [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,pairedProjection_sa,sub_mul,mul_sub,
    Matrix.one_mul,Matrix.mul_one,pairedProjection_idem,sub_self,sub_zero] using h

lemma component_real_projector(a b k:ℕ):characterComponent a b k=((k:ℝ)+1)⁻¹ • coupledProjector a b k:=by
  unfold coupledProjector
  rw [←algebraMap_smul ℂ]
  change characterComponent a b k = (((((k:ℝ)+1)⁻¹:ℝ):ℂ)) • (((k:ℂ)+1) • characterComponent a b k)
  simp only [Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,smul_smul]
  have hn:(k:ℂ)+1≠0:=by exact_mod_cast (Nat.succ_ne_zero k)
  rw [inv_mul_cancel₀ hn,one_smul]

lemma sizeAt_lower_diff (a b:ℕ)(i:Channel a b):max a b-min a b≤sizeAt a b i:=by
  have h:=i.isLt
  unfold sizeAt
  omega

def differenceWeight(a b:ℕ):ℝ := (((max a b-min a b:ℕ):ℝ)+1)⁻¹

theorem source_marginal_psd_bound (a b c d:ℕ):
    (differenceWeight a b • (1:Matrix (TwoIx a b) (TwoIx a b) ℂ)-twoMarginal a b c d).PosSemidef:=by
  rw [actual_two_marginal_components]
  simp_rw [component_real_projector]
  let W:=differenceWeight a b
  let f(k:Channel c d):Matrix (TwoIx a b) (TwoIx a b) ℂ:=
    (W-((sizeAt c d k:ℝ)+1)⁻¹) • coupledProjector a b (sizeAt c d k)
  have hw:0≤W:=by unfold W differenceWeight;positivity
  have H(k:Channel c d): (f k).PosSemidef:=by
    by_cases h:∃i:Channel a b,sizeAt c d k=sizeAt a b i
    · obtain ⟨i,hi⟩:=h
      unfold f
      apply (projector_psd ..).smul
      apply sub_nonneg.mpr
      rw [hi]
      unfold W differenceWeight
      apply inv_anti₀ (by positivity)
      have he : ((max a b-min a b:ℕ):ℝ) ≤ (sizeAt a b i:ℝ) := by exact_mod_cast sizeAt_lower_diff a b i
      linarith
    · have hh:=projector_absent a b (sizeAt c d k) (by simpa only [not_exists] using h)
      simp [f,hh,Matrix.PosSemidef.zero]
  have Hp: (∑k:Channel c d,f k).PosSemidef:=Matrix.posSemidef_sum _ (fun k _=>H k)
  have Hc:= (complement_psd a b c d).smul hw
  have he: W • (1:Matrix (TwoIx a b) (TwoIx a b) ℂ)-∑k:Channel c d,((sizeAt c d k:ℝ)+1)⁻¹ • coupledProjector a b (sizeAt c d k)=
      W • (1-pairedProjection a b c d)+∑k:Channel c d,f k:=by
    unfold pairedProjection f
    simp only [smul_sub,Finset.smul_sum,sub_smul,Finset.sum_sub_distrib]
    abel
  rw [he]
  exact Hc.add Hp

#print axioms source_marginal_psd_bound

#print axioms actual_component_mul
end
end LQG.SpinFoam.Edge
