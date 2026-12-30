import LQG.Continuum.LorentzMeasuredOperator
import LQG.Continuum.HanHypercubeStar
/-! Each finite plaquette is now defined by original CP¹ spinor measurements,
rather than by an opaque angular selector. Several true corners on one traced
word contribute their *product* of radial caps. -/
noncomputable section
open Matrix Complex Real MeasureTheory Finset
namespace LQG.Continuum.BoostRadial
open BoostJet LQG.SpinFoam LQG.SpinFoam.Magnetic LQG.SpinFoam.LightlikePort
open LQG.Kinematics.Graph.Spin
def cap (G:Frame):ℝ:=polarEnvelope (coshDist G)
theorem cap_pos (G:Frame):0<cap G:=lt_min (by norm_num) (div_pos (by norm_num) (by linarith [coshDist_at_least_one G]))
theorem cap_one (G:Frame):cap G≤1:=min_le_left _ _
theorem actual_scaled (g:ℝ){n:ℕ}(hn:0<n)(G:Frame):scaledContr (operator g n G) (cap G):=by
  let R:=Real.arcosh (coshDist G)
  obtain ⟨u,v,K⟩:=exists_positive_cartan G
  have K':G=LQG.SpinFoam.Edge.embed u*cartanFrame (2*(R/2))*LQG.SpinFoam.Edge.embed v:=by
    simpa only [show 2*(R/2)=R by ring] using K
  rw [actual_dress g n G u v (R/2) K',dress]
  apply scaled_right _ (unitary_contract _ (Dstar n u⁻¹))
  apply scaled_left (unitary_contract _ ?_)
  · apply scaled_diag _ (cap_pos G)
    intro k
    have B:=han_uniform_global g R hn (Nat.lt_succ_iff.mp k.isLt)
    simpa only [R,cap,transfer,Real.cosh_arcosh (coshDist_at_least_one G)] using B
  · rw [Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp (Lightlike.SU2.spinRep n v).property
theorem product_scaled {n:ℕ}{A B:Matrix (MagIx n) (MagIx n) ℂ}{a b:ℝ} (P:scaledContr A a)(Q:scaledContr B b):
 scaledContr (A*B) (a*b):=by
  obtain ⟨U,u,rfl⟩:=P;obtain ⟨V,v,rfl⟩:=Q
  refine ⟨U*V,product_contract u v,?_⟩
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.ofReal_mul]
def word (g:ℝ)(n:ℕ):List Frame→Matrix (MagIx n) (MagIx n) ℂ
 | []=>1
 | G::xs=>operator g n G*word g n xs
def major (xs:List Frame):ℝ:=(xs.map cap).prod
theorem major_range (xs:List Frame):0 < major xs ∧ major xs≤1:=by
  induction xs with
  | nil=>norm_num [major]
  | cons t xs ih=>
    exact ⟨mul_pos (cap_pos t) ih.1,(mul_le_mul (cap_one t) ih.2 ih.1.le zero_le_one).trans_eq (one_mul 1)⟩
theorem word_scaled (g:ℝ){n:ℕ}(hn:0<n)(xs:List Frame):scaledContr (word g n xs) (major xs):=by
  induction xs with
  | nil=>exact ⟨1,(by intro v;simp),by simp [word,major]⟩
  | cons t xs ih=>exact product_scaled (actual_scaled g hn t) ih
def faceIntegral (A:ℕ)(l g:ℝ)(xs:List Frame):ℂ:=
 observe A l (fun i=> (word g (i.val+1) xs).trace/((↑(i.val+1):ℂ)+1))
theorem face_majorized (A:ℕ)(hA:3≤A)(l g:ℝ)(hl:0<l)(xs:List Frame):
 ‖faceIntegral A l g xs‖ ≤ major xs:=by
  obtain ⟨pos,one⟩:=major_range xs
  apply observe_bound hA hl pos.le one
  intro i;obtain ⟨T,t,eq⟩:=word_scaled g (Nat.succ_pos i.val) xs
  rw [eq,trace_smul,smul_eq_mul,mul_div_assoc,norm_mul,Complex.norm_real,Real.norm_of_nonneg pos.le]
  exact (mul_le_mul_of_nonneg_left (normalized_trace_le T t) pos.le).trans_eq (mul_one _)
theorem word_entries {X:Type*}[MeasurableSpace X] (g:ℝ)(n:ℕ)(gs:List (X→Frame))
 (h:∀f∈gs,Measurable f)(i j:MagIx n):
 Measurable (fun x:X=>word g n (gs.map (fun f=>f x)) i j):=by
  induction gs generalizing i j with
  | nil=>exact measurable_const
  | cons f gs ih=>
    simp only [List.map_cons,word,Matrix.mul_apply]
    exact Finset.measurable_sum _ (fun k _=>((entry_meas g n i k).comp (h f (by simp))).mul
      (ih (fun q hq=>h q (by simp [hq])) k j))
theorem face_meas {X:Type*}[MeasurableSpace X](A:ℕ)(l g:ℝ)(gs:List (X→Frame))
 (h:∀f∈gs,Measurable f):Measurable (fun x:X=>faceIntegral A l g (gs.map (fun f=>f x))):=by
  unfold faceIntegral observe
  apply Measurable.div_const
  apply Finset.measurable_sum;intro N _
  apply measurable_const.mul;apply Finset.measurable_prod;intro i _
  apply Measurable.pow_const;apply Measurable.div_const
  apply Finset.measurable_sum;intro k _
  exact word_entries _ _ gs h k k
#print axioms actual_scaled
#print axioms face_majorized
#print axioms face_meas
end LQG.Continuum.BoostRadial
