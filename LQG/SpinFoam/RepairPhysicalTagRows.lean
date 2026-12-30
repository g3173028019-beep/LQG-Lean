import LQG.SpinFoam.RepairPhysicalMiddleRow
import LQG.SpinFoam.RepairPhysicalSinkRow
namespace LQG.SpinFoam.Edge
open Matrix Finset Complex
open scoped Matrix ComplexConjugate ComplexOrder
noncomputable section
set_option maxHeartbeats 350000

/-- All columns of the actual Haar projector constitute an exact
Parseval frame of the original invariant tag space. Their frame
operator is the genuine orthogonal projector. -/
theorem actual_tag_resolution(s:Spins):
    edgeProjector s*(edgeProjector s)ᴴ=edgeProjector s:=by rw [selfAdjoint,idempotent]

def tagRow {I O:Type*}[Fintype I][Fintype O](s:Spins)(e:I→O→Ix s):
    Matrix (O×Ix s) I ℂ:=Matrix.of fun z i=>star (edgeProjector s (e i z.1) z.2)

def tagMarginal {I O:Type*}[Fintype O](s:Spins)(e:I→O→Ix s):Matrix I I ℂ:=
   Matrix.of fun i j=>∑z:O,edgeProjector s (e i z) (e j z)

/-- Full recorded Parseval tag-row Gram identity on the actual original
spin network magnetic slots. No omitted tag multiplicity. -/
theorem actual_tag_row_gram {I O:Type*}[Fintype I][Fintype O](s:Spins)(e:I→O→Ix s):
    (tagRow s e)ᴴ*tagRow s e=tagMarginal s e:=by
  ext x y
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,tagRow,Matrix.of_apply,star_star,
    Fintype.sum_prod_type,tagMarginal]
  apply sum_congr rfl
  intro z _
  have h:=congrArg (fun M:Operators s=>M (e x z) (e y z)) (actual_tag_resolution s)
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply] using h

def twoTagRow(a b c d:ℕ):Matrix (TwoIx c d×Ix (fourSpins a b c d)) (TwoIx a b) ℂ:=
  tagRow (fourSpins a b c d) (fourIx a b c d)

def tripleTagRow(a b c d:ℕ):Matrix (Fin (d+1)×Ix (fourSpins a b c d)) (TripleIx a b c) ℂ:=
  tagRow (fourSpins a b c d) (fun x z=>fourIx a b c d x.1 (x.2,z))

theorem actual_middle_tag_gram(a b c d:ℕ):(twoTagRow a b c d)ᴴ*twoTagRow a b c d=twoMarginal a b c d:=
  actual_tag_row_gram .. 

theorem actual_sink_tag_gram(a b c d:ℕ):(tripleTagRow a b c d)ᴴ*tripleTagRow a b c d=tripleMarginal a b c d:=
  actual_tag_row_gram ..

def vecSq {I:Type*}[Fintype I](v:I→ℂ):ℝ := ∑i,‖v i‖^2

lemma actual_row_energy {I O:Type*}[Fintype I][Fintype O]
    (W:Matrix O I ℂ)(v:I→ℂ):
    vecSq (W*ᵥv)=(star v ⬝ᵥ ((Wᴴ*W)*ᵥv)).re:=by
  rw [←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,←Matrix.star_mulVec]
  unfold vecSq dotProduct
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro i _
  simp only [Pi.star_apply,Complex.star_def,←Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq,←Complex.ofReal_pow,Complex.ofReal_re]

theorem actual_middle_tag_row_norm(a rin rout:ℕ)(bin:Finset ℕ)(v:TwoIx a rin→ℂ):
    (∑n∈bin,vecSq (twoTagRow a rin n rout *ᵥ v))≤vecSq v:=by
  simp_rw [actual_row_energy,actual_middle_tag_gram]
  have hp:= (actual_middle_row_psd a rin rout bin).dotProduct_mulVec_nonneg v
  have hr:= (RCLike.nonneg_iff.mp hp).1
  change 0≤(star v ⬝ᵥ ((1-(∑n∈bin,twoMarginal a rin n rout))*ᵥv)).re at hr
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,Complex.sub_re] at hr
  have hsum:(star v ⬝ᵥ ((∑n∈bin,twoMarginal a rin n rout)*ᵥv)).re=
       ∑n∈bin,(star v ⬝ᵥ (twoMarginal a rin n rout*ᵥv)).re:=by
    simp only [Matrix.sum_mulVec,dotProduct_sum,Complex.re_sum]
  have hv:(star v ⬝ᵥ v).re=vecSq v:=by
    unfold dotProduct vecSq
    rw [Complex.re_sum]
    apply sum_congr rfl
    intro i _
    simp only [Pi.star_apply,Complex.star_def,←Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rw [hsum,hv] at hr
  linarith

theorem actual_sink_tag_row_norm(a b c L:ℕ)(bin:Finset ℕ)(hbin:∀n∈bin,L≤n)
    (v:TripleIx a b c→ℂ):
    (∑n∈bin,vecSq (tripleTagRow a b c n*ᵥv))≤((L:ℝ)+1)⁻¹*vecSq v:=by
  simp_rw [actual_row_energy,actual_sink_tag_gram]
  have hp:=(actual_sink_row_psd a b c L bin hbin).dotProduct_mulVec_nonneg v
  have hr:=(RCLike.nonneg_iff.mp hp).1
  change 0≤(star v ⬝ᵥ ((((L:ℝ)+1)⁻¹ • (1:Matrix (TripleIx a b c) (TripleIx a b c) ℂ)-
      ∑n∈bin,tripleMarginal a b c n)*ᵥv)).re at hr
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,dotProduct_smul,Complex.sub_re] at hr
  change 0≤((((((L:ℝ)+1)⁻¹:ℝ):ℂ)*(star v ⬝ᵥ v))).re-
     (star v ⬝ᵥ ((∑n∈bin,tripleMarginal a b c n)*ᵥv)).re at hr
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hr
  have hsum:(star v ⬝ᵥ ((∑n∈bin,tripleMarginal a b c n)*ᵥv)).re=
       ∑n∈bin,(star v ⬝ᵥ (tripleMarginal a b c n*ᵥv)).re:=by
    simp only [Matrix.sum_mulVec,dotProduct_sum,Complex.re_sum]
  have hv:(star v ⬝ᵥ v).re=vecSq v:=by
    unfold dotProduct vecSq
    rw [Complex.re_sum]
    apply sum_congr rfl
    intro i _
    simp only [Pi.star_apply,Complex.star_def,←Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rw [hsum,hv] at hr
  linarith

#print axioms actual_tag_row_gram
#print axioms actual_middle_tag_row_norm
#print axioms actual_sink_tag_row_norm
end
end LQG.SpinFoam.Edge
