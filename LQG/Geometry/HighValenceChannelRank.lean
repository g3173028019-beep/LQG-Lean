import LQG.Geometry.HighValenceFusionPaths

namespace LQG.Geometry.HighValenceChannelRank
noncomputable section
open Matrix Finset Complex MeasureTheory
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.SpinFoam.Edge (real_character char_cont)
open LQG.Geometry.HighValenceHaarRank LQG.Geometry.HighValenceFusionPaths

theorem weighted_character_mean (a c:ℕ) : (∫g:SU2,character a g*character c g ∂H)=if a=c then 1 else 0 := by
  simpa only [real_character] using character_orthonormal a c

theorem weighted_sum_mean (l:List ℕ) (c:ℕ) : (∫g:SU2,charSum l g*character c g ∂H)=(l.count c:ℂ) := by
  induction l with
  | nil => simp [charSum]
  | cons a l ih =>
    have hA : Integrable (fun g:SU2=>character a g*character c g) H := ((char_cont a).mul (char_cont c)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hL : Integrable (fun g:SU2=>charSum l g*character c g) H := ((charSum_cont l).mul (char_cont c)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change (∫g:SU2,(character a g+charSum l g)*character c g ∂H)=_
    simp only [add_mul]
    rw [integral_add hA hL,weighted_character_mean,ih]
    by_cases ha:a=c <;> simp [ha,List.count_cons] <;> ring

theorem weighted_product_mean (l:List ℕ) (c:ℕ) : (∫g:SU2,charProd l g*character c g ∂H)=((paths l).count c:ℂ) := by simp_rw [characters_from_paths];exact weighted_sum_mean _ _

variable {ι:Type} [Fintype ι] [DecidableEq ι]

def extend (n:ι→ℕ) (c:ℕ) : Option ι→ℕ
  | none=>c
  | some i=>n i

theorem extend_character (n:ι→ℕ) (c:ℕ) (g:SU2) : (∏o:Option ι,character (extend n c o) g)=(∏i:ι,character (n i) g)*character c g := by
  rw [Fintype.prod_option]
  simp [extend,mul_comm]

theorem channel_rank (n:ι→ℕ) (c:ℕ) : Module.finrank ℂ (fixedSpace (extend n c))=(paths (labels n)).count c := by
  exact_mod_cast (show (Module.finrank ℂ (fixedSpace (extend n c)):ℂ)=((paths (labels n)).count c:ℂ) by
    rw [high_valence_character_rank]
    simp_rw [extend_character,←labels_char n]
    exact weighted_product_mean _ _)

#print axioms weighted_product_mean
#print axioms channel_rank
end
end LQG.Geometry.HighValenceChannelRank
