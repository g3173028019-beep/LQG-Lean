import LQG.Geometry.HighValenceHaarRank
import LQG.SpinFoam.TetraChannelRank

namespace LQG.Geometry.HighValenceFusionPaths
noncomputable section
open Matrix Finset Complex MeasureTheory
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.SpinFoam.Edge (Channel sizeAt character_fusion highest char_cont)
open LQG.Geometry.HighValenceHaarRank

def fuse (a b:ℕ) : List ℕ := List.ofFn (sizeAt a b)

def paths : List ℕ→List ℕ
  | [] => [0]
  | a::l => (paths l).flatMap (fuse a)

def charSum (l:List ℕ) (g:SU2) : ℂ := (l.map (fun n=>character n g)).sum

def charProd (l:List ℕ) (g:SU2) : ℂ := (l.map (fun n=>character n g)).prod

theorem char_zero (g:SU2) : character 0 g=1 := by
  unfold character Matrix.trace
  rw [Fin.sum_univ_one]
  change D 0 g 0 0 = 1
  rw [highest,pow_zero]

theorem pair_sum (a b:ℕ) (g:SU2) : character a g*character b g=charSum (fuse a b) g := by
  simpa only [charSum,fuse,List.map_ofFn,List.sum_ofFn,Function.comp_def] using character_fusion a b g

theorem fusion_sum (a:ℕ) (l:List ℕ) (g:SU2) : character a g*charSum l g=charSum (l.flatMap (fuse a)) g := by
  induction l with
  | nil => simp [charSum]
  | cons b l ih =>
    change character a g*(character b g+charSum l g)=charSum (fuse a b++l.flatMap (fuse a)) g
    rw [mul_add,pair_sum,ih]
    simp [charSum,List.map_append,List.sum_append]

theorem characters_from_paths (l:List ℕ) (g:SU2) : charProd l g=charSum (paths l) g := by
  induction l with
  | nil => simp [charProd,charSum,paths,char_zero]
  | cons a l ih =>
    change character a g*charProd l g=charSum ((paths l).flatMap (fuse a)) g
    rw [ih,fusion_sum]

theorem charSum_cont (l:List ℕ) : Continuous (charSum l) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih => change Continuous (fun g:SU2=>character a g+charSum l g);exact (char_cont a).add ih

theorem char_mean (n:ℕ) : (∫g:SU2,character n g ∂H)=if n=0 then 1 else 0 := by
  simpa only [char_zero,star_one,mul_one] using character_orthonormal n 0

theorem sum_mean (l:List ℕ) : (∫g:SU2,charSum l g ∂H)=(l.count 0:ℂ) := by
  induction l with
  | nil => simp [charSum]
  | cons a l ih =>
    have hA : Integrable (character a) H := (char_cont a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hL : Integrable (charSum l) H := (charSum_cont l).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change (∫g:SU2,character a g+charSum l g ∂H)=_
    rw [integral_add hA hL,char_mean,ih]
    by_cases ha:a=0 <;> simp [ha,List.count_cons] <;> ring

theorem product_mean (l:List ℕ) : (∫g:SU2,charProd l g ∂H)=((paths l).count 0:ℂ) := by simp_rw [characters_from_paths];exact sum_mean _

variable {ι:Type} [Fintype ι] [DecidableEq ι]

def labels (n:ι→ℕ) : List ℕ := (univ:Finset ι).toList.map n

theorem labels_char (n:ι→ℕ) (g:SU2) : charProd (labels n) g=∏i,character (n i) g := by
  unfold charProd labels
  rw [List.map_map]
  have h:=List.prod_toFinset (fun i:ι=>character (n i) g) (Finset.nodup_toList (univ:Finset ι))
  rw [Finset.toList_toFinset] at h
  exact h.symm

theorem arbitrary_valence_rank (n:ι→ℕ) : Module.finrank ℂ (fixedSpace n)=(paths (labels n)).count 0 := by
  exact_mod_cast (show (Module.finrank ℂ (fixedSpace n):ℂ)=((paths (labels n)).count 0:ℂ) by rw [high_valence_character_rank];simp_rw [←labels_char n];exact product_mean _)

#print axioms characters_from_paths
#print axioms product_mean
#print axioms arbitrary_valence_rank
end
end LQG.Geometry.HighValenceFusionPaths
