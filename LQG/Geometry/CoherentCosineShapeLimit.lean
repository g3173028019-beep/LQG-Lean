import LQG.Geometry.CoherentDotMomentLimit
import LQG.Geometry.CoherentAngleClosure
import LQG.Geometry.CFCGeometryEnergy

namespace LQG.Geometry.CoherentCosineShapeLimit
noncomputable section
open Matrix Complex Filter
open scoped Topology
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.CoherentDotCoefficients (D)
open LQG.Geometry.CoherentDotMomentLimit (first_limit second_limit)
open LQG.Geometry.CoherentDotFirstBound (classicalDot classicalDot_gram)
open LQG.Geometry.CoherentObservableTransfer (reading)
open LQG.Geometry.CoherentAngleClosure (cosine_scaled)
open LQG.Geometry.CoherentAreaScale (normalized normalized_unit)
open LQG.Geometry.CoherentHaarNorm (pairedSpins)
open LQG.Geometry.NondegenerateCoherentTetra (normal gram_exact)
open LQG.Geometry.AngleMatrix (cosine c c_pos cosine_herm)
open LQG.Geometry.CFCGeometryEnergy (energy)

def gram (i j:Fin 4) : ℝ := normal i ⬝ᵥnormal j

def scaling (n:ℕ) : ℝ := (n:ℝ)^2/c n

theorem scaling_exact (n:ℕ) (hn:0<n) : scaling n=4-8/(n+2:ℝ) := by
  have hnR:0<(n:ℝ) := by exact_mod_cast hn
  unfold scaling c
  field_simp <;> ring

theorem scaling_limit_real : Tendsto (fun n:ℕ=>scaling (n+2)) atTop (𝓝 4) := by
  have h (n:ℕ) : scaling (n+2)=4-8/((n+4:ℕ):ℝ) := by rw [scaling_exact _ (by omega)];push_cast;ring
  simp_rw [h]
  have ht:= (tendsto_const_div_atTop_nhds_zero_nat (8:ℝ)).comp (tendsto_add_atTop_nat 4)
  simpa only [Function.comp_def,sub_zero] using tendsto_const_nhds.sub ht

theorem scaling_limit : Tendsto (fun n:ℕ=>(scaling (n+2):ℂ)) atTop (𝓝 4) := by
  simpa only [Function.comp_def,show ((4:ℝ):ℂ)=4 by norm_num] using (Complex.continuous_ofReal.tendsto 4).comp scaling_limit_real

def cosineMean (n:ℕ) (i j:Fin 4) : ℂ := star (normalized n) ⬝ᵥ(cosine (pairedSpins n n) i j*ᵥnormalized n)
def cosineSecond (n:ℕ) (i j:Fin 4) : ℂ := star (normalized n) ⬝ᵥ((cosine (pairedSpins n n) i j*cosine (pairedSpins n n) i j)*ᵥnormalized n)

theorem mean_from_dot (n:ℕ) (hn:0<n) (i j:Fin 4) : cosineMean n i j=(scaling n:ℂ)*reading n 2 (D n i j) := by
  have hnC : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  have hc : (c n:ℂ)≠0 := by exact_mod_cast (c_pos n hn).ne'
  unfold cosineMean
  rw [cosine_scaled n hn i j,smul_mulVec,dotProduct_smul]
  change ((c n)⁻¹:ℝ) • (star (normalized n) ⬝ᵥ(D n i j*ᵥnormalized n))=_
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_eq_mul]
  unfold scaling reading
  push_cast
  field_simp [hnC,hc] <;> first | rfl | (ring_nf <;> rfl)

theorem second_from_dot (n:ℕ) (hn:0<n) (i j:Fin 4) : cosineSecond n i j=(scaling n:ℂ)^2*reading n 4 (D n i j*D n i j) := by
  have hnC : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  have hc : (c n:ℂ)≠0 := by exact_mod_cast (c_pos n hn).ne'
  let v := normalized n
  let B := D n i j
  have h : cosine (pairedSpins n n) i j = ((c n)⁻¹:ℝ) • B := cosine_scaled n hn i j
  have hM : (((c n)⁻¹:ℝ) • B)*(((c n)⁻¹:ℝ) • B) = (((c n)⁻¹:ℝ)*((c n)⁻¹:ℝ)) • (B*B) := by
    rw [smul_mul_assoc,mul_smul_comm,smul_smul]
  unfold cosineSecond
  rw [h,hM,smul_mulVec,dotProduct_smul,RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_eq_mul]
  unfold scaling reading B
  push_cast
  field_simp [hnC,hc] <;> first | rfl | (ring_nf <;> rfl)

theorem cosine_mean_limit (i j:Fin 4) (hij:i≠j) : Tendsto (fun n:ℕ=>cosineMean (n+2) i j) atTop (𝓝 (gram i j:ℂ)) := by
  have h1 : Tendsto (fun n:ℕ=>reading (n+2) 2 (D (n+2) i j)) atTop (𝓝 (classicalDot i j:ℂ)) := by simpa only [Function.comp_def,Nat.add_assoc] using (first_limit i j hij).comp (tendsto_add_atTop_nat 1)
  have he (n:ℕ) : cosineMean (n+2) i j=(scaling (n+2):ℂ)*reading (n+2) 2 (D (n+2) i j) := mean_from_dot _ (by omega) _ _
  simp_rw [he]
  have h:=scaling_limit.mul h1
  have hG : (4:ℂ)*(classicalDot i j:ℂ)=(gram i j:ℂ) := by rw [classicalDot_gram];unfold gram;push_cast;ring
  rwa [hG] at h

theorem cosine_second_limit (i j:Fin 4) (hij:i≠j) : Tendsto (fun n:ℕ=>cosineSecond (n+2) i j) atTop (𝓝 ((gram i j:ℂ)^2)) := by
  have he (n:ℕ) : cosineSecond (n+2) i j=(scaling (n+2):ℂ)^2*reading (n+2) 4 (D (n+2) i j*D (n+2) i j) := second_from_dot _ (by omega) _ _
  simp_rw [he]
  have h:=(scaling_limit.pow 2).mul (second_limit i j hij)
  have hG : (4:ℂ)^2*(classicalDot i j:ℂ)^2=(gram i j:ℂ)^2 := by rw [classicalDot_gram];unfold gram;push_cast;ring
  rwa [hG] at h

def cosineCentered (n:ℕ) (i j:Fin 4) := cosine (pairedSpins n n) i j*ᵥnormalized n-(gram i j:ℂ) •normalized n

theorem cosine_centered_energy (n:ℕ) (i j:Fin 4) (hij:i≠j) : energy (cosineCentered n i j)=(cosineSecond n i j-2*(gram i j:ℂ)*cosineMean n i j+(gram i j:ℂ)^2).re := by
  let v:=normalized n
  let A:=cosine (pairedSpins n n) i j
  let w:=A*ᵥv
  have hA:Aᴴ=A := cosine_herm _ _ _ hij
  have h1 : star v ⬝ᵥw=cosineMean n i j := rfl
  have h2 : star w ⬝ᵥv=cosineMean n i j := by unfold w;rw [star_mulVec,←dotProduct_mulVec,hA];rfl
  have h3 : star w ⬝ᵥw=cosineSecond n i j := by unfold w;rw [star_mulVec,←dotProduct_mulVec,hA,mulVec_mulVec];rfl
  have hv : star v ⬝ᵥv=1 := normalized_unit n
  have hg : star (gram i j:ℂ)=(gram i j:ℂ) := by simp
  change (star (w-(gram i j:ℂ) •v) ⬝ᵥ(w-(gram i j:ℂ) •v)).re=_
  apply congrArg Complex.re
  simp only [star_sub,star_smul,hg,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,h1,h2,h3,hv,smul_eq_mul]
  ring

theorem cosine_shape_limit (i j:Fin 4) (hij:i≠j) : Tendsto (fun n:ℕ=>energy (cosineCentered (n+2) i j)) atTop (𝓝 0) := by
  have h:=((cosine_second_limit i j hij).sub ((cosine_mean_limit i j hij).const_mul (2*(gram i j:ℂ)))).add_const ((gram i j:ℂ)^2)
  have hz : (gram i j:ℂ)^2-2*(gram i j:ℂ)*(gram i j:ℂ)+(gram i j:ℂ)^2=0 := by ring
  rw [hz] at h
  have hr := (Complex.continuous_re.tendsto (0:ℂ)).comp h
  simp_rw [cosine_centered_energy _ _ _ hij]
  simpa only [Function.comp_def,Complex.zero_re] using hr

#print axioms mean_from_dot
#print axioms cosine_mean_limit
#print axioms cosine_shape_limit
end
end LQG.Geometry.CoherentCosineShapeLimit
