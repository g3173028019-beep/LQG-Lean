import LQG.Geometry.PhysicalGraspCasimir
import LQG.Geometry.ALVolumeSpectral
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

namespace LQG.Geometry.AngleMatrix
noncomputable section
open Matrix Finset
open scoped MatrixOrder ComplexOrder
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Geometry.ActualAL LQG.Geometry.ALFinite
open LQG.Geometry.GeneralGraspCasimir LQG.Geometry.PhysicalGraspCasimir
variable {ι:Type} [Fintype ι] [DecidableEq ι]

def c (n:ℕ):ℝ := (n/2:ℝ)*(n/2+1)
theorem c_pos (n:ℕ) (hn:0<n) : 0<c n := by
  have h : (0:ℝ)<n := by exact_mod_cast hn
  unfold c
  positivity

theorem c_cast (n:ℕ) : (c n:ℂ)=spinCoeff n := by
  simp [c,spinCoeff]

def normalized (n:ι→ℕ) (i:ι) (a:Axis) : Mat (SpinBasis n) :=
  (((Real.sqrt (c (n i)))⁻¹:ℝ):ℂ) • geomLegs n i a

def cosine (n:ι→ℕ) (i j:ι) := dot (normalized n i) (normalized n j)

theorem dot_scaled {m:Type} [Fintype m] [DecidableEq m] (A B:Axis→Mat m) (s t:ℂ) :
    dot (fun a=>s • A a) (fun a=>t • B a) = (s*t) • dot A B := by
  simp only [dot,smul_mul_assoc,mul_smul_comm,smul_smul,smul_add]
  rw [mul_comm t s]

theorem normal_cas (n:ι→ℕ) (i:ι) (hi:0<n i) : cas (normalized n i)=1 := by
  have h : ((Real.sqrt (c (n i)))⁻¹)^2*c (n i)=1 := by
    rw [inv_pow,Real.sq_sqrt (c_pos _ hi).le,inv_mul_cancel₀ (c_pos _ hi).ne']
  have h' : (((Real.sqrt (c (n i)))⁻¹:ℝ):ℂ)*(((Real.sqrt (c (n i)))⁻¹:ℝ):ℂ)*spinCoeff (n i)=1 := by
    rw [←c_cast,←Complex.ofReal_mul,←Complex.ofReal_mul,←pow_two]
    exact_mod_cast h
  change dot (fun a=>(((Real.sqrt (c (n i)))⁻¹:ℝ):ℂ) • geomLegs n i a)
      (fun a=>(((Real.sqrt (c (n i)))⁻¹:ℝ):ℂ) • geomLegs n i a)=_
  rw [dot_scaled]
  change (_:ℂ) • cas (geomLegs n i)=1
  rw [geom_leg_casimir,smul_smul,h',one_smul]

theorem normal_herm (n:ι→ℕ) (i:ι) (a:Axis) : (normalized n i a)ᴴ=normalized n i a := by
  simp [normalized,conjTranspose_smul,legs_herm]

theorem normal_commute (n:ι→ℕ) (i j:ι) (hij:i≠j) (a b:Axis) :
    normalized n i a*normalized n j b=normalized n j b*normalized n i a := by
  simp only [normalized,smul_mul_assoc,mul_smul_comm,smul_smul,legs_commute n i j hij]
  rw [mul_comm]

theorem cosine_herm (n:ι→ℕ) (i j:ι) (hij:i≠j) : (cosine n i j).IsHermitian := by
  have hh (a:Axis) : (normalized n i a*normalized n j a)ᴴ=normalized n i a*normalized n j a := by
    rw [conjTranspose_mul,normal_herm,normal_herm,normal_commute n j i hij.symm]
  unfold Matrix.IsHermitian cosine dot
  simp only [conjTranspose_add,hh]

theorem cas_nonneg {m:Type} [Fintype m] [DecidableEq m] (A:Axis→Mat m)
    (ha:∀ a,(A a)ᴴ=A a) : 0≤cas A := by
  have hh (a:Axis) : 0≤A a*A a := by
    have h := star_mul_self_nonneg (A a)
    change 0≤(A a)ᴴ*A a at h
    rwa [ha] at h
  exact add_nonneg (add_nonneg (hh .x) (hh .y)) (hh .z)

theorem diff_decompose {m:Type} [Fintype m] [DecidableEq m] (A B:Axis→Mat m)
    (h:∀ a,A a*B a=B a*A a) :
    cas (fun a=>A a-B a)=cas A+cas B-(2:ℂ) • dot A B := by
  simp [cas,dot,sub_mul,mul_sub,←h,two_smul]
  abel

theorem half_nonneg {m:Type} [Fintype m] [DecidableEq m] (A:Mat m)
    (h:0≤(2:ℝ) • A) : 0≤A := by
  have hh := (h.posSemidef.smul (by norm_num : 0≤(1/2:ℝ))).nonneg
  rwa [smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul] at hh

theorem cosine_bounds (n:ι→ℕ) (i j:ι) (hij:i≠j) (hi:0<n i) (hj:0<n j) :
    -(1:Mat (SpinBasis n))≤cosine n i j ∧ cosine n i j≤1 := by
  let A:=normalized n i
  let B:=normalized n j
  have hc (a:Axis):A a*B a=B a*A a:=normal_commute n i j hij a a
  have hp := cas_nonneg (fun a=>A a+B a) (by intro a; simp [A,B,conjTranspose_add,normal_herm])
  change 0≤pairCas A B at hp
  rw [pair_decompose A B hc] at hp
  change 0≤cas (normalized n i)+cas (normalized n j)+(2:ℂ) • cosine n i j at hp
  rw [normal_cas n i hi,normal_cas n j hj] at hp
  have hp' : 0≤(2:ℝ) • ((1:Mat (SpinBasis n))+cosine n i j) := by
    simpa only [two_smul,smul_add,add_assoc,add_left_comm,add_comm] using hp
  have hpos := half_nonneg _ hp'
  have hm := cas_nonneg (fun a=>A a-B a) (by intro a; simp [A,B,conjTranspose_sub,normal_herm])
  rw [diff_decompose A B hc] at hm
  change 0≤cas (normalized n i)+cas (normalized n j)-(2:ℂ) • cosine n i j at hm
  rw [normal_cas n i hi,normal_cas n j hj] at hm
  have hh : (2:ℝ) • ((1:Mat (SpinBasis n))-cosine n i j)=1+1-(2:ℂ) • cosine n i j := by
    simp only [two_smul,add_sub_add_comm]
  have hm' : 0≤(2:ℝ) • ((1:Mat (SpinBasis n))-cosine n i j) := hh.symm ▸ hm
  exact ⟨by simpa only [neg_le_iff_add_nonneg,add_comm] using hpos,sub_nonneg.mp (half_nonneg _ hm')⟩

theorem cosine_spectrum (n:ι→ℕ) (i j:ι) (hij:i≠j) (hi:0<n i) (hj:0<n j)
    (x:ℝ) (hx:x∈spectrum ℝ (cosine n i j)) : -1≤x ∧ x≤1 := by
  obtain ⟨hl,hu⟩:=cosine_bounds n i j hij hi hj
  have hh := (cosine_herm n i j hij).isSelfAdjoint
  have hl' : algebraMap ℝ (Mat (SpinBasis n)) (-1)≤cosine n i j := by simpa using hl
  exact ⟨(algebraMap_le_iff_le_spectrum (r:=(-1:ℝ)) hh).mp hl' x hx,
    (CFC.le_one_iff _ hh).mp hu x hx⟩

#print axioms normal_cas
#print axioms cosine_herm
#print axioms cosine_bounds
#print axioms cosine_spectrum
end
end LQG.Geometry.AngleMatrix
