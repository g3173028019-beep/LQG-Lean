import LQG.Kinematics.RepairQSDGradeBlockSchur
/-! Physical recoupled history l² norm and the original finite-source
block sum estimate. The entire infinite history space is retained;
finiteness here is only the original polynomial probe's domain. -/
noncomputable section
namespace LQG.Kinematics.HeronPhysicalBand
open scoped InnerProductSpace
variable {Hist : Type*} (cut:Hist→Cut)

def historyVector (v:Space cut) (i:Hist) : HistoryBlock cut i :=
  WithLp.toLp 2 (fun k=>v ⟨i,k⟩)

theorem history_norm_square (v:Space cut) :
    ‖v‖^2=∑' i,‖historyVector cut v i‖^2 := by
  have h := lp.norm_rpow_eq_tsum (p:=2) (by norm_num) v
  have hs := (memℓp_gen_iff (by norm_num : (0:ℝ)<(2:ENNReal).toReal)).mp v.memℓp
  rw [show (2:ENNReal).toReal=(↑(2:ℕ):ℝ) by norm_num] at h hs
  simp only [Real.rpow_natCast] at h hs
  have hsf : Summable (fun k:Index cut=>‖v k‖^2) := by
    exact hs
  rw [h,hsf.tsum_sigma]
  congr 1
  ext i
  rw [EuclideanSpace.norm_sq_eq,tsum_fintype]
  rfl

theorem history_norm_finset (v:Space cut) (s:Finset Hist)
    (hv:∀ i∉s,historyVector cut v i=0) :
    ‖v‖^2=∑ i∈s,‖historyVector cut v i‖^2 := by
  rw [history_norm_square]
  apply tsum_eq_sum
  intro i hi
  simp [hv i hi]

theorem history_graph_norm [DecidableEq Hist]
    (ν:ℝ) (B:finiteCore cut→ₗ[ℂ]finiteCore cut) (u:finiteCore cut)
    (D:∀ i j:Hist, HistoryBlock cut j→L[ℂ]HistoryBlock cut i)
    (parents:Hist→Finset Hist) (out inp:Finset Hist) (R C:ℕ) (L:ℝ) (hL:0≤L)
    (hin:∀ i∉inp,historyVector cut (u:Space cut) i=0)
    (hout:∀ i∉out,historyVector cut (densityEnd cut ν B u:Space cut) i=0)
    (hsource:∀ i∈out,historyVector cut (densityEnd cut ν B u:Space cut) i=
      blockSum cut D parents (historyVector cut (u:Space cut)) i)
    (hrow:∀ i∈out,(parents i).card≤R)
    (hcol:∀ j∈inp,(out.filter (fun i=>j∈parents i)).card≤C)
    (hpar:∀ i∈out,parents i⊆inp)
    (hblock:∀ i∈out,∀ j∈parents i,‖D i j‖≤L) :
    ‖densityEnd cut ν B u‖≤Real.sqrt ((R:ℝ)*(C:ℝ))*L*‖u‖ := by
  have hh := genuine_history_block_schur cut D parents
    (historyVector cut (u:Space cut)) out inp R C L hL hrow hcol hpar hblock
  have hf : ‖(densityEnd cut ν B u:Space cut)‖^2=
      ∑ i∈out,‖blockSum cut D parents (historyVector cut (u:Space cut)) i‖^2 := by
    rw [history_norm_finset cut _ out hout]
    exact Finset.sum_congr rfl (fun i hi=>by rw [hsource i hi])
  rw [← hf,← history_norm_finset cut _ inp hin] at hh
  have hpos : 0≤Real.sqrt ((R:ℝ)*(C:ℝ))*L*‖(u:Space cut)‖ := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) hpos).mp
  change ‖(densityEnd cut ν B u:Space cut)‖^2≤_
  calc
    _≤(R:ℝ)*(C:ℝ)*L^2*‖(u:Space cut)‖^2 := hh
    _=_ := by rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]

#print axioms history_norm_square
#print axioms history_graph_norm
end LQG.Kinematics.HeronPhysicalBand
