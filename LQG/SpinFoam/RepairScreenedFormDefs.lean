import LQG.SpinFoam.RepairScreenedEnergy
import LQG.SpinFoam.RepairScreenedAngular
namespace LQG.SpinFoam.Magnetic
open Complex Matrix MeasureTheory Filter Finset Set LightlikePort
open scoped InnerProductSpace ComplexConjugate ENNReal Topology
noncomputable section
set_option maxHeartbeats 150000

def screenForm(n:ℕ)(γ a:ℝ)(v:L2C):ℝ:=
  ∫G:Frame,screenWeight a G*screenEnergy n γ G v ∂screenHaar

lemma screened_weight_nonneg(a:ℝ)(G:Frame):0≤screenWeight a G:=by
  have hr:0≤screenRadius G:=by
    obtain ⟨u,w,t,h⟩:=exists_cartan G
    unfold screenRadius
    rw [h,coshDist_cartan,←Real.cosh_abs,Real.arcosh_cosh (abs_nonneg _)]
    exact abs_nonneg _
  unfold screenWeight screenY
  exact div_nonneg (Real.exp_pos _).le (Real.sinh_nonneg_iff.mpr hr)

lemma screenForm_nonneg(n:ℕ)(γ a:ℝ)(v:L2C):0≤screenForm n γ a v:=
  integral_nonneg fun G=>mul_nonneg (screened_weight_nonneg a G) (screenEnergy_nonneg n γ G v)

lemma screenForm_smul(n:ℕ)(γ a:ℝ)(c:ℂ)(v:L2C):
    screenForm n γ a (c•v)=‖c‖^2*screenForm n γ a v:=by
  unfold screenForm
  simp_rw [screenEnergy_smul n γ]
  have H (G:Frame):screenWeight a G*(‖c‖^2*screenEnergy n γ G v)=
      ‖c‖^2*(screenWeight a G*screenEnergy n γ G v):=by ring
  simp_rw [H,integral_const_mul]

def screenA(k:ℕ):ℝ:=1+1/((k:ℝ)+1)
lemma screenA_gt(k:ℕ):1<screenA k:=by unfold screenA;exact lt_add_of_pos_right _ (by positivity)
lemma screenA_antitone:Antitone screenA:=by
  intro i j hij
  unfold screenA
  exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1))
lemma screenA_tendsto:Tendsto screenA atTop (𝓝 (1:ℝ)):=by
  unfold screenA
  simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))

lemma screenWeight_antitone(G:Frame):Antitone (fun a:ℝ=>screenWeight a G):=by
  intro a b hab
  have hr:0≤screenRadius G:=by
    obtain ⟨u,w,t,h⟩:=exists_cartan G
    unfold screenRadius
    rw [h,coshDist_cartan,←Real.cosh_abs,Real.arcosh_cosh (abs_nonneg _)]
    exact abs_nonneg _
  unfold screenWeight screenY
  apply div_le_div_of_nonneg_right _ (Real.sinh_nonneg_iff.mpr hr)
  exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hab) hr])

end
end LQG.SpinFoam.Magnetic
