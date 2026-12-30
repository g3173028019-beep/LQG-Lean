import LQG.Geometry.HLLActualCurrentMeter
import LQG.Kinematics.RepairALStarGaugeHilbertGraph

/-! Exact full Haar source transport of the actual spin-preserving
angular/coframe words from the direct material-current note. -/
namespace LQG.Geometry.HLLMatterBlockGauge
open Matrix Finset
open scoped Matrix InnerProductSpace
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.Spin.PW LQG.Kinematics.ALStarVolume LQG.Kinematics.ALStarGauge
open LQG.Geometry.ActualAL LQG.Geometry.ActualVolume LQG.Geometry.ALFinite
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.HLLActualGaussSpinCore LQG.Canonical.HLLActualHaarHolonomyWord
open LQG.Geometry.HLLActualCurrentMeter
noncomputable section
variable {E V : Type} [Fintype E] [LinearOrder E] [Fintype V] (Γ : Graph V E)

def rawCore (n : E→ℕ) (t a : SpinBasis n) : preCore (E:=E) :=
  spinBasis (basis E) (label E ⟨n,t,a⟩)

theorem rawCore_val (n : E→ℕ) (t a : SpinBasis n) :
    (rawCore n t a : Space E)=ALStarVolume.raw E n t a :=
  spinBasis_coe _ _

theorem block_rawCore (B : (n:E→ℕ)→Mat (SpinBasis n)) (n : E→ℕ) (t a : SpinBasis n) :
    (blockWord B).forward (rawCore n t a) =
      ∑ b : SpinBasis n,B n b a • rawCore n t b := by
  apply (spinBasis (basis E)).repr.injective
  ext j
  rw [←repr_inner,←repr_inner]
  let q := unlabel E j
  have hlabel : label E q=j := (labelEquiv E).right_inv j
  rw [←hlabel]
  rcases q with ⟨m,u,b⟩
  change inner ℂ (basis E (label E ⟨m,u,b⟩)) ((blockWord B).forward (rawCore n t a) : Space E) =
    inner ℂ (basis E (label E ⟨m,u,b⟩)) ((∑ k : SpinBasis n,B n k a • rawCore n t k : preCore (E:=E)) : Space E)
  rw [rawCore,blockWord_entry]
  simp only [Submodule.coe_sum,Submodule.coe_smul,inner_sum,inner_smul_right,rawCore_val]
  change LQG.Geometry.HLLActualCurrentMeter.entryAux B m n b u a t =
    ∑ k : SpinBasis n,B n k a * inner ℂ (ALStarVolume.raw E m u b) (ALStarVolume.raw E n t k)
  by_cases hn : m=n
  · subst m
    by_cases ht : u=t
    · subst u
      simp only [LQG.Geometry.HLLActualCurrentMeter.entryAux,dif_pos rfl,if_pos rfl,raw_inner_same]
      rw [Finset.sum_eq_single b]
      · simp
      · intro k _ hk
        simp [Ne.symm hk]
      · simp
    · have hd : (⟨n,u⟩ : (m : E→ℕ)×SpinBasis m) ≠ ⟨n,t⟩ := by
        intro hh
        cases hh
        exact ht rfl
      simp only [LQG.Geometry.HLLActualCurrentMeter.entryAux,dif_pos rfl,if_neg ht,
        raw_inner_different E n n u b t _ hd,mul_zero,Finset.sum_const_zero]
      simp
  · have hd : (⟨m,u⟩ : (m : E→ℕ)×SpinBasis m) ≠ ⟨n,t⟩ :=
      fun h=>hn (congrArg Sigma.fst h)
    simp only [LQG.Geometry.HLLActualCurrentMeter.entryAux,dif_neg hn,
      raw_inner_different E m n u b t _ hd,mul_zero,Finset.sum_const_zero]

theorem gauge_rawCore (n : E→ℕ) (g : V→SU2) (t a : SpinBasis n) :
    gaugeCore Γ g (rawCore n t a) =
      ∑ u : SpinBasis n,∑ b : SpinBasis n,
        (sourceMatrix Γ n g b a*targetMatrix Γ n g u t) • rawCore n u b := by
  apply Subtype.ext
  simp only [gaugeCore_value,Submodule.coe_sum,Submodule.coe_smul,rawCore_val]
  exact raw_gauge_channel Γ n g t a

/-- The actual source magnetic semiconjugacy implies the full Haar
word transport on EVERY finite graph state, with untouched target
magnetic factors; it is not a cutoff compression claim. -/
theorem blockWord_gauge (B C : (n:E→ℕ)→Mat (SpinBasis n)) (g : V→SU2)
    (h : ∀ n,sourceMatrix Γ n g*B n=C n*sourceMatrix Γ n g) (x : preCore (E:=E)) :
    gaugeCore Γ g ((blockWord B).forward x)= (blockWord C).forward (gaugeCore Γ g x) := by
  have he : (gaugeCore Γ g).toLinearMap.comp (blockWord B).forward =
      (blockWord C).forward.comp (gaugeCore Γ g).toLinearMap := by
    apply (spinBasis (basis E)).ext
    intro j
    let q := unlabel E j
    have hlabel : label E q=j := (labelEquiv E).right_inv j
    rw [←hlabel]
    rcases q with ⟨n,t,a⟩
    change gaugeCore Γ g ((blockWord B).forward (rawCore n t a)) =
      (blockWord C).forward (gaugeCore Γ g (rawCore n t a))
    rw [block_rawCore,gauge_rawCore]
    simp only [map_sum,map_smul,gauge_rawCore,block_rawCore,Finset.smul_sum,smul_smul]
    let S := sourceMatrix Γ n g
    let R := targetMatrix Γ n g
    change (∑ b,∑ u,∑ k,(B n b a*(S k b*R u t)) • rawCore n u k) =
      ∑ u,∑ b,∑ k,(S b a*R u t*C n k b) • rawCore n u k
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_comm,Finset.sum_comm (f:=fun b k=>(S b a*R u t*C n k b) • rawCore n u k)]
    apply Finset.sum_congr rfl
    intro k _
    rw [←Finset.sum_smul,←Finset.sum_smul]
    congr 1
    have hh := congrFun (congrFun (h n) k) a
    change (S*B n) k a=(C n*S) k a at hh
    have hL : (∑ b,B n b a*(S k b*R u t))=(S*B n) k a*R u t := by
      rw [Matrix.mul_apply,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      ring
    have hR : (∑ b,S b a*R u t*C n k b)=(C n*S) k a*R u t := by
      rw [Matrix.mul_apply,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      ring
    rw [hL,hR,hh]
  exact congrArg (fun f : preCore (E:=E) →ₗ[ℂ] preCore (E:=E)=>f x) he

#print axioms block_rawCore
#print axioms gauge_rawCore
#print axioms blockWord_gauge
end
end LQG.Geometry.HLLMatterBlockGauge
