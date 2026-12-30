import Std
namespace LQG.Canonical.CubicDustEssentialSpectrum
theorem scale_word (s : Rat) : s^6*s^12=s^18 ∧ s^12*s^12=s^6*s^18 ∧ s^6*(s^12)^3=(s^12)^2*s^18 := by constructor <;> first | constructor <;> grind | grind
theorem fourth_factor (u v : Rat) : u^4-v^4=(u-v)*(u+v)*(u^2+v^2) := by grind
theorem centered_plaquettes (wp w wm : Rat) : (wp-w)-(wm-w)=wp-wm := by grind
def motif (j : Fin 4) : Int := if j.val < 2 then 1 else -1
theorem constant_vector : ∀ j : Fin 4, (motif (j+1)-motif (j+3))^2=4 := by decide +kernel
theorem target_branches (c b : Rat) : (c^2-(c^2-b^2))^2=b^4 ∧ (c^2-(c^2+b^2))^2=b^4 := by constructor <;> grind
def sq {ι : Type} (a : ι → ι → Rat) (i j : ι) : List ι → Rat
  | [] => 0
  | k::ks => a i k * a k j + sq a i j ks
theorem opposite_dressing {ι : Type} (a : ι → ι → Rat) (i j : ι) (ks : List ι) :
    sq (fun u v => -(a u v)) i j ks = sq a i j ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change (-(a i k))*(-(a k j)) + sq (fun u v => -(a u v)) i j ks = a i k*a k j + sq a i j ks
    rw [ih]
    grind
end LQG.Canonical.CubicDustEssentialSpectrum
