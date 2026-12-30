import LQG.SpinFoam.OneRingSeamRadialThreshold
/-! Physical 36-colour half at fixed shared spins. All spins in these
statements are doubled. One remaining complete interior radial sum
pairs three honest reflected local shape matrices before taking the
outer full Kraus square. -/
namespace LQG.SpinFoam.OneSaturationMirrorKraus
open LQG.SpinFoam.OneRingSeamRadialThreshold

theorem forced_three (b y z q t u:Int)
    (h0:tri 0 q b) (ha:tri q t b) (hb:tri q u b)
    (hy:tri (2*b+y) t y) (hz:tri (2*b+z) u z) :
    q=b ∧ t=2*b ∧ u=2*b := by
  unfold tri at *; omega

theorem forced_fourth_interval (b c f:Int) (h:tri (2*b) f c) :
    max (2*b-c) (c-2*b) ≤ f ∧ f≤2*b+c := by
  unfold tri at h; omega

theorem low_lift (b x:Int) (hb:0≤b) (hx:b≤x) :
    tri 0 x x ∧ tri (2*b) x x := by unfold tri; omega

theorem high_lift (b y:Int) (hb:0≤b) (hy:0≤y) :
    tri (2*b) (2*b+y) y := by unfold tri; omega

/-- The fourth complete sum contains this physical value; all three
adjacent middle labels already equal 2b. -/
theorem chosen_fourth (b c:Int) (hb:0≤b) (hc:b≤c) :
    tri (2*b) c c := by unfold tri; omega

def strict (a b c:Int):Prop:=a+b>c ∧ a+c>b ∧ b+c>a

/-- At the chosen fourth spin the actual low and high peripheral
stars are saturated only on the rank-one side; every genuine other
rank-three spin triangle has a strict macroscopic margin. -/
theorem choose_strict_rank_three (b x c:Int) (hb:0<b) (hx:b<x) (hc:b<c) :
    strict (2*b) x x ∧ strict (2*b) c c := by unfold strict; omega

/-- The highest possible difference on any actual matched edge stays
well below the a,a coupling interval in the original macro boxes. -/
theorem matched_at_any_fourth (a b c y f:Int) (ha:0≤a) (hb:0≤b) (hc:0≤c)
    (hy:0≤y) (hf:0≤f) (hfc:f≤2*b+c) (h:2*b+c+y≤2*a) :
    quadEqual a (2*(2*b+y)) (2*f) := by
  apply matched <;> omega

#print axioms forced_three
#print axioms forced_fourth_interval
#print axioms choose_strict_rank_three
#print axioms matched_at_any_fourth
end LQG.SpinFoam.OneSaturationMirrorKraus
