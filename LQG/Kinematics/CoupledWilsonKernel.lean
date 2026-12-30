import LQG.Kinematics.DigonUnoriented
import LQG.Kinematics.TranslatedWilsonCharacter
/-! Gluing two independently normalized SU(2) Wilson links with a common
endpoint. Exact propagator composition in every irrep, used below to
measure overlaps of real four-valent channels rather than assigning them
an orthogonal pairing label. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Coupled
open MeasureTheory MeasureTheory.Measure
set_option backward.isDefEq.respectTransparency false
def K (j:ℕ) (x y:SU2):ℂ:=Spin.character j (x*y⁻¹)
theorem realK (j:ℕ) (x y:SU2):star (K j x y)=K j x y:=LQG.SpinFoam.Edge.real_character .. 
theorem symmK (j:ℕ) (x y:SU2):K j x y=K j y x:=by
  change Spin.character j (x*y⁻¹)=_;rw [←Digon.char_inv, mul_inv_rev,inv_inv];rfl
theorem contK (j:ℕ):Continuous (fun z:SU2×SU2=>K j z.1 z.2):=(letter j).continuous.comp (continuous_fst.mul continuous_snd.inv)
theorem translate_int (a:SU2) {f:SU2→ℂ} (c:Continuous f):(∫g,f (g*a) ∂H)=∫g,f g ∂H:=by
  have m:=measurePreserving_mul_right H a
  have e:=integral_map m.measurable.aemeasurable (c.aestronglyMeasurable (μ:=H.map (fun g:SU2=>g*a)))
  rw [m.map_eq] at e;exact e.symm
theorem reproduce (j:ℕ) (y z:SU2):(∫g,K j g y*K j g z ∂H)=K j y z/(j+1:ℂ):=by
  let f:=fun w:SU2=>Spin.character j ((z*y⁻¹)*w)*star (Spin.character j w)
  have cf:Continuous f:=((letter j).continuous.comp (continuous_const.mul continuous_id)).mul (letter j).continuous.star
  have eq (g:SU2):K j g y*K j g z=f (g*z⁻¹):=by
    change Spin.character j (g*y⁻¹)*Spin.character j (g*z⁻¹)=Spin.character j ((z*y⁻¹)*(g*z⁻¹))*star (Spin.character j (g*z⁻¹))
    rw [LQG.SpinFoam.Edge.real_character,Digon.cyclic j (z*y⁻¹)];congr 2;group
  simp only [eq];rw [translate_int _ cf,PL.Surface.Probe.kernel,symmK j y z];rfl
theorem square (j:ℕ) (y:SU2):(∫g,K j g y*K j g y ∂H)=1:=by
  let f:=fun z:SU2=>Spin.character j z*star (Spin.character j z)
  have c:Continuous f:=(letter j).continuous.mul (letter j).continuous.star
  have eq (g:SU2):K j g y*K j g y=f (g*y⁻¹):=by simp only [K,f,LQG.SpinFoam.Edge.real_character]
  simp only [eq];rw [translate_int _ c]
  simpa [f] using Spin.character_orthonormal j j
#print axioms reproduce
#print axioms square
end LQG.Kinematics.Graph.Curved.Atlas.Coupled

