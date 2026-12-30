import LQG.Kinematics.MeridianWilsonSpinOrbits
import LQG.Kinematics.WilsonTensorSpinCharacters
/-! Genuine vector and traceless symmetric tensor Wilson probes on the two
great circles. Although the fundamental connected probe projects to a
product, spin one measures a sum of squared relative-angle terms at the
two poles. Spin one AND spin two recover the unordered pair of these
squares. These are physical finite graph symmetries, not independent
rotations of the relative Lie algebra vectors. -/
namespace LQG.Kinematics.PetalOrientation.ArmReflection.Meridian
universe u
open Lean.Grind
variable {R:Type u} [CommRing R]
def Sone (A:Bank R):R:=TensorSpin.trace1 (loop A false*loop A true).val
def Stwo (A:Bank R):R:=TensorSpin.trace2 (loop A false*loop A true).val
def axisSquare (A:Bank R) (e:Bool):R:=
  let d:=2*(basedMix A e)-productState A;d*d
def power1 (A:Bank R):R:=axisSquare A false+axisSquare A true
def power2 (A:Bank R):R:=axisSquare A false*axisSquare A false+axisSquare A true*axisSquare A true
theorem first_measure (A:Bank R):
    properSum Sone A=2*productState A*productState A+power1 A-8:=by
  have h:Sone (R:=R)=(fun B=>connectedState B*connectedState B-1):=by
    funext B;exact TensorSpin.spin_one _ (loop B false*loop B true).property
  rw [h,proper_four (fun z=>z*z-1)]
  dsimp [orbitFour,power1,axisSquare];grind
theorem second_measure (A:Bank R):
    let P:=productState A;4*properSum Stwo A=
      2*P*P*P*P+(6*P*P-12)*power1 A+power2 A-24*P*P+32:=by
  have h:Stwo (R:=R)=(fun B=>let z:=connectedState B;(z*z)*(z*z)-3*(z*z)+1):=by
    funext B;exact TensorSpin.spin_two _ (loop B false*loop B true).property
  dsimp only;rw [h,proper_four (fun z=>(z*z)*(z*z)-3*(z*z)+1)]
  dsimp [orbitFour,power1,power2,axisSquare];grind
theorem power_measured {A B:Bank R} (p:productState A=productState B)
    (i:properSum Sone A=properSum Sone B) (j:properSum Stwo A=properSum Stwo B):
    power1 A=power1 B ∧ power2 A=power2 B:=by
  have a:=first_measure A;have b:=first_measure B;have c:=second_measure A;have d:=second_measure B
  dsimp only at c d;grind
section Field
variable {T:Type u} [Field T]
private theorem two_points (two:(2:T)≠0) (a b c d:T)
    (s:a+b=c+d) (ss:a*a+b*b=c*c+d*d):(a=c ∧ b=d) ∨ (a=d ∧ b=c):=by
  by_cases h:a=c
  · left;grind
  · right
    have sq:2*(a-c)*(a-d)=0:=by rw [show b=c+d-a by grind] at ss;grind
    have inv:=Field.mul_inv_cancel (a:=a-c) (fun e=>h (by grind))
    have i2:=Field.mul_inv_cancel two
    constructor <;> grind
theorem recover_poles (two:(2:T)≠0) {A B:Bank T} (p:productState A=productState B)
    (i:properSum Sone A=properSum Sone B) (j:properSum Stwo A=properSum Stwo B):
    (axisSquare A false=axisSquare B false ∧ axisSquare A true=axisSquare B true) ∨
    (axisSquare A false=axisSquare B true ∧ axisSquare A true=axisSquare B false):=by
  obtain ⟨s,ss⟩:=power_measured p i j
  exact two_points two _ _ _ _ s ss
end Field
#print axioms first_measure
#print axioms second_measure
#print axioms recover_poles
end LQG.Kinematics.PetalOrientation.ArmReflection.Meridian
