import LQG.Kinematics.FourArmParityWeights
import LQG.Kinematics.UnresolvedWilsonActualHaar
/-! Product-Haar/AL realization of the checked four-arm reflection cubature.
Relative links are three independent Haar variables even conditional on
the reference arm; this follows by right translations, not by deleting
the common arm from the formula. We integrate the exact normalized
cubature, giving the 5/8 versus 3/8 even/odd split of one Wilson state.
This is one physical two-element stabilizer, not averaging over all Diff. -/
noncomputable section
namespace LQG.Kinematics.Graph.WilsonMatrix.LensWeights
open MeasureTheory MeasureTheory.Measure LQG.Kinematics.PetalOrientation Tetra ArmReflection.Cubature HiddenLink
abbrev Packet:=SU2×SU2×SU2
abbrev μ:Measure Packet:=H.prod (H.prod H)
def relative (r:SU2) (s:Packet):Packet:=(s.1*r⁻¹,s.2.1*r⁻¹,s.2.2*r⁻¹)
theorem independent_reference : MeasurePreserving (fun s:SU2×Packet=>(s.1,relative s.1 s.2))
    (H.prod μ) (H.prod μ):=by
  have mp (r:SU2):MeasurePreserving (relative r) μ μ:=
    (measurePreserving_mul_right H r⁻¹).prod
      ((measurePreserving_mul_right H r⁻¹).prod (measurePreserving_mul_right H r⁻¹))
  exact (MeasurePreserving.id H).skew_product (g:=relative) (by unfold relative;fun_prop)
    (Filter.Eventually.of_forall fun r=>(mp r).map_eq)

def W (s:Packet):ℝ:=(s.1*s.2.1⁻¹*s.2.2).val.trace.re
def W' (s:Packet):ℝ:=W (s.2.2,s.2.1,s.1)
theorem to_direct (s:Packet):W s=direct (quaternion s.1) (quaternion s.2.1) (quaternion s.2.2):=by
  unfold W;rw [matrixTrace,Complex.ofReal_re,code_mul,code_mul,code_inv];rfl
theorem to_reverse (s:Packet):W' s=exchanged (quaternion s.1) (quaternion s.2.1) (quaternion s.2.2):=
  to_direct (s.2.2,s.2.1,s.1)
theorem W_cont:Continuous W:=by unfold W;fun_prop
theorem W'_cont:Continuous W':=W_cont.comp (by fun_prop)
def rotor (a:Sign):SU2:=fromUnit (signQ a) (sign_unit a)
def shift (i j k:Sign):Packet:=(rotor i,rotor j,rotor k)
def twirl (f:Packet→ℝ) (s:Packet):ℝ:=sum4 fun k=>sum4 fun j=>sum4 fun i=>f (shift i j k*s)
private theorem commutes {f:Sign→Packet→ℝ} (cf:∀i,Continuous (f i)):
    (∫s:Packet,sum4 (fun i=>f i s) ∂μ)=sum4 (fun i=>∫s:Packet,f i s ∂μ):=by
  have I (i:Sign):Integrable (f i) μ:=(cf i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold sum4
  rw [integral_add (((I .id).add (I .i)).add (I .j)) (I .k),
    integral_add ((I .id).add (I .i)) (I .j),integral_add (I .id) (I .i)]
private theorem continuous_sum {f:Sign→Packet→ℝ} (cf:∀i,Continuous (f i)):Continuous (fun s=>sum4 fun i=>f i s):=
  (((cf .id).add (cf .i)).add (cf .j)).add (cf .k)
theorem invariant (f:Packet→ℝ) (cf:Continuous f):(∫s:Packet,twirl f s ∂μ)=64*(∫s:Packet,f s ∂μ):=by
  have c1 (i j k:Sign):Continuous (fun s=>f (shift i j k*s)):=cf.comp (continuous_const.mul continuous_id)
  have l (i j k:Sign):(∫s:Packet,f (shift i j k*s) ∂μ)=∫s:Packet,f s ∂μ:=
    integral_mul_left_eq_self (μ:=μ) f _
  unfold twirl;rw [commutes (fun k=>continuous_sum fun j=>continuous_sum fun i=>c1 i j k)]
  simp_rw [commutes (fun j=>continuous_sum fun i=>c1 i j _),commutes (fun i=>c1 i _ _),l,sum_const]
  ring
private theorem xyz (f:PetalOrientation.Spin ℝ→PetalOrientation.Spin ℝ→PetalOrientation.Spin ℝ→ℝ) (s:Packet):
    twirl (fun s=>f (quaternion s.1) (quaternion s.2.1) (quaternion s.2.2)) s=
      sum64 f (quaternion s.1) (quaternion s.2.1) (quaternion s.2.2):=by
  dsimp only [twirl,sum64,shift,Prod.fst_mul,Prod.snd_mul]
  simp only [rotor,lift_mul,rot]
theorem odd_norm_sq:(∫s:Packet,((W s-W' s)/2)^2 ∂μ)=3/8:=by
  have legal:Continuous (fun s=>((W s-W' s)/2)^2):=((W_cont.sub W'_cont).div_const 2).pow 2
  have q:=invariant _ legal
  have word (s:Packet):twirl (fun s=>((W s-W' s)/2)^2) s=24:=by
    have p:=xyz (fun x y z=>sq (direct x y z-exchanged x y z)) s
    rw [odd_weight] at p
    have z:4*twirl (fun s=>((W s-W' s)/2)^2) s=96:=by
      rw [←p];dsimp only [twirl]
      conv_rhs=>simp only [←to_direct,←to_reverse,sq]
      unfold sum4;ring
    linarith
  simp_rw [word] at q;norm_num at q ⊢ <;> linarith
theorem even_norm_sq:(∫s:Packet,((W s+W' s)/2)^2 ∂μ)=5/8:=by
  have legal:Continuous (fun s=>((W s+W' s)/2)^2):=((W_cont.add W'_cont).div_const 2).pow 2
  have q:=invariant _ legal
  have word (s:Packet):twirl (fun s=>((W s+W' s)/2)^2) s=40:=by
    have p:=xyz (fun x y z=>sq (direct x y z+exchanged x y z)) s
    rw [even_weight] at p
    have z:4*twirl (fun s=>((W s+W' s)/2)^2) s=160:=by
      rw [←p];dsimp only [twirl]
      conv_rhs=>simp only [←to_direct,←to_reverse,sq]
      unfold sum4;ring
    linarith
  simp_rw [word] at q;norm_num at q ⊢ <;> linarith
#print axioms independent_reference
#print axioms odd_norm_sq
#print axioms even_norm_sq
end LQG.Kinematics.Graph.WilsonMatrix.LensWeights
