import LQG.Canonical.RegulatorADM
import LQG.Canonical.ADMFunctionalBracket
/-! Converting the *actual* real Barbero curvature on the Gauss sector
to the induced metric phase space: Euclidean corresponds to the DeWitt
kinetic weight s=−γ², Lorentzian to s=+1 with the *same* potential.
All are density one in identical lapse and canonical normalizations.
Ref: Barbero gr-qc/9410014 eq. (8); no quantum continuation assumed. -/
namespace LQG.Canonical.Signature
noncomputable section
open Matrix Plaquette ADMVariation
def Hs (s:ℝ) (g P:Tensor) (x:V3):ℝ:=s*H g P x+(1-s)*H g 0 x
def noK:Form1:=fun _ _=>0
theorem empty_regular (x:V3):ChartRegular noK x:=fun _ _ _=>differentiableAt_const _
theorem empty_momentum (e:Form1):pullMomentum e noK=0:=by
  funext x;have E:mixedExtrinsic (fun a=>e a x) (fun a=>noK a x)=0:=by
    ext i j;simp [mixedExtrinsic,noK]
  change legendrePi (triadMetric e x) _=0
  rw [E];simp [legendrePi]
theorem standard (s:ℝ) (g P:Tensor) (x:V3):Hs s g P x=
    s*Vendor.Lightlike.Canonical.kineticDensity g P x-Real.sqrt (g x).det*Vendor.Lightlike.scalarCurvature g x:=by
  simp [Hs,H,Vendor.Lightlike.Canonical.hamiltonianDensity,Vendor.Lightlike.Canonical.kineticDensity];ring
theorem connection_zero (Γ K:Form1):connection Γ K 0=Γ:=by funext i x;simp [connection]
theorem empty_holst (Γ e:Form1) (x:V3) (κ:ℝ):
    holstDensity Γ e noK κ 0 x=euclidDensity κ e Γ x:=by
  simp [holstDensity,euclidDensity,scalarNumerator,triadContract,lorCurvature,connection_zero,noK]
theorem connection_to_metric (Γ e K:Form1) (x:V3) (κ γ:ℝ) (hk:κ≠0)
    (he:∀i,CTwo (e i)) (hg:∀a,componentDiff (Γ a) x) (hK:ChartRegular K x)
    (hd:∀y,0<fiberDet (fun i=>e i y)) (hT:∀y a b,covCurl Γ e y a b=0)
    (hS:∀y a b,K a y ⬝ᵥ e b y=K b y ⬝ᵥ e a y):
    2*κ*euclidDensity κ e (connection Γ K γ) x=Hs (-γ^2) (triadMetric e) (pullMomentum e K) x:=by
  have eval (Z:Form1) (r:ℝ) (hz:ChartRegular Z x) (sym:∀y a b,Z a y ⬝ᵥ e b y=Z b y ⬝ᵥ e a y):
      holstDensity Γ e Z κ r x=H (triadMetric e) (pullMomentum e Z) x/(2*κ):=by
    have A:=holst_smooth_ADM Γ e Z x r he hg hz (fun y=>(hd y).ne') hT sym
    change scalarNumerator Γ Z (triadAt e x) x r/fiberVolume (triadAt e x)=_ at A
    unfold H;rw [←A,holstDensity];ring
  have G:=eval noK 0 (empty_regular x) (by simp [noK])
  rw [empty_holst,empty_momentum] at G
  have a:=holstDensity_split Γ e K κ γ x (hd x) hk
  have b:=holstDensity_split Γ e K κ 0 x (hd x) hk
  rw [eval K γ hK hS] at a;rw [eval K 0 hK hS,connection_zero,G] at b
  unfold Hs;field_simp [hk] at a b ⊢
  linear_combination (norm:=ring) -a+(1+γ^2)*b
#print axioms connection_to_metric
end
end LQG.Canonical.Signature
