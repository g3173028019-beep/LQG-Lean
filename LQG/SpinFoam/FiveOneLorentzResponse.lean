import Std
namespace LQG.SpinFoam.FiveOneLorentzResponse
open Lean.Grind Std
variable {K : Type} [Field K]
def heron16 (x y d : K) := 2*x*y+2*d*(x+y)-x^2-y^2-d^2
theorem radial_area_shift (x y d s : K) :
    heron16 (x+s) (y+s) d=heron16 x y d+4*s*d := by unfold heron16; grind only

def corr3 (x y z : K) := 1+2*x*y*z-x^2-y^2-z^2
theorem rapid_factor (x y a b z : K) (A : a^2=x^2-1) (B : b^2=y^2-1) :
    corr3 x y z= -(z-(x*y+a*b))*(z-(x*y-a*b)) := by
  calc corr3 x y z= -(z-x*y)^2+(x^2-1)*(y^2-1) := by unfold corr3;grind only
       _ = _ := by rw [←A,←B];grind only
theorem rapid_differential (x y a b du dw dt : K) (A : a^2=x^2-1) (B : b^2=y^2-1) :
    2*(y*(x*y+a*b)-x)*(a*du)+2*(x*(x*y+a*b)-y)*(b*dw)+
    2*(x*y-(x*y+a*b))*((a*y+x*b)*dt) = -2*a*b*(a*y+x*b)*(dt-du-dw) := by
  have U : y*(x*y+a*b)-x=b*(a*y+x*b) := by
    calc _=x*(y^2-1)+a*b*y := by grind only
         _=_ := by rw [←B];grind only
  have W : x*(x*y+a*b)-y=a*(a*y+x*b) := by
    calc _=y*(x^2-1)+a*b*x := by grind only
         _=_ := by rw [←A];grind only
  rw [U,W];grind only

def spinNormal (r s t u v : K) := -7*r+110*s-119*t-55*u+63*v
theorem metric_annihilated (a b c d : K) :
    spinNormal (24000*a+21000*b) (21000*a+24000*c) (18000*a+27000*d)
      (42000*b+48000*c) (39000*b+51000*d)=0 := by unfold spinNormal;grind only

theorem deficit_not_annihilated :
    (-7*11580000+110*15570000-119*18040000-55*38760000+63*41120000 : Int)=
      -7045*8000 := by decide +kernel

theorem curvature_normalization :
    (192*2109375*8*331 : Int)=16550*50625*1280 := by decide +kernel

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
theorem fixedArea_injective (a b c d e : K)
    (p : 48000*a+42000*b=0) (q : 42000*a+48000*c=0)
    (r : 36000*a+54000*d=0) (s : 125400*a+143700*e=0)
    (t : 84000*b+96000*c=0) : a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 := by grind
#print axioms rapid_differential
#print axioms fixedArea_injective
end LQG.SpinFoam.FiveOneLorentzResponse
