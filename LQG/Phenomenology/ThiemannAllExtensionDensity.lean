import Std

/-! # Actual first |v|=4 complete signed density for arbitrary extension
In the right-half disk the WHOLE negative projection of a finite tape is
v^a times a rational function of v², modulo its constant. Its self-current
vanishes on the diameter; on the semicircle one full rational residue
suffices. tr-all-extension-density.md. Here the exact residue reduction's
low-source law and sharp generic large-γ leading terms are bound, not
the old partial negative-tower estimate. -/
namespace LQG.Phenomenology.TRAllExtensionDensity
open Lean.Grind Std

/-- Actual postselection probability on the original first site.
s=1/sqrt(1+γ²), q=[(1−s)/(1+s)]^a. -/
def success (a s q:Rat):Rat:=1-(1+s)^2*(1+2*(a-1)*s+s^2)*q
private def p (a s:Rat):Rat :=
    -8*a^3*s^3+24*a^2*s^3-24*a^2*s^2+6*a*s^5-28*a*s^3+48*a*s^2-18*a*s+
    3*s^6-6*s^5+3*s^4+12*s^3-27*s^2+18*s-3
/-- E=(4/ρc) times unnormalized true density, NOT normalized by success. -/
def energy (a s q:Rat):Rat :=
    ((4*s^2-3)/2-(1+s)^2*p a s*q/6+(1+s)^4*(1+(a-1)*s)^2*q^2)/s^2

/-- q^p has first coefficients from (1−s²)f'=-2b f; q itself uses
b=a, its square b=2a. This is 3×the actual Taylor jet. -/
private def jet (b:Rat):Nat→Rat
| 0=>3 | 1=> -6*b | 2=>6*b^2 | 3=> -2*b*(2*b^2+1) | 4=>2*b^2*(b^2+2) | _=>0
private def c1 (a:Rat):Nat→Rat
| 0=>3 | 1=>18*a-12 | 2=>24*a^2-12*a-6
| 3=>2*(4*a^3+12*a^2-25*a+12) | 4=>8*a*(a-1)*(2*a-1) | _=>0
private def c2 (a:Rat):Nat→Rat
| 0=>6 | 1=>12*(a+1) | 2=>6*(a^2+6*a-1)
| 3=>24*(a^2+a-1) | 4=>6*(6*a^2-4*a-1) | _=>0
private def conv (f g:Nat→Rat):Nat→Rat
| 0=> f 0*g 0
| k+1=>f 0*g (k+1)+conv (fun i=>f (i+1)) g k
private def src (a:Rat)(k:Nat):Rat :=
    (if k==0 then -27 else if k==2 then 36 else 0)+
        conv (c1 a) (jet a) k + conv (c2 a) (jet (2*a)) k
/-- 18·s²E has its first FOUR coefficients canceled; the true order-s⁴
term is strictly negative unless a=1. The normalized limiting readout
is −(a−1)²/8, not the negative eigenvalue itself. -/
theorem full_energy_jet (a:Rat) : src a 0=0 ∧ src a 1=0 ∧ src a 2=0 ∧ src a 3=0 ∧
    src a 4= -18*(a-1)^4 := by
  simp only [src,conv,c1,c2,jet];grind
/-- 3·B has its first nonzero generic coefficient exactly
6(a−1)² s²; horizontal a=1 remains a separate exact positive case. -/
theorem success_jet (a:Rat) :
    (3-jet a 0=0) ∧ (-jet a 1-2*a*jet a 0=0) ∧
    (-jet a 2-2*a*jet a 1-(4*a-2)*jet a 0=6*(a-1)^2) := by
  simp only [jet];grind
/-- Two NONhorizontal, NONvertical exact samples. At γ=40/9 we
have s=9/41, c=16/25, c^(3/2)=64/125 and c^(1/2)=4/5. -/
theorem exact_off_axis :
    success (3/2) (9/41) (64/125)=98081/2825761 ∧
    energy (3/2) (9/41) (64/125)/(4*success (3/2) (9/41) (64/125))=
        -2718490559/106838456328 ∧
    success (1/2) (9/41) (4/5)=39761/2825761 ∧
    energy (1/2) (9/41) (4/5)/(4*success (1/2) (9/41) (4/5))=
        -1116203279/43311180168 := by decide +kernel

end LQG.Phenomenology.TRAllExtensionDensity
#print axioms LQG.Phenomenology.TRAllExtensionDensity.full_energy_jet
#print axioms LQG.Phenomenology.TRAllExtensionDensity.success_jet
#print axioms LQG.Phenomenology.TRAllExtensionDensity.exact_off_axis
