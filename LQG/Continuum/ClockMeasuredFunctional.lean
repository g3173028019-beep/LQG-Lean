import LQG.Continuum.ClockSpectralCutoff
/-! Quantitative finite transfer from arithmetic clocks to arbitrary
continuous tests. Crucially index r=0 is weighted with one power of
the true level, so the error budget is the anchor trace, not the
uncontrolled dimension of the microscopic Hilbert space. -/
namespace LQG.Continuum.ClockTest
open Std Lean.Grind SpectralTail
variable {R:Type}[CommRing R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def weighted (r:Nat)(f:R→R):List R→R
 | []=>0 | x::L=>x^(r+1)*f x+weighted r f L
def horner:List R→R→R
 | [],_=>0 | c::cs,x=>c+x*horner cs x
def fromClocks (M:Nat→R)(r:Nat):List R→R
 | []=>0 | c::cs=>c*M r+fromClocks M (r+1) cs
theorem step (r:Nat)(L:List R)(c:R)(f:R→R):
 weighted r (fun x=>c+x*f x) L=c*totalPower (r+1) L+weighted (r+1) f L:=by
 induction L with
 | nil=>simp only [weighted,totalPower];grind
 | cons x l ih=>simp only [weighted,totalPower,ih];rw [Semiring.pow_succ x (r+1)];grind
theorem reads_only_integer (coeff:List R)(L:List R)(r:Nat):
 weighted r (horner coeff) L=fromClocks (fun k=>totalPower (k+1) L) r coeff:=by
 induction coeff generalizing r with
 | nil=>induction L with
        | nil=>rfl
        | cons x l ih=>simp only [weighted,horner,fromClocks] at *;grind
 | cons c cs ih=>change weighted r (fun x=>c+x*horner cs x) L=_
                 rw [step,ih];rfl
private theorem pospow (x:R)(h:0≤x)(n:Nat):0≤x^n:=by
 induction n with
 | zero=>rw [Semiring.pow_zero];exact OrderedRing.zero_le_one
 | succ n ih=>rw [Semiring.pow_succ];exact OrderedRing.mul_nonneg ih h
theorem envelope (L:List R)(r:Nat)(f g:R→R)(lo hi:R)(P:∀x∈L,0≤x)
 (fits:∀x∈L,lo≤f x-g x ∧ f x-g x≤hi):
 lo*totalPower (r+1) L≤weighted r f L-weighted r g L ∧
 weighted r f L-weighted r g L≤hi*totalPower (r+1) L:=by
 induction L with
 | nil=>simp only [weighted,totalPower];constructor <;> grind
 | cons x l ih=>
   have prev:=ih (fun v hv=>P v (by simp [hv])) (fun v hv=>fits v (by simp [hv]))
   have wx:=pospow x (P x (by simp)) (r+1)
   have w:=fits x (by simp)
   have a:=OrderedRing.mul_le_mul_of_nonneg_left w.1 wx
   have b:=OrderedRing.mul_le_mul_of_nonneg_left w.2 wx
   simp only [weighted,totalPower];constructor <;> grind
theorem prediction (L:List R)(r:Nat)(f:R→R)(coeff:List R)(ε:R)(P:∀x∈L,0≤x)
 (fits:∀x∈L, -ε≤f x-horner coeff x ∧ f x-horner coeff x≤ε):
 let pred:=fromClocks (fun k=>totalPower (k+1) L) r coeff;
 -ε*totalPower (r+1) L≤weighted r f L-pred ∧ weighted r f L-pred≤ε*totalPower (r+1) L:=by
 dsimp only
 rw [←reads_only_integer]
 exact envelope L r f (horner coeff) (-ε) ε P fits
#print axioms reads_only_integer
#print axioms prediction
end LQG.Continuum.ClockTest
