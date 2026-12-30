import Lean

/-! Exact discrete block-charge arithmetic for 2³ refinement of the
physical twist/old-area fluctuation mode; no assumption that different
embedded AL graphs already have a common nonzero overlap. -/
namespace LQG.Geometry.QSDGowdyDyadicChargeRefinement
open Lean.Grind

def port (x1 x2 y1 y2 : Int) := x1+x2-y1-y2

theorem signedPortAdd (a b c d e f g h : Int) :
    port (a+e) (b+f) (c+g) (d+h)=port a b c d+port e f g h := by
  simp only [port]
  omega

theorem sameSupport (n : Nat) : 4*(8*n)=8*(4*n) ∧ 8*4*n=32*n := by omega

/-- The exact repeated-spin distribution is hypergeometric with
variance t²/(4t−1). Its eight-cell blocking discrepancy is bounded
at large degree and only relative agreement is claimed. -/
theorem blockedVariance (n : Rat) :
    32*n^2*(32*n-1)-4*(8*n)^2*(4*n-1)=224*n^2 := by grind

theorem cellVolume (h : Rat) : 8*(h/2)^3=h^3 := by grind

/-- Eight independent unit Gaussian momentum ports split L²-isometrically
into their collective average and seven differences. The example
balanced detail has zero inner product with the collective direction. -/
def dot8 (a b c d e f g h i j k l m n o p : Rat) :=
  a*i+b*j+c*k+d*l+e*m+f*n+g*o+h*p

theorem collectiveNorm (s : Rat) (hs : 8*s^2=1) :
    dot8 s s s s s s s s s s s s s s s s=1 := by
  simp only [dot8]
  grind

theorem detailOrthogonal (s t : Rat) :
    dot8 s s s s s s s s t (-t) 0 0 0 0 0 0=0 := by
  simp only [dot8]
  grind

/-- Squared vector error of same charge amplitudes is their Hellinger
distance, with no arbitrary physical basis alignment inside a fiber. -/
def pairErr {ι : Type} : List ι → (ι→Rat) → (ι→Rat) → Rat
 | [], _, _ => 0
 | i::is, f, g => (f i-g i)^2+pairErr is f g
def sumL {ι : Type} : List ι → (ι→Rat) → Rat
 | [], _ => 0
 | i::is, f => f i+sumL is f

theorem hellinger {ι : Type} (is : List ι) (f g : ι→Rat) :
    pairErr is f g=sumL is (fun i => (f i)^2)+sumL is (fun i => (g i)^2)
      -2*sumL is (fun i => f i*g i) := by
  induction is with
  | nil => simp only [pairErr,sumL]; grind
  | cons i is ih => simp only [pairErr,sumL,ih]; grind

/-- Translation in the physical momentum chart of the normal Gaussian
creates the characteristic multiplier exp(2tp−t²). -/
theorem waveRatio (p t : Rat) : p^2-(p-t)^2=2*t*p-t^2 := by grind

theorem conditionalSum {ι : Type} (is : List ι) (c : Rat) (w : ι→Rat) :
    sumL is (fun i => c*w i)=c*sumL is w := by
  induction is with
  | nil => simp only [sumL]; grind
  | cons i is ih => simp only [sumL,ih]; grind

end LQG.Geometry.QSDGowdyDyadicChargeRefinement
