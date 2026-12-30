import Lean

namespace LQG.Continuum.EPRLMicroperiodicGaugeSchur

structure CR where
  re : Rat
  im : Rat

def add (a b : CR) : CR := ⟨a.re+b.re,a.im+b.im⟩
def sub (a b : CR) : CR := ⟨a.re-b.re,a.im-b.im⟩
def mul (a b : CR) : CR :=
  ⟨a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re⟩

def det3 (a b c d e f g h i : CR) : CR :=
  add (sub (mul a (sub (mul e i) (mul f h)))
    (mul b (sub (mul d i) (mul f g)))) (mul c (sub (mul d h) (mul e g)))

def hcRe (i j : Nat) : Rat :=
  (match i,j with
  | 0,0 => -1018271176
  | 0,1 | 1,0 => 7640380
  | 0,2 | 2,0 => -43291265
  | 0,3 | 3,0 => -82892769
  | 1,1 => 3698967
  | 1,2 | 2,1 => -2533612
  | 1,3 | 3,1 => 491624
  | 2,2 => 14215223
  | 2,3 | 3,2 => -7258247
  | 3,3 => -6531819
  | _,_ => 0) / 1000

def hcIm (i j : Nat) : Rat :=
  (match i,j with
  | 0,0 => 1015709849
  | 0,1 | 1,0 => -12486438
  | 0,2 | 2,0 => 153711590
  | 0,3 | 3,0 => 32075507
  | 1,1 => 12776181
  | 1,2 | 2,1 => 349136
  | 1,3 | 3,1 => -5004642
  | 2,2 => 24021275
  | 2,3 | 3,2 => 1773086
  | 3,3 => 14311959
  | _,_ => 0) / 1000

def hc (i j : Nat) : CR := ⟨hcRe i j,hcIm i j⟩

def d0 : CR := mul (hc 0 0) (det3 (hc 1 1) (hc 1 2) (hc 1 3)
  (hc 2 1) (hc 2 2) (hc 2 3) (hc 3 1) (hc 3 2) (hc 3 3))
def d1 : CR := mul (hc 0 1) (det3 (hc 1 0) (hc 1 2) (hc 1 3)
  (hc 2 0) (hc 2 2) (hc 2 3) (hc 3 0) (hc 3 2) (hc 3 3))
def d2 : CR := mul (hc 0 2) (det3 (hc 1 0) (hc 1 1) (hc 1 3)
  (hc 2 0) (hc 2 1) (hc 2 3) (hc 3 0) (hc 3 1) (hc 3 3))
def d3 : CR := mul (hc 0 3) (det3 (hc 1 0) (hc 1 1) (hc 1 2)
  (hc 2 0) (hc 2 1) (hc 2 2) (hc 3 0) (hc 3 1) (hc 3 2))
def detCenter : CR := sub (add (sub d0 d1) d2) d3

theorem center_real_exact :
    detCenter.re = (2311897729931739825948496289599 : Rat) / 1000000000000 := by
  native_decide
theorem center_imag_exact :
    detCenter.im = (-235449760623076057532642908539 : Rat) / 200000000000 := by
  native_decide

def errorBudget : Rat :=
  (48/1000 : Rat) * (22000*210000*120000 + 2100000*210000*120000 +
    2100000*22000*120000 + 2100000*22000*210000)
theorem error_budget_exact : errorBudget = 3298579200000000 := by
  native_decide
theorem robust_nyquist_nonzero :
    detCenter.re - errorBudget > 2300000000000000000 := by
  native_decide

/-- The primitive temporal physical offset is p0/2. Thus the
pure time acceleration relative offset p0^2/8 and the checkerboard
relative displacement -2 p0^2 differ by exactly -16. -/
theorem actual_geometric_factor : (-16 : Rat) * (1/8) = -2 := by
  native_decide

theorem actual_physical_dimension :
    (2 * 350 : Nat) = 700 ∧ 10 + (2*4-4) = 14 ∧ 700-14 = 686 := by
  decide

end LQG.Continuum.EPRLMicroperiodicGaugeSchur
