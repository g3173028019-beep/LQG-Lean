import LQG.Canonical.ChangingSpinConfinement
namespace LQG.Canonical.SpinTail
open Lean.Grind Std SpinForm
/-- Physical twice-spin jump, including the exceptional half-spin wall. -/
theorem wall_jump(t:Nat)(b:Bool):nextT t b+1≤(t+1)+2 ∧ t+1≤(nextT t b+1)+2:=by
 cases t with
 | zero=>cases b <;>decide +kernel
 | succ t=>have p:=spin_step_nat (t+1) b (by omega);omega
def height(n L s:Nat):Nat:=min (s-n) L
theorem ramp(n L t:Nat)(b:Bool):
 let s:=t+1; let u:=nextT t b+1;
 (height n L u≤height n L s+2 ∧ height n L s≤height n L u+2) ∧
 (height n L u≠height n L s → n≤s+2 ∧ n≤u+2 ∧ s≤n+L+2) :=by
 have p:=wall_jump t b;dsimp only [height];omega
/-- Four times each true signed edge squared is bounded by (s+1)^2. -/
theorem physical_rate (s:Nat)(b:Bool)(pos:1≤s):4*ShellRates.rate s b≤((s:Rat)+1)^2:=by
 by_cases small:s<2
 · have e:s=1:=by omega
   subst s
   cases b <;>decide +kernel
 · have H:=ShellRates.local_total s;rw [ite_eq_right small] at H
   have p:=ShellRates.all_positive s true;have q:=ShellRates.all_positive s false
   cases b<;>grind
variable {R:Type}[Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
/-- No compactness, maximizer, or division by a possibly zero localized norm. -/
theorem band_halving (x c y a E K:R)(cx:x≤c)(c0:0≤c)(y0:0≤y)
 (gap:0<a-E)(small:2*K≤a-E)(loc:a*c≤E*c+K*y):2*x≤y:=by
 have p:=OrderedRing.mul_le_mul_of_nonneg_right small y0
 apply Classical.byContradiction;intro h
 have v:y<2*c:=by grind
 have w:=OrderedRing.mul_lt_mul_of_pos_left v gap
 grind
/-- Contraction on equally spaced *spin* thresholds, never graph depth. -/
theorem band_iter (A:Nat→R)(start width:Nat)(step:∀i,start≤i→2*A (i+width)≤A i)(k:Nat):
 (2:R)^k*A (start+k*width)≤A start:=by
 have pos:(n:Nat)→0≤(2:R)^n:=by
  intro n;induction n with
  | zero=>rw [Semiring.pow_zero];grind
  | succ n ih=>rw [Semiring.pow_succ];have q:=OrderedRing.mul_nonneg ih (show (0:R)≤2 by grind);grind
 induction k with
 | zero=>simp only [Nat.zero_mul,Nat.add_zero,Semiring.pow_zero,Semiring.one_mul] <;>grind
 | succ k ih=>
   have p:=step (start+k*width) (by omega)
   have q:=OrderedRing.mul_le_mul_of_nonneg_left p (pos k)
   rw [Nat.succ_mul,Semiring.pow_succ,←Nat.add_assoc];grind
#print axioms ramp
#print axioms physical_rate
#print axioms band_iter
end LQG.Canonical.SpinTail
