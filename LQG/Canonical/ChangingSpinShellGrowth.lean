import LQG.Canonical.ChangingSpinShellRates
/-! Scale of the very first moment a depth cutoff gets wrong. The error
is strictly positive at EVERY cutoff and, along explicit depths, it
outgrows any geometric sequence, already from one strictly raising
history. This is not a statement about a fixed spectral moment as the
cutoff tends to infinity (each fixed moment is eventually exact). -/
namespace LQG.Canonical.ShellRates
def spinRay : Nat→Nat | 0=>1 | n+1=>n+3
theorem next_up (n:Nat) : next (spinRay n) true=spinRay (n+1) := by
  cases n with
  | zero => rfl
  | succ n => simp only [next,spinRay,ite_true];omega

theorem explicit_up (n:Nat) : rate (spinRay n) true=(HighMoment.edgeN n:Rat)/(HighMoment.edgeD n:Rat) := by
  cases n with
  | zero => rfl
  | succ n =>
    have ne: ¬n+3<2 := by omega
    simp only [rate,N,D,spinRay,HighMoment.edgeN,HighMoment.edgeD,ne,
      ite_false,ite_true]
    congr 2
    rw [Nat.pow_succ,Nat.pow_one]
    ac_rfl

theorem top_right (k n:Nat) :
    top (k+1) (spinRay n)=top k (spinRay n)*rate (spinRay (n+k)) true := by
  induction k generalizing n with
  | zero => simp only [top,Nat.add_zero,Rat.mul_one,Rat.one_mul]
  | succ k ih =>
    change rate (spinRay n) true*top (k+1) (next (spinRay n) true) =
      (rate (spinRay n) true*top k (next (spinRay n) true))*rate (spinRay (n+(k+1))) true
    rw [next_up,ih,show n+1+k=n+(k+1) by omega,Rat.mul_assoc]

local instance : Std.Associative (α:=Rat) (·*·):= ⟨Rat.mul_assoc⟩
local instance : Std.Commutative (α:=Rat) (·*·):= ⟨Rat.mul_comm⟩
theorem exact_top (n:Nat) : (HighMoment.den n:Rat)*top n 1=(HighMoment.num n:Rat) := by
  induction n with
  | zero => simp [HighMoment.den,HighMoment.num,top,Rat.mul_one]
  | succ n ih =>
    have up:=top_right n 0
    simp only [Nat.zero_add] at up
    change top (n+1) 1=top n 1*rate (spinRay n) true at up
    change ((HighMoment.den n*HighMoment.edgeD n:Nat):Rat)*top (n+1) 1=
      ((HighMoment.num n*HighMoment.edgeN n:Nat):Rat)
    rw [up,explicit_up,Rat.natCast_mul,Rat.natCast_mul]
    have pd:0<HighMoment.edgeD n:=by cases n <;>simp [HighMoment.edgeD]
    have ed:(HighMoment.edgeD n:Rat)≠0:=by
      have h:=Rat.natCast_pos.mpr pd;grind
    calc
      _ = ((HighMoment.den n:Rat)*top n 1)*
            (((HighMoment.edgeN n:Rat)/(HighMoment.edgeD n:Rat))*(HighMoment.edgeD n:Rat)) := by ac_rfl
      _ = _ := by rw [ih,Rat.div_mul_cancel ed]

theorem shell_outruns (R:Nat) : ∃ M, (R:Rat)^(2*(M+1)) < shell rate (M+1) 1 := by
  obtain ⟨n,hn,h⟩:=HighMoment.outruns R
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  refine ⟨k,?_⟩
  have hq : (HighMoment.den (k+1):Rat)*(R:Rat)^(2*(k+1)) < (HighMoment.num (k+1):Rat) := by
    simpa only [Rat.natCast_mul,Rat.natCast_pow] using (Rat.natCast_lt_natCast.mpr h)
  rw [←exact_top] at hq
  have pd: (0:Rat)<(HighMoment.den (k+1):Rat) := Rat.natCast_pos.mpr (HighMoment.den_pos _)
  have ret:=ray_le (k+1) 1
  have small := Rat.lt_of_mul_lt_mul_left hq (Rat.le_of_lt pd)
  grind
#print axioms exact_top
#print axioms shell_outruns
end LQG.Canonical.ShellRates
