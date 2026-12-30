import Std
namespace LQG.Phenomenology.ThiemannMirrorClock
open Std Lean.Grind

def rowNum (d : Rat) : Nat → Rat
| 0 => 1
| n+1 => rowNum d n*(2*(n:Rat)+d)*(2*(n:Rat)+2-d)
def waveDen (d : Rat) : Nat → Rat
| 0 => 1
| n+1 => waveDen d n*(2*(n:Rat)+2-d)*(2*(n:Rat)+2+d)

theorem all_mode_match (d : Rat) (n : Nat) :
    (d+2*(n:Rat))*rowNum d n=d*waveDen d n := by
  induction n with
  | zero => simp [rowNum, waveDen] <;> grind
  | succ n ih =>
    simp only [rowNum, waveDen, Semiring.natCast_succ]
    calc
      _ = ((d+2*(n:Rat))*rowNum d n)*
        (2*(n:Rat)+2-d)*(2*(n:Rat)+2+d) := by grind
      _ = _ := by rw [ih];grind

theorem normalized_flux (d k g gp : Rat)
    (he: 2*k*(d+2*(1-k)*g)=d)
    (hg: 4*(1-k)*k*(gp+g^2)=d*(2-d)-4*(2*k-1)*g) :
    8*k*(1-k)*(d+2*(1-k)*g-2*k*(g+(1-k)*gp))=d^2 := by
  have h : 4*k*(1-k)*g=d*(1-2*k) := by grind
  have hh : 4*k*(1-k)*gp=d*(2-d)-4*(2*k-1)*g-4*k*(1-k)*g^2 := by grind
  calc
    _ = 8*k*(1-k)*d+16*k*(1-k)*(1-2*k)*g-
       4*k*(1-k)*(4*k*(1-k)*gp) := by grind
    _ = 4*k*(1-k)*d^2+(4*k*(1-k)*g)^2 := by rw [hh];grind
    _ = _ := by rw [h];grind
end LQG.Phenomenology.ThiemannMirrorClock
#print axioms LQG.Phenomenology.ThiemannMirrorClock.all_mode_match
#print axioms LQG.Phenomenology.ThiemannMirrorClock.normalized_flux
