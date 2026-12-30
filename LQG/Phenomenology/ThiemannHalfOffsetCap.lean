import LQG.Phenomenology.ThiemannOriginalSmallVolume
namespace LQG.Phenomenology.ThiemannHalfOffsetCap
open Std Lean.Grind LQG.Phenomenology.TRBareStencil
theorem exact_half_rows (n : Nat) :
    let v : Int := 4*((n : Int))+2
    F (v-2)= -2*(v-2) ∧ F (v+2)= -2*(v+2) ∧ G (v+4)=512*(v+4) ∧
    G0 v=1024*v+(if n=0 then 1024 else 0) ∧
    G (v-4)=(if n≤1 then 0 else 512*(v-4)) := by
  let v : Int := 4*((n : Int))+2
  change F (v-2)= -2*(v-2) ∧ F (v+2)= -2*(v+2) ∧ G (v+4)=512*(v+4) ∧
    G0 v=1024*v+(if n=0 then 1024 else 0) ∧ G (v-4)=(if n≤1 then 0 else 512*(v-4))
  have h : 0≤(n : Int) := by omega
  have hv : 2≤v := by unfold v;omega
  refine ⟨bareF (by omega),bareF (by omega),bareG (by omega),?_,?_⟩
  · by_cases h0 : n=0
    · subst n;decide
    · rw [if_neg h0,bareG0 (show 5≤v by unfold v;omega)]
      omega
  · by_cases h0 : n≤1
    · have h1 : n=0 ∨ n=1 := by omega
      rcases h1 with h1|h1 <;> subst n <;> decide
    · rw [if_neg h0,bareG (show 5≤v-4 by unfold v;omega)]
theorem first_diagonal_lift (g : Rat) :
    (3-5*g)*(1+g)-4+3*(1+g)^2+4*g^2=2*(1+g)^2 := by grind
theorem mobius_riccati (r s : Rat) :
    64*s*(r^2-1)-64*r = 64*s*(r-1)*(r+1)-16*(r+1)^2+16*(r-1)^2 := by grind
theorem crossing_stationary (x k : Rat) : 8*k*(2*x)+2*x*(-8*k)=0 := by grind
theorem contact_virial (h p f' : Rat) (hf : h*f' = -4) (hp : p*f' = -64) :
    p=16*h ∧ p/8-h=h := by
  have hz : f' ≠ 0 := by intro he; rw [he] at hf; grind
  have he : (p-16*h)*f'=0 := by grind
  have eq : p-16*h=0 := by
    rcases Rat.mul_eq_zero.mp he with h0|h0
    · exact h0
    · contradiction
  grind
end LQG.Phenomenology.ThiemannHalfOffsetCap
#print axioms LQG.Phenomenology.ThiemannHalfOffsetCap.exact_half_rows
#print axioms LQG.Phenomenology.ThiemannHalfOffsetCap.contact_virial
