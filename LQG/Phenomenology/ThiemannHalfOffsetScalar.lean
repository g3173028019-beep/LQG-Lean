import Std
namespace LQG.Phenomenology.ThiemannHalfOffsetScalar
open Std Lean.Grind
theorem clock_square_rows (n g : Rat) :
    (n*(n+1)+(n-1)*n)/4-g*(n^2+(n*(n+1)+(n-1)*n)/4)
      =(1-3*g)*n^2/2 ∧ -(n+1)/4-g*(n+1)/4=-(1+g)*(n+1)/4 := by grind
theorem wall_jacobi :
    let n : Rat := 1/2
    n*(n+1)/4=3/16 ∧ n*(n+1)-0=2*n-1/4 ∧
      -(n^2+n*(n+1)/4)+1/8= -3*n^2/2+1/16 := by decide +kernel
theorem weak_robin (y ell r : Rat) (h1 : 4*r=3*y+4*(y^2-1)*ell)
    (h2 : 4*r=2*y-1) (hy : y+1≠0) : 4*(y-1)*ell= -1 := by
  have h : (y+1)*(4*(y-1)*ell+1)=0 := by grind
  rcases Rat.mul_eq_zero.mp h with h0|h0
  · contradiction
  · grind
theorem weak_first_click (y l rp p : Rat) (h : 4*(y-1)*l= -1)
    (hr : 16*rp=9-16*(y^2-1)*l^2) (hp : p*(1-2*rp)=1) : p=4*(y-1) := by
  have h1 : 16*(y-1)*(y^2-1)*l^2=(y+1) := by
    calc
      _ = (y+1)*(4*(y-1)*l)^2 := by grind
      _ = _ := by rw [h];grind
  have hs : 16*(y-1)*rp=9*(y-1)-(y+1) := by
    calc
      _ = (y-1)*(16*rp) := by grind
      _ = _ := by rw [hr];grind
  have w : (4*(y-1))*(1-2*rp)=1 := by grind
  have z : (p-4*(y-1))*(1-2*rp)=0 := by grind
  have nz : 1-2*rp≠0 := by intro e;rw [e] at hp;grind
  rcases Rat.mul_eq_zero.mp z with h0|h0
  · grind
  · contradiction
end LQG.Phenomenology.ThiemannHalfOffsetScalar
#print axioms LQG.Phenomenology.ThiemannHalfOffsetScalar.weak_first_click
