import Std
namespace LQG.Canonical.TaubTriaxialScattering
abbrev Z := Int × Int
def dot (p q : Z) : Int := p.1*q.1+p.2*q.2
def sax (m : Int) (a : Z) (n : Int) (b : Z) : Z := (m*a.1+n*b.1,m*a.2+n*b.2)
def fact (k : Int) : Int := k*(k*k+4)
structure Jet where
  old2 : Z
  old1 : Z
  coeff : Z
  value : Z
  deriv : Z
  denC : Int
  denS : Int
  cap : Bool
def jet : Nat → Jet
  | 0 => ⟨(0,0),(0,0),(1,0),(1,0),(0,0),1,1,true⟩
  | n+1 =>
    let s := jet n
    let k : Int := n
    let a := k+1
    let x := sax 1 (sax (k*a+6) s.coeff (-4*fact k) s.old1) (4*fact k*fact (k-1)) s.old2
    let c : Z := (a*x.1-2*x.2, 2*x.1+a*x.2)
    let h := fact a
    let d := h*s.denC
    ⟨s.old1,s.coeff,c,sax (2*h) s.value 1 c,sax (2*h) s.deriv (2*a) c,
      d,2*h*s.denS,s.cap && decide (dot c c ≤ 16*d*d)⟩
theorem cap13 : (jet 13).cap = true := by decide +kernel
def trunc (s : Jet) : Prop :=
  7791*s.denS^2 < 1000*dot s.deriv s.value ∧
  1000*dot s.deriv s.value < 7792*s.denS^2 ∧
  dot s.value s.value < 9*s.denS^2 ∧ dot s.deriv s.deriv < 64*s.denS^2
instance (s : Jet) : Decidable (trunc s) := by unfold trunc; infer_instance
theorem evaluated : trunc (jet 18) := by decide +kernel
theorem tail_activation (n : Nat) (hn : 13 ≤ n) : n*(n+1)+14 ≤ (n+1)^2 := by
  have h : (n+1)^2 = n*(n+1)+(n+1) := by grind
  omega
theorem ricci_shape (A B C : Rat) : (A^2-(B-C)^2)-(B^2-(A-C)^2) = 2*(A-B)*(A+B-C) := by grind
theorem taub_massless_barrier (y : Rat) : (1+y*y)^2-2*(1-y*y) = 4-6*(1-y*y)+(1-y*y)^2 := by grind
end LQG.Canonical.TaubTriaxialScattering
