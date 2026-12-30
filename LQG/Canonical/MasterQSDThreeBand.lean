import LQG.Canonical.MasterQSDDressedArc
namespace LQG.Canonical.MasterQSDThreeBand
open LQG.Canonical.MasterQSDDressedArc
open Lean.Grind Std
def r2 (x : U) : U := ⟨-x.a-3*x.b,14*x.a+10*x.b+36*x.d,-2*x.a+10*x.b-18*x.d,-10*x.a-22*x.b-9*x.d⟩
def rc13 (x : U) : U := ⟨8*x.a+20*x.c+8*x.d,16*x.a-16*x.c+16*x.d,-40*x.a-16*x.c-40*x.d,8*x.a+20*x.c+8*x.d⟩
def p3 (x : U) : U := ⟨x.a+x.d,2*x.b,2*x.c,x.a+x.d⟩
def w2 := sub (B r2 init) (sc 101 init)
def u2 := p3 (p1 w2)
def u4 := p3 (p1 w4)
theorem exact : B r2 (B r2 init)=sc 743 (B r2 init) ∧ sing2 (B r2 init)=202 ∧ u2=⟨444,696,-1932,444⟩ ∧ u4=⟨114,-72,-120,114⟩ ∧ u2.a*u4.b-u2.b*u4.a= -111312 ∧ B rc13 u2=sc 1344 u2 ∧ B rc13 u4=sc 1344 u4 := by decide +kernel
variable {R : Type} [Field R]
theorem dark (u v : R) : (u-v)+v-u=0 ∧ v*u-u*v=0 ∧ v*u^2-u*v^2=u*v*(u-v) := by
  constructor
  · grind
  · constructor <;> grind
theorem binary (c : R) : (1-(2*c^2-1))-4*(1-c)= -2*(1-c)^2 := by grind
#print axioms exact
#print axioms dark
end LQG.Canonical.MasterQSDThreeBand
