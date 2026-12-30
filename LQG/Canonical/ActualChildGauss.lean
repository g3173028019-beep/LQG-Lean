import LQG.Canonical.HalfArrayIntertwiner
/-! The opened Euclidean loop is not an arbitrary six-spin tensor. It
is precisely a difference of two reorientations of the parent tensored
with the symplectic spinor. Thus it is a Gauss tensor for the six actual
SU(2) generators and can be fed to the angular-curvature block. -/
namespace LQG.Canonical.ChildOpen
noncomputable section
open Matrix Finset LQG.Canonical.HalfArray LQG.Geometry.ALFinite
def active (p:Index 6):Four:=((p 0,p 1),(p 4,p 5))
def pass (p:Index 6):Pair:=(p 2,p 3)
def six (q:Pair) (z:Four):Index 6:=![z.1.1,z.1.2,q.1,q.2,z.2.1,z.2.2]
def chart (v:Index 6→ℂ) (q:Pair) (z:Four):ℂ:=v (six q z)
theorem assemble (p:Index 6):six (pass p) (active p)=p:=by funext k;fin_cases k <;>rfl
theorem active_six (q:Pair) (z:Four):active (six q z)=z:=rfl
theorem pass_six (q:Pair) (z:Four):pass (six q z)=q:=rfl
def lift (w:Index 4→ℂ) (p:Index 6):ℂ:=R (slice w (pass p)) (active p)
theorem chart_lift (w:Index 4→ℂ) (q:Pair):chart (lift w) q=R (slice w q):=rfl
def pos:Equiv.Perm (Fin 6):=(Equiv.swap 0 1).trans (Equiv.swap 1 4)
def neg:Equiv.Perm (Fin 6):=(Equiv.swap 0 1).trans (Equiv.swap 0 4)
theorem old_pos (p:Index 6):oldIndex (p ∘pos)=bits (p 4,p 0) (pass p):=by funext k;fin_cases k <;>rfl
theorem old_neg (p:Index 6):oldIndex (p ∘neg)=bits (p 1,p 4) (pass p):=by funext k;fin_cases k <;>rfl
theorem factor (w:Index 4→ℂ):
    lift w=(1/2:ℂ) •(perm pos (withSinglet w)-perm neg (withSinglet w)):=by
  funext p
  have h1:pos 4=1:=rfl;have h2:neg 4=0:=rfl;have h3:pos 5=5:=rfl;have h4:neg 5=5:=rfl
  simp only [lift,active,R,slice,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,perm,withSinglet,
    old_pos,old_neg,Function.comp_apply,h1,h2,h3,h4];ring
theorem lift_gauss (w:Index 4→ℂ) (hw:gauss leg w):gauss leg (lift w):=by
  have hh:=append_gauss w hw
  have h1:=perm_gauss pos _ hh;have h2:=perm_gauss neg _ hh
  intro a;rw [factor,mulVec_smul,mulVec_sub,h1 a,h2 a,sub_self,smul_zero]
#print axioms factor
#print axioms lift_gauss
end
end LQG.Canonical.ChildOpen
