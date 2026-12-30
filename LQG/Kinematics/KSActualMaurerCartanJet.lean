import LQG.Kinematics.KSCartanSurfacePhase
/-! Genuine differential of v↦g(0,v)g⁻¹ in quaternion coordinates.
Use w=vector part of g⁻¹ dg; in τ=e/2 coordinates the physical
Maurer–Cartan colour is 2w. The tangent is recovered from a unit
quaternion and its ordinary norm-tangent equation, not supplied. -/
namespace LQG.Kinematics.KS.Cartan
open Lean.Grind
open LQG.Kinematics.PetalOrientation (Q V)
variable {R:Type}[CommRing R]
def pure (v:V R):Q R:=⟨0,v⟩
def derivRot (g dg:Q R)(v dv:V R):V R:=
 (((dg.prod (pure v)).prod g.bar).v.plus (((g.prod (pure dv)).prod g.bar).v)).plus
 (((g.prod (pure v)).prod dg.bar).v)
theorem body_to_lab (g:Q R)(k v dv:V R):
 derivRot g (g.prod (pure k)) v dv=g.act (dv.plus ((V.scale 2 k).cross v)):=by
 apply V.ext <;> dsimp [derivRot,pure,Q.act,Q.prod,Q.bar,V.neg,V.plus,V.dot,V.scale,V.cross] <;> grind
def orthog (g dg:Q R):R:=g.s*dg.s+g.v.dot dg.v
def omega (g dg:Q R):V R:=V.scale 2 (g.bar.prod dg).v
theorem inverse_body (g dg:Q R)(u:g.norm=1)(t:orthog g dg=0):dg=g.prod (pure (g.bar.prod dg).v):=by
 have p:(g.bar.prod dg).s=0:=by dsimp [Q.prod,Q.bar,orthog,V.dot,V.neg] at *;grind
 have e:g.bar.prod dg=pure (g.bar.prod dg).v:=by apply Q.ext;exact p;all_goals rfl
 rw [←e,←Q.prod_assoc,Q.mul_bar _ u,Q.eyeL]
theorem actual_body (g dg:Q R)(u:g.norm=1)(t:orthog g dg=0)(v dv:V R):
 derivRot g dg v dv=g.act (dv.plus ((omega g dg).cross v)):=by
 have act:=body_to_lab g (g.bar.prod dg).v v dv
 rw [←inverse_body g dg u t] at act;exact act
theorem honest_cocycle (g:Q R)(u:g.norm=1)(dg:Axis→Q R)(t:∀a,orthog g (dg a)=0)
 (e:Frame R)(j:Jet R):
 form (fun b=>g.act (e b)) (fun a b=>derivRot g (dg a) (e b) (j a b))-form e j=
 2*pair3 (biv e) (fun a=>omega g (dg a)):=by
 simp only [actual_body g _ u (t _)]
 exact finite_internal g u e (fun a=>omega g (dg a)) j
#print axioms inverse_body
#print axioms honest_cocycle
end LQG.Kinematics.KS.Cartan
