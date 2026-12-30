import LQG.Kinematics.KSCartanSurfacePhase
/-! In real spatial coordinates, under an arbitrary smooth pullback
the mixed second chart derivatives cancel in dθ; θ∧dθ picks up the
actual determinant, not an assumed Jacobian density factor. -/
namespace LQG.Kinematics.KS.Cartan.Chart
open Lean.Grind
open LQG.Kinematics.PetalOrientation (V)
variable {R:Type}[CommRing R]
def pack (v:Axis→R):V R:=⟨v .x,v .y,v .z⟩
def get (v:V R):Axis→R | .x=>v.x | .y=>v.y | .z=>v.z
def linear (J:Frame R)(v:V R):V R:=pack (fun a=>(J a).dot v)
def twoform (J:Frame R)(v:V R):V R:=pack (fun a=>(biv J a).dot v)
theorem volume_form (J:Frame R)(u v:V R):
 (linear J u).dot (twoform J v)=jac J*u.dot v:=by
 dsimp [linear,twoform,pack,biv,next,jac,V.vol,V.dot,V.cross];grind
def d (j:Frame R):V R:=⟨(j .y).z-(j .z).y,(j .z).x-(j .x).z,(j .x).y-(j .y).x⟩
def directional (j:Frame R)(v:V R):V R:=
 ((V.scale v.x (j .x)).plus (V.scale v.y (j .y))).plus (V.scale v.z (j .z))
def chain (J:Frame R)(h:Jet R)(u:V R)(j:Frame R):Frame R:=fun a=>pack
 (fun b=>(h a b).dot u+(J b).dot (directional j (J a)))
theorem exterior (J:Frame R)(h:Jet R)(symm:∀a b,h a b=h b a)(u:V R)(j:Frame R):
 d (chain J h u j)=twoform J (d j):=by
 have A:=symm .y .z;have B:=symm .z .x;have C:=symm .x .y
 apply V.ext <;> dsimp [d,chain,twoform,biv,next,pack,directional,V.plus,V.scale,V.cross,V.dot] <;>
  simp only [A,B,C] <;> grind
theorem contribution (J:Frame R)(h:Jet R)(symm:∀a b,h a b=h b a)(u:V R)(j:Frame R):
 (linear J u).dot (d (chain J h u j))=jac J*u.dot (d j):=by rw [exterior _ _ symm,volume_form]
def one (e:Frame R)(i:Axis):V R:=pack (fun a=>get (e a) i)
def compJet (j:Jet R)(i:Axis):Frame R:=fun a=>pack (fun b=>get (j a b) i)
theorem three_colours (e:Frame R)(j:Jet R):form e j=
 (one e .x).dot (d (compJet j .x))+(one e .y).dot (d (compJet j .y))+(one e .z).dot (d (compJet j .z)):=by
 dsimp [one,compJet,form,get,pack,d,V.dot];grind
def transformed (J:Frame R)(e:Frame R):Frame R:=fun a=>pack (fun i=>get (linear J (one e i)) a)
def transformedJet (J:Frame R)(h:Jet R)(e:Frame R)(j:Jet R):Jet R:=fun a b=>pack
 (fun i=>get (chain J h (one e i) (compJet j i) a) b)
theorem one_transform (J:Frame R)(e:Frame R)(i:Axis):one (transformed J e) i=linear J (one e i):=by cases i <;> rfl
theorem jet_transform (J:Frame R)(h:Jet R)(e:Frame R)(j:Jet R)(i:Axis):
 compJet (transformedJet J h e j) i=chain J h (one e i) (compJet j i):=by
 funext a;cases i <;> rfl
theorem chart_density (J:Frame R)(h:Jet R)(symm:∀a b,h a b=h b a)(e:Frame R)(j:Jet R):
 form (transformed J e) (transformedJet J h e j)=jac J*form e j:=by
 rw [three_colours,three_colours e j];simp only [one_transform,jet_transform,contribution J h symm];grind
#print axioms chart_density
end LQG.Kinematics.KS.Cartan.Chart
