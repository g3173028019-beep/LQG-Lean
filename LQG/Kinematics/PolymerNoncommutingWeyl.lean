import LQG.Kinematics.PolymerFiniteFockShadow
/-! Noncommuting Weyl observables at the marked vertex. A point
holonomy permutes the physical charge labels, whereas the conjugate
momentum character measures their p-tag. Also identify the *affine*
sampled charge grids needed to compare both to a regular state. -/
namespace LQG.Kinematics.Polymer.Window.Weyl
open Lean.Grind
variable {X K C:Type} [CommRing K] [CommRing C] [DecidableEq X]
variable (p:X) (m:Motion X→Prop)
def kick (a:K) (u:Orbit p m K × C):Orbit p m K × C:=
 (vertexShift p m a u.1,u.2)
def measure (v:K→C) (u:Orbit p m K × C):Orbit p m K × C:=
 (u.1,v (tag p m u.1)*u.2)
def scale (r:C) (u:Orbit p m K × C):Orbit p m K × C:=(u.1,r*u.2)
/-- V U = χ(a) U V, including the phase of a genuinely noncommuting
pair, without assuming a generator for the polymer point holonomy. -/
theorem commutation (s:Matter.Scalars C) (χ:Phase K C s) (a:K) (u:Orbit p m K × C):
 measure p m χ.χ (kick p m a u)=scale p m (χ.χ a) (kick p m a (measure p m χ.χ u)):=by
 cases u with | mk o c=>
   dsimp [measure,kick,scale];rw [vertex_tag,χ.plus];congr 1 <;> grind
theorem affine_match {d:Nat} (g:Lattice d K) (p₀:K) (x y h:List Int)
 (hx:x.length=d) (hy:y.length=d) (hh:h.length=d):
 vertexShift p m (g.value h) (ket p m (p₀+g.value x))=ket p m (p₀+g.value y) ↔ addv x h=y:=by
 have len:(addv x h).length=d:=(add_length x h (hx.trans hh.symm)).trans hx
 rw [ket_shift]
 have sum:(p₀+g.value x)+g.value h=p₀+g.value (addv x h):=by rw [g.add x h hx hh];grind
 rw [sum];constructor
 · intro e;have q:=congrArg (tag p m) e;simp only [ket_tag] at q
   exact g.faithful _ _ len hy (by grind)
 · intro h;rw [h]
theorem add_zero (x:List Int):addv x (List.replicate x.length 0)=x:=by
 induction x with
 | nil=>rfl
 | cons a xs ih=>simp [List.replicate_succ,addv,ih]
theorem charge_zero {d:Nat} (g:Lattice d K):g.value (List.replicate d 0)=0:=by
 let z:=List.replicate d (0:Int)
 have le:z.length=d:=by simp [z]
 have self:addv z z=z:=by simpa only [le] using add_zero z
 have q:=g.add z z le le;rw [self] at q;grind
#print axioms commutation
#print axioms affine_match
end LQG.Kinematics.Polymer.Window.Weyl
