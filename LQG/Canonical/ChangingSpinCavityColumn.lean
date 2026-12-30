import LQG.Canonical.ChangingSpinCavityPhysical
/-! Whole-column reconstruction from the spin-cavity values. The root
response alone does not specify amplitudes by a simple terminal-spin
assignment: use a child factor for *each* step along the ordered word.
These products satisfy every individual row of the finite graph pencil. -/
namespace LQG.Canonical.ConeHP
open Lean.Grind Std
open ConePencil
variable {R K S:Type} [Field R] [CommRing K]
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def fieldColumn (next:S→Bool→S) (a:S→Bool→K) (G:Nat→S→K) : (m:Nat)→S→V m→K
  | m,s,.root => G m s
  | m+1,s,.child b p => G (m+1) s*a s b*fieldColumn next a G m (next s b) p

theorem homogeneous (C:Lift R K) (next:S→Bool→S) (shift:S→R) (w:S→Bool→R) (r:R)
    (hr:0<r) (hw:∀s b,0≤w s b) (a:S→Bool→K) (sq:∀s b,a s b*a s b=C.f (w s b))
    (m:Nat) (s:S) (p:V m):
    pencil next (diagonal C shift r) a m s
      (fieldColumn next a (fun k t=>value C (green next shift w r k t)) m s) p=spike 1 p := by
  induction m generalizing s with
  | zero =>
    cases p
    exact upper_inverse C (shift s) r hr
  | succ m ih =>
    let gp:=green next shift w r m (next s true)
    let gm:=green next shift w r m (next s false)
    let x:=Xpart (shift s) (w s true) (w s false) gp gm
    let y:=Ypart r (w s true) (w s false) gp gm
    let P:=value C (invert x y)
    cases p with
    | root =>
      have u:=OrderedRing.mul_nonneg (hw s true) (Preorder.le_of_lt (loss_positive next shift w r hr hw m (next s true)))
      have v:=OrderedRing.mul_nonneg (hw s false) (Preorder.le_of_lt (loss_positive next shift w r hr hw m (next s false)))
      have h:0<y:=by dsimp only [y,Ypart,gp,gm];grind
      have z:=upper_inverse C x y h
      change upper C x y*P=1 at z
      have step:upper C x y=upper C (shift s) r-
        (C.f (w s true)*value C gp+C.f (w s false)*value C gm):=by
          dsimp only [x,y,Xpart,Ypart,upper,value]
          simp only [C.add,C.sub,C.mul]
          grind
      change upper C (shift s) r*P-(a s true*(P*a s true*value C gp)+
        a s false*(P*a s false*value C gm))=1
      rw [step,←sq,←sq] at z
      grind
    | child b p =>
      simp only [pencil,fieldColumn,spike]
      rw [pencil_scale,ih]
      cases p <;>simp only [spike] <;>grind
#print axioms homogeneous
end LQG.Canonical.ConeHP
