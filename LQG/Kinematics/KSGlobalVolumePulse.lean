import Std.Tactic

/-! Genuine local support of one elementary square under the entire
growing cubic AL volume. There are exactly twenty incident links,
independent of the size of the periodic torus. -/
namespace LQG.Kinematics.KS.GlobalVolumePulse

abbrev Pt := Int × Int × Int
abbrev Bond := Pt × Fin 3

def step (i : Fin 3) : Pt :=
  match i.val with
  | 0 => (1,0,0)
  | 1 => (0,1,0)
  | _ => (0,0,1)
def sub (a b : Pt) : Pt :=
  (a.1-b.1,a.2.1-b.2.1,a.2.2-b.2.2)
def star (v : Pt) : List Bond :=
  (([0,1,2]:List (Fin 3)).flatMap (fun i=>[(v,i),(sub v (step i),i)]))
def corners : List Pt := [(0,0,0),(1,0,0),(1,1,0),(0,1,0)]
def boundary : List Bond :=
  [((0,0,0),0),((1,0,0),1),((0,1,0),0),((0,0,0),1)]
def support : List Bond := (corners.flatMap star).eraseDups

theorem actual_local_support :
    (corners.flatMap star).length=24 ∧ support.length=20 ∧
    (boundary.all (fun e=>support.contains e))=true := by
  decide +kernel

/-- Every boundary link occurs in exactly two of the corner stars,
so each endpoint action is included in the same local generator. -/
theorem boundary_endpoint_count :
    (boundary.all (fun e=>
      ((corners.flatMap star).filter (fun b=>b==e)).length==2))=true := by
  decide +kernel

end LQG.Kinematics.KS.GlobalVolumePulse
