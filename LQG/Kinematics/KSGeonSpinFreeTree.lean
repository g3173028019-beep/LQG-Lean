import Std.Tactic

/-! Independent kernel certificates for the four *actual* asymptotic
rotations of the spinorial geon test. One proof holds for every
nonempty reduced word; the second holds for every finite wavefunction
on its four-regular Cayley tree. No gridded-word sampling. -/
namespace LQG.Kinematics.KS.GeonTree

inductive Port where | xp | xm | yp | ym deriving DecidableEq, Repr
def inv : Port → Port | .xp=>.xm | .xm=>.xp | .yp=>.ym | .ym=>.yp
abbrev F := Fin 5
abbrev Vec := F × F
def sc (x : F) (v : Vec) : Vec := (x*v.1,x*v.2)
def dir : Port → Vec | .xp=>(1,0) | .xm=>(0,1) | .yp=>(1,2) | .ym=>(1,3)
/-- Numerators 24±7i,24±7j: i→diag(2,−2), j→[[0,1],[-1,0]]
over F5. All four matrices are rank one. -/
def applyPort : Port → Vec → Vec
  | .xp,(x,_) => (3*x,0)
  | .xm,(_,y) => (0,3*y)
  | .yp,(x,y) => (4*x+2*y,3*x+4*y)
  | .ym,(x,y) => (4*x+3*y,2*x+4*y)
theorem step_survives (s t : Port) (r : F) (hr:r≠0) (h:t≠inv s) :
    ∃w : F, w≠0 ∧ applyPort s (sc r (dir t))=sc w (dir s) := by
  cases s <;> cases t <;> revert h <;> revert r <;> decide +kernel

inductive Word : Port → Type where
  | one (s : Port) : Word s
  | add {t : Port} (s : Port) (tail : Word t) (reduced : t≠inv s) : Word s
def Word.last : {s : Port} → Word s → Port
  | _,.one t => t
  | _,.add _ w _ => w.last
def Word.run : {s : Port} → Word s → Vec → Vec
  | _,.one t,v => applyPort t v
  | _,.add s w _,v => applyPort s (w.run v)

theorem reduced_survives {s : Port} (w : Word s) :
  ∃k : F, k≠0 ∧ w.run (dir w.last)=sc k (dir s) := by
  induction w with
  | one s =>
    cases s <;> decide +kernel
  | @add t s tail h ih =>
    obtain ⟨r,hr,eq⟩:=ih
    change ∃k : F, k≠0 ∧ applyPort s (tail.run (dir tail.last))=sc k (dir s)
    rw [eq]
    exact step_survives s t r hr h
theorem nonzero_vector (s : Port) (k : F) (h:k≠0) : sc k (dir s)≠(0,0) := by
  cases s <;> revert k <;> decide +kernel
theorem no_zero_word {s : Port} (w : Word s) : w.run (dir w.last)≠(0,0) := by
  obtain ⟨k,hk,eq⟩:=reduced_survives w
  rw [eq]; exact nonzero_vector s k hk

open Lean.Grind
inductive Branch (R : Type) where
  | nil : Branch R
  | node (value : R) (left mid right : Branch R) : Branch R
variable {R : Type} [CommRing R]
def root : Branch R → R | .nil => 0 | .node x _ _ _ => x
def mass : Branch R → R
  | .nil=>0 | .node x a b c=>x^2+mass a+mass b+mass c
/-- Signed adjacency quadratic form counted once per unoriented edge. -/
def adj : Branch R → R
  | .nil=>0
  | .node x a b c=>2*x*(root a+root b+root c)+adj a+adj b+adj c
def gap (x y : R) := (4*x-7*y)^2
def defect : Branch R → R
  | .nil=>0
  | .node x a b c=>gap x (root a)+gap x (root b)+gap x (root c)+
                         defect a+defect b+defect c

theorem subtree (t : Branch R) :
  28*adj t+defect t=97*mass t-49*(root t)^2 := by
  induction t with
  | nil =>
    change 28*(0:R)+0=97*0-49*0^2
    grind
  | node x a b c ha hb hc =>
    change 28*(2*x*(root a+root b+root c)+adj a+adj b+adj c)+
      (gap x (root a)+gap x (root b)+gap x (root c)+defect a+defect b+defect c)
      =97*(x^2+mass a+mass b+mass c)-49*x^2
    calc
      _ = (28*adj a+defect a)+(28*adj b+defect b)+(28*adj c+defect c)+
            48*x^2+49*((root a)^2+(root b)^2+(root c)^2) := by
              unfold gap
              grind
      _ = _ := by rw [ha,hb,hc]; grind

/-- The root has FOUR children; the other vertices have only three.
The remaining 33 x² is nonnegative even at a populated root. -/
theorem four_tree (x : R) (a b c d : Branch R) :
  28*(2*x*(root a+root b+root c+root d)+adj a+adj b+adj c+adj d)
   +(gap x (root a)+gap x (root b)+gap x (root c)+gap x (root d)
       +defect a+defect b+defect c+defect d+33*x^2)
  =97*(x^2+mass a+mass b+mass c+mass d) := by
  have ha:=subtree a; have hb:=subtree b; have hc:=subtree c; have hd:=subtree d
  dsimp only [gap]; grind

theorem strict_visibility_gap : 24*(112:Int)-25*97=263 := by decide
end LQG.Kinematics.KS.GeonTree
