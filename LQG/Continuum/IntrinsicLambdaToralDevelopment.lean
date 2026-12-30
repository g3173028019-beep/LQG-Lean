import Init.Grind
import LQG.Continuum.IntrinsicLambdaColoredBall
/-! Developing, rather than Levi-Civita, holonomy of a toral de Sitter
spin-foam geometry. Exact algebra of parabolic transports and the two
marked spatial metric witnesses. -/
namespace LQG.Continuum.IntrinsicLambdaToralDevelopment

structure P where
  u : Rat
  x : Rat
  y : Rat
  z : Rat
  v : Rat
  deriving DecidableEq

theorem equalP (A B : P) (h₀ : A.u=B.u) (h₁ : A.x=B.x) (h₂ : A.y=B.y)
  (h₃ : A.z=B.z) (h₄ : A.v=B.v) : A=B := by
  cases A
  cases B
  simp_all

def T (a b c : Rat) (p : P) : P :=
  ⟨p.u,p.x+a*p.u,p.y+b*p.u,p.z+c*p.u,
   p.v+2*(a*p.x+b*p.y+c*p.z)+(a^2+b^2+c^2)*p.u⟩

def form (p : P) := -p.u*p.v+p.x^2+p.y^2+p.z^2
def minus (p q : P) : P :=
  ⟨p.u-q.u,p.x-q.x,p.y-q.y,p.z-q.z,p.v-q.v⟩
def D (a b c : Rat) (p : P) := minus (T a b c p) p

theorem invariant_quadric (a b c : Rat) (p : P) :
  form (T a b c p)=form p := by
  simp [T,form]
  grind

theorem translation_composition (a b c i j k : Rat) (p : P) :
  T a b c (T i j k p)=T (a+i) (b+j) (c+k) p := by
  apply equalP <;> simp [T] <;> grind

theorem mixed_gram_readout (a b c i j k : Rat) (p : P) :
  D a b c (D i j k p)=⟨0,0,0,0,2*(a*i+b*j+c*k)*p.u⟩ := by
  apply equalP <;> simp [D,minus,T] <;> grind

theorem nilpotent_after_three (a b c i j k f g h : Rat) (p : P) :
  D f g h (D a b c (D i j k p))=⟨0,0,0,0,0⟩ := by
  rw [mixed_gram_readout]
  apply equalP <;> simp [D,minus,T] <;> grind

def e₀ : P := ⟨1,0,0,0,0⟩
def e₁ : P := ⟨0,1,0,0,0⟩
def e₂ : P := ⟨0,0,1,0,0⟩
def e₃ : P := ⟨0,0,0,1,0⟩
def e₄ : P := ⟨0,0,0,0,1⟩
def traceP (m : P → P) :=
  (m e₀).u+(m e₁).x+(m e₂).y+(m e₃).z+(m e₄).v

theorem all_translation_traces (a b c : Rat) :
  traceP (T a b c)=5 := by simp [traceP,T,e₀,e₁,e₂,e₃,e₄] <;> grind

theorem two_tori_different_but_equal_traces :
  traceP (T 0 1 0)=traceP (T (1/2) 1 0) ∧
    (D 1 0 0 (D 0 1 0 e₀)).v=0 ∧
    (D 1 0 0 (D (1/2) 1 0 e₀)).v=1 ∧ (D 1 0 0 (D 1 0 0 e₀)).v=2 := by
  decide +kernel

def modes : List Int := [-1,0,1]
def box :=
  modes.flatMap (fun a => modes.flatMap (fun b => modes.map (fun c => (a,b,c))))
def cubic (a b c : Int) := a^2+b^2+c^2
def shear4 (a b c : Int) := 4*a^2+(2*b-a)^2+4*c^2

theorem scalar_first_shell_on_bounding_box :
  (box.filter (fun (a,b,c) => cubic a b c == 1)).length=6 ∧
  (box.filter (fun (a,b,c) => shear4 a b c == 4)).length=4 := by decide +kernel

namespace Mesh
open LQG.Continuum.IntrinsicLambdaColoredBall

def orders : List (List Nat) := [[0,1,2,3],[0,1,3,2],[0,2,1,3],[0,2,3,1],[0,3,1,2],[0,3,2,1],[1,0,2,3],[1,0,3,2],[1,2,0,3],[1,2,3,0],[1,3,0,2],[1,3,2,0],[2,0,1,3],[2,0,3,1],[2,1,0,3],[2,1,3,0],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,0,2,1],[3,1,0,2],[3,1,2,0],[3,2,0,1],[3,2,1,0]]
def b (sheared : Bool) : Nat → V
  | 0 => ⟨0,16,0,0⟩
  | 1 => ⟨0,if sheared then 8 else 0,16,0⟩
  | 2 => ⟨0,0,0,16⟩
  | _ => ⟨1,if sheared then 8 else 4,8,12⟩

def vertices (sheared : Bool) : List Nat → V → List V
  | [],v => [v]
  | i::is,v => v :: vertices sheared is (add v (b sheared i))

def margin (num : Int) : List V → Bool
  | [q,r,u,v] =>
    let a := sub r q
    let b' := sub u q
    let c := sub v q
    let X := (xyz a b' c)^2
    decide (X>0 ∧ 64*(X-(tyz a b' c)^2-(txz a b' c)^2-(txy a b' c)^2)≥num*X)
  | _ => false

def audit (sh : Bool) (num : Int) :=
  orders.all (fun q => (List.range 5).all (fun i =>
    margin num ((vertices sh q ⟨0,0,0,0⟩).eraseIdx i)))

set_option maxHeartbeats 5000000 in
theorem all_240_physical_facet_margins :
  audit false 56 = true ∧ audit true 51 = true := by decide +kernel

theorem complete_orders :
  orders.length=24 ∧ orders.eraseDups.length=24 ∧ orders.all
    (fun t => (t.length==4) && (t.eraseDups.length==4) &&
      (t.all (fun n => decide (n<4)))) = true := by decide +kernel

end Mesh

#print axioms invariant_quadric
#print axioms mixed_gram_readout
#print axioms scalar_first_shell_on_bounding_box
end LQG.Continuum.IntrinsicLambdaToralDevelopment
