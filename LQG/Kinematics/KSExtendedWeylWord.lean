import LQG.Kinematics.KSFiniteSurfaceRotor
/-! Exact sharp-background action of a word of physical holonomies,
surface Weyl pulses and background exponentials. No reordering of
noncommuting AL slot operators and no assumption that a Wilson
multiplication is unitary. Stored additive phases are exponentiated
only after all operators have acted. -/
namespace LQG.Kinematics.KS.WeylWord
open Lean.Grind
variable {I R H:Type}
abbrev Bg (I R:Type):=I→R
variable [CommRing R]
def plus (a b:Bg I R):Bg I R:=fun i=>a i+b i
def times (t:R)(a:Bg I R):Bg I R:=fun i=>t*a i
structure Flux (I R:Type) [CommRing R] where
 val:Bg I R→R
 add:∀a b,val (plus a b)=val a+val b
 smul:∀t a,val (times t a)=t*val a
inductive Gate (I R H:Type)[CommRing R]
 | holonomy (op:H→H)
 | surface (ℓ:Flux I R)(time:R)(actualAL:H→H)
 | background (d:Bg I R)
structure Ket (I R H:Type) where
 b:Bg I R
 spin:H
 phase:R
def run (q:Ket I R H):Gate I R H→Ket I R H
 | .holonomy op=>{q with spin:=op q.spin}
 | .surface ℓ t op=>{q with spin:=op q.spin,phase:=q.phase+t*ℓ.val q.b}
 | .background d=>{q with b:=plus q.b d}
def word (q:Ket I R H):List (Gate I R H)→Ket I R H
 | []=>q | a::as=>word (run q a) as
def translate (q:Ket I R H)(d:Bg I R)(θ:R):Ket I R H:=
 ⟨plus q.b d,q.spin,q.phase+θ⟩
def chirp (d:Bg I R):Gate I R H→R
 | .surface ℓ t _=>t*ℓ.val d | _=>0
def response (d:Bg I R):List (Gate I R H)→R
 | []=>0 | a::as=>chirp d a+response d as
theorem one (q:Ket I R H)(d:Bg I R)(θ:R)(a:Gate I R H):
 run (translate q d θ) a=translate (run q a) d (θ+chirp d a):=by
 cases a with
 | holonomy op=>dsimp [run,translate,chirp];congr 1 <;> grind
 | surface ℓ t op=>dsimp [run,translate,chirp];rw [ℓ.add];congr 1 <;> grind
 | background b=>dsimp [run,translate,chirp];congr 1
                 · funext i;dsimp [plus];grind
                 · grind
theorem covariance (q:Ket I R H)(d:Bg I R)(θ:R)(as:List (Gate I R H)):
 word (translate q d θ) as=translate (word q as) d (θ+response d as):=by
 induction as generalizing q θ with
 | nil=>dsimp [word,response,translate];congr 1 <;> grind
 | cons a as ih=>rw [word,one,ih,word,response];congr 1 <;> grind
theorem linear_on_ray (d:Bg I R)(t:R)(as:List (Gate I R H)):
 response (times t d) as=t*response d as:=by
 induction as with
 | nil=>dsimp [response];grind
 | cons a as ih=>
  dsimp only [response];rw [ih];cases a with
  | holonomy op=>dsimp [chirp];grind
  | background b=>dsimp [chirp];grind
  | surface ℓ s op=>simp only [chirp,ℓ.smul];grind
#print axioms covariance
#print axioms linear_on_ray
end LQG.Kinematics.KS.WeylWord
