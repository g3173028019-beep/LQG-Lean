import LQG.Kinematics.PolymerNoncommutingWeyl
/-! Recover any finite menu of *both* Weyl generators and finite products:
sample a regular momentum wavefunction on actual affine charge boxes and
integrate their unnormalized overlaps over the origin. No common spacing,
no identification of polymer and Lebesgue inner products. -/
namespace LQG.Kinematics.Polymer.Window.Weyl
open Lean.Grind Matter.Detours.Rig
variable {K C:Type} [CommRing K] [CommRing C]
/-- Only Lebesgue L¹ linearity and translation invariance on
integrable functions. No finite measure is imposed on the real line. -/
structure TranslationIntegral (K C:Type) [CommRing K] [CommRing C] where
 good:(K→C)→Prop
 eval:(K→C)→C
 zero:good (fun _=>0)
 izero:eval (fun _=>0)=0
 add:∀{f g},good f→good g→good (fun x=>f x+g x)
 iadd:∀{f g},good f→good g→eval (fun x=>f x+g x)=eval f+eval g
 translate:∀{f},good f→∀a,good (fun x=>f (x+a))
 itranslate:∀{f},good f→∀a,eval (fun x=>f (x+a))=eval f
variable (I:TranslationIntegral K C)
theorem finite_translates {T:Type} (l:List T) (v:T→K) (f:K→C) (hf:I.good f):
 I.good (fun t=>fold l (fun i=>f (t+v i))) ∧
 I.eval (fun t=>fold l (fun i=>f (t+v i)))=val l.length*I.eval f:=by
 induction l with
 | nil=>constructor
        · exact I.zero
        · dsimp [fold,val,Matter.Binary.countK];rw [I.izero];grind
 | cons a l ih=>
   constructor
   · exact I.add (I.translate hf (v a)) ih.1
   · change I.eval (fun t=>f (t+v a)+fold l (fun i=>f (t+v i)))=_
     rw [I.iadd (I.translate hf _) ih.1,I.itranslate hf,ih.2]
     change _=(val l.length+1)*I.eval f;grind
variable (s:Matter.Scalars C)
def regular (ψ v:K→C)(a y:K):C:=s.bar (ψ (y+a))*v y*ψ y
/-- Finite polymer matrix element of kick(a) followed on the right by
the character v of the momentum observable. On the true affine marked
vertex kets, affine_match and box_exact enumerate every matching pair
once; the phase is evaluated at the input charge, not the mean charge. -/
def sample {d:Nat}(g:Lattice d K)(ψ v:K→C)(w:Nat)(h:List Int)(t:K):C:=
 fold (box w h) (fun x=>s.bar (ψ (t+g.value (addv x h)))*v (t+g.value x)*ψ (t+g.value x))
theorem average {d:Nat} (g:Lattice d K) (ψ v:K→C) (w:Nat) (h:List Int) (hd:h.length=d)
 (hf:I.good (regular s ψ v (g.value h))):
 I.good (sample s g ψ v w h) ∧
 I.eval (sample s g ψ v w h)=val (choices w h)*I.eval (regular s ψ v (g.value h)):=by
 have eq:sample s g ψ v w h=
   fun t=>fold (box w h) (fun x=>regular s ψ v (g.value h) (t+g.value x)):=by
   funext t;apply congr_fold;intro x hx
   dsimp [regular];rw [g.add x h ((same_dimension hx).trans hd) hd,show t+(g.value x+g.value h)=
     (t+g.value x)+g.value h from by grind]
 rw [eq];simpa only [box_count] using finite_translates I (box w h) g.value _ hf
theorem square_mass {d:Nat}(g:Lattice d K)(ψ:K→C)(w:Nat)
 (norm:I.good (fun x=>s.bar (ψ x)*ψ x)) (one:I.eval (fun x=>s.bar (ψ x)*ψ x)=1):
 I.eval (sample s g ψ (fun _=>1) w (List.replicate d 0))=val (w^d):=by
 have r:regular s ψ (fun _=>1) (g.value (List.replicate d 0))=(fun x=>s.bar (ψ x)*ψ x):=by
   funext x;dsimp [regular];rw [charge_zero g,show x+0=x from by grind];grind
 have good:I.good (regular s ψ (fun _=>1) (g.value (List.replicate d 0))):=by rw [r];exact norm
 have q:=(average I s g ψ (fun _=>1) w (List.replicate d 0) (by simp) good).2
 rw [r,one,zero_count] at q;grind
#print axioms average
#print axioms square_mass
end LQG.Kinematics.Polymer.Window.Weyl
