import LQG.Kinematics.SeamGaussRepresentation
import LQG.Kinematics.NonredundantSpinLabels
/-! Actual orbit classification for the local C¹ deformation: an incidence
is fixed by the whole flow or has no nonzero period. Finite colored graphs
cannot gain a nontrivial discrete stabilizer by permuting moving flags. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Seam
open PL MeasureTheory
set_option backward.isDefEq.respectTransparency false
def Static (i:Pin.Flag):Prop:=∀b:ℝ,shift b i=i
private theorem unit_of_mul {s t:ℝ} (nz:t≠0) (e:s*t=t):s=1:=mul_right_cancel₀ nz (e.trans (one_mul _).symm)
private theorem zero_exponent {a x:ℝ} (nz:a≠0) (h:amp a x=1):max x 0=0:=by
  have c:a*(max x 0)^2=0:=Real.exp_injective (h.trans Real.exp_zero.symm)
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp c).resolve_left nz)
private theorem xp_fixed {a:ℝ} (ne:a≠0) {c:XGraph} (h:xp a c=c) (b:ℝ):xp b c=c:=by
  apply XGraph.ext
  · funext x
    have f:=congrArg (fun d:XGraph=>d.y x) h
    change Real.exp (a*x^2)*c.y x=c.y x at f
    by_cases y:c.y x=0
    · simp [xp,y]
    · have e:a*x^2=0:=Real.exp_injective ((unit_of_mul y f).trans Real.exp_zero.symm)
      have z:x=0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp e).resolve_left ne);simp [xp,z]
  · rfl
theorem return_static (i:Pin.Flag) {a:ℝ} (ne:a≠0) (h:shift a i=i):Static i:=by
  rcases i with ⟨c,⟨t,ht⟩⟩;intro b;cases c with
  | X c=>
    by_cases hpos:0<t
    · have x:=congrArg (fun p:Pin.Flag=>p.1) h
      have e:xp a c=c:=Track.X.inj (by simpa only [shift,carrier,ite_eq_left hpos] using x)
      simp only [shift,carrier,ite_eq_left hpos,xp_fixed ne e,time]
    · simp only [shift,carrier,ite_eq_right hpos,time]
  | Y x m z=>
    have et:=congrArg (fun p:Pin.Flag=>p.2.val) h
    have z0:=zero_exponent ne (unit_of_mul ht (show amp a x*t=t from et))
    simp [shift,carrier,time,amp,z0]
  | Z x y=>
    by_cases hy:y=0
    · simp [shift,carrier,time,hy]
    · have et:=congrArg (fun p:Pin.Flag=>p.1) h
      have eq:amp a x*y=y:= (Track.Z.inj (show Track.Z x (amp a x*y)=Track.Z x y from et)).2
      have z0:=zero_exponent ne (unit_of_mul hy eq);simp [shift,carrier,time,amp,z0]
theorem orbit_inj (i:Pin.Flag) (active:¬Static i):Function.Injective (fun a:ℝ=>shift a i):=by
  intro a b h;by_contra ne;apply active
  have e:=congrArg (shift (-b)) h;rw [shift_add,shift_add,neg_add_cancel,shift_zero] at e
  exact return_static i (by intro z;apply ne;linarith : -b+a≠0) e
def slide (a:ℝ) (n:Pin.Color):Pin.Color:=Finsupp.embDomain (perm a).toEmbedding n
theorem slide_at (a:ℝ) (n:Pin.Color) (i:Pin.Flag):slide a n (shift a i)=n i:=Finsupp.embDomain_apply_self _ n i
theorem slide_zero (n:Pin.Color):slide 0 n=n:=by ext i;rw [←shift_zero i,slide_at,shift_zero]
theorem slide_add (a b:ℝ) (n:Pin.Color):slide a (slide b n)=slide (a+b) n:=by
  ext j;obtain ⟨i,e⟩:=(perm (a+b)).surjective j;change shift (a+b) i=j at e
  rw [←e,slide_at (a+b),←shift_add,slide_at,slide_at]
def Active (n:Pin.Color):Prop:=∃i∈n.support,¬Static i
theorem color_free (n:Pin.Color) (active:Active n):Function.Injective (fun a:ℝ=>slide a n):=by
  obtain ⟨i,hi,move⟩:=active;intro a b eq;by_contra ne;let d:ℝ:=-b+a
  have hd:d≠0:=by intro e;apply ne;dsimp [d] at e;linarith
  have fix:slide d n=n:=by
    have h:=congrArg (slide (-b)) eq;rw [slide_add,slide_add,neg_add_cancel,slide_zero] at h;exact h
  have it (k:ℕ):slide ((k:ℝ)*d) n=n:=by
    induction k with | zero=>simp [slide_zero] | succ k h=>rw [Nat.cast_succ,add_mul,one_mul,←slide_add,fix,h]
  let f (k:ℕ):n.support:=⟨shift ((k:ℝ)*d) i,by
    rw [Finsupp.mem_support_iff,←it k,slide_at];exact Finsupp.mem_support_iff.mp hi⟩
  apply not_injective_infinite_finite f;intro k l h
  have r:(k:ℝ)*d=(l:ℝ)*d:=orbit_inj i move (congrArg Subtype.val h)
  exact_mod_cast mul_right_cancel₀ hd r
#print axioms return_static
#print axioms color_free
end LQG.Kinematics.Graph.Curved.Atlas.Seam

