import LQG.Canonical.ChangingSpinNormalizedLoss
/-! The negative projection has a nonzero, quantitatively bounded
weight on every state of the variational frame. This lemma accepts a
finite spectral resolution (eigenvectors and its Born sums), but
does NOT assume either a bound on its eigenvalues or its discarded
weight. Its eigenvalue bound is derived from the actual signed pencil.
Standard finite-dimensional symmetric diagonalization supplies a
resolution over the reals; no infinite-volume interchange is used. -/
namespace LQG.Canonical.RiccatiTrial
open Lean.Grind Std ConeHP ConePencil SpinForm
variable {R:Type}[Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
private theorem point_scale (n:Nat)(a:R)(v:V n→R):
    pointSum n (fun p=>a*v p)=a*pointSum n v:=by
  induction n with | zero=>rfl | succ n ih=>simp only [pointSum,ih];grind

def finiteLevel {J:RatLift R}(Q:Roots J)(g:R)(n:Nat)(e:R):Prop:=
  ∃u:V n→R,0<mass nextT n 0 u ∧
    ∀p, -pencil nextT (fun t=> -(g*onSite Q t)) (signed Q) n 0 u p=e*u p

theorem level_floor {J:RatLift R}(Q:Roots J)(g:R)(ok:2≤g)(n:Nat)(e:R)(eig:finiteLevel Q g n e):
    -1≤e:=by
  obtain ⟨u,pos,row⟩:=eig
  let P:=pencil nextT (fun t=> -(g*onSite Q t)) (signed Q) n 0 u
  have r:(fun p=>u p*(-P p))=fun p=>e*(u p)^2:=by
    funext p;have h:=row p;change -P p=e*u p at h;grind
  have quad:=physical_form nextT (onSite Q) (signed Q) g n 0 u
  change pointSum n (fun p=>u p*(-P p))=eng Q g n 0 u at quad
  rw [r,point_scale,sum_sq nextT n 0] at quad
  have low:=critical_lower Q g ok n 0 u
  apply Classical.byContradiction;intro no
  have neg:=OrderedRing.mul_lt_mul_of_pos_right (show e< -1 by grind) pos;grind

def lsum (v:R×R→R):List (R×R)→R
  | []=>0 | a::xs=>v a+lsum v xs
noncomputable def discarded (e:R×R):R:=by
  classical
  exact if e.1<0 then e.2 else 0
private theorem first_bound {J:RatLift R}(Q:Roots J)(g:R)(lo:2≤g)(n:Nat)(L:List (R×R))
    (truth:∀a∈L,0≤a.2 ∧ finiteLevel Q g n a.1):
    -lsum discarded L≤lsum (fun a=>a.1*a.2) L:=by
  induction L with
  | nil=>simp only [lsum];grind
  | cons a xs ih=>
    have h:=truth a (by simp)
    have all(x)(hx:x∈xs): 0≤x.2 ∧ finiteLevel Q g n x.1:=truth _ (by simp [hx])
    have b:=ih all
    have y:=level_floor Q g lo n a.1 h.2
    have x:-discarded a≤a.1*a.2:=by
      unfold discarded;split
      · have t:=OrderedRing.mul_le_mul_of_nonneg_right y h.1;grind
      · rename_i non;have t:=OrderedRing.mul_nonneg (show 0≤a.1 by grind) h.1;grind
    dsimp only [lsum];grind

theorem negative_weight {J:RatLift R}(Q:Roots J)(g:R)(lo:2≤g)(hi:g≤J.f gRat)(N:Nat)(c:Fin N→R)
    (L:List (R×R))(truth:∀a∈L,0≤a.2 ∧ finiteLevel Q g (28+N) a.1)
    (mass_id:lsum Prod.snd L=mass nextT (28+N) 0 (negFrame Q N c))
    (energy_id:lsum (fun a=>a.1*a.2) L=eng Q g (28+N) 0 (negFrame Q N c)):
    3*lsum Prod.snd L≤10000*lsum discarded L:=by
  have e:=measured_loss_bound Q g hi N c
  rw [←mass_id,←energy_id] at e
  have loss:=first_bound Q g lo (28+N) L truth;grind
#print axioms level_floor
#print axioms negative_weight
end LQG.Canonical.RiccatiTrial
