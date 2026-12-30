import LQG.Geometry.DipoleFallingIdentities
/-! Finite Newton interpolation for an arbitrarily indexed weighted atomic
measure. Labels can repeat or be absent. Recovered weights are exactly
the summed input weights of each channel, not just a uniquely specified
solution to a moment system. -/
namespace LQG.Geometry.NewtonSpectralInversion
open Lean.Grind
open LQG.Geometry.CutSingletPolynomial LQG.Geometry.FluxSpectralLevels
open LQG.Geometry.FluxWeightRecovery LQG.Geometry.DipoleFallingIdentities
variable {R I:Type} [Field R]
attribute [local instance] Semiring.natCast Ring.intCast

def synth (m:Nat) : Nat→(Nat→R)→Nat→R
  | 0,_,_=>0
  | h+1,w,k=>spectralPoly m (level h m) k*w h+synth m h w k
def ranked : Nat→(Nat→R)→List (Nat×R)
  | 0,_=>[]
  | h+1,w=>(h,w h)::ranked h w
def density (xs:List I) (label:I→Nat) (p:I→R) (q:Nat) :=
  (xs.map (fun t=>if label t=q then p t else 0)).sum

theorem beyond_degree (m h k:Nat) (hh:h≤k) (hw:h≤m/2+1) (w:Nat→R) :
    synth m h w k=0 := by
  induction h with
  | zero=>rfl
  | succ h ih=>
    have ha:=ih (by omega) (by omega)
    simp only [synth,ha,newton_at_level m h k (by omega),beyond h k (by omega)];grind

theorem inverse (inj:Function.Injective (fun (n:Nat)=>(n:R))) (m h:Nat) (hw:h≤m/2+1)
    (a w:Nat→R) (ha:∀ k,k<h→a k=synth m h w k) : recover m h a=ranked h w := by
  induction h generalizing a with
  | zero=>rfl
  | succ h ih=>
    have ht:=ha h (by omega)
    rw [synth,beyond_degree m h h (by omega) (by omega)] at ht
    change a h=diagonal m h*w h+0 at ht
    have hn:=Field.mul_inv_cancel (diag_nonzero inj (show h+h≤m by omega))
    have top:(diagonal m h)⁻¹*a h=w h := by rw [ht];grind
    simp only [recover,ranked,top,List.cons.injEq,true_and]
    apply ih (by omega);intro k hk
    have e:=ha k (by omega)
    rw [synth] at e;grind

theorem synth_zero (m h k:Nat) : synth m h (fun _=>(0:R)) k=0 := by
  induction h with
  | zero=>rfl
  | succ h ih=>simp only [synth,ih];grind

theorem synth_add (m h k:Nat) (w w':Nat→R) :
    synth m h (fun i=>w i+w' i) k=synth m h w k+synth m h w' k := by
  induction h with
  | zero=>simp only [synth];grind
  | succ h ih=>simp only [synth,ih];grind

theorem synth_atom (m h q k:Nat) (hq:q<h) (x:R) :
    synth m h (fun i=>if q=i then x else 0) k=spectralPoly m (level q m) k*x := by
  induction h with
  | zero=>omega
  | succ h ih=>
    rw [synth];by_cases e:q=h
    · subst q
      have z:∀ l,l≤h→synth m l (fun i=>if h=i then x else 0) k=0 := by
        intro l;induction l with
        | zero=>intro; rfl
        | succ l il=>
          intro hb;have hn:h≠l:=by omega
          simp only [synth,if_neg hn,il (by omega)];grind
      simp only [if_pos rfl,z h (by omega)];grind
    · simp only [if_neg e,ih (by omega)];grind

theorem synthesis (m h k:Nat) (xs:List I) (label:I→Nat) (p:I→R)
    (hb:∀t,t∈xs→label t<h) :
    synth m h (density xs label p) k=
      (xs.map (fun t=>spectralPoly m (level (label t) m) k*p t)).sum := by
  induction xs with
  | nil=>exact synth_zero m h k
  | cons t ts ih=>
    have h1:=hb t (by simp);have h2:=ih (fun i hi=>hb i (by simp [hi]))
    have e:density (t::ts) label p=fun i=>(if label t=i then p t else 0)+density ts label p i:=by
      funext i;simp only [density,List.map_cons,List.sum_cons]
    rw [e,synth_add,synth_atom m h (label t) k h1,h2];rfl

theorem atomic_inverse (inj:Function.Injective (fun (n:Nat)=>(n:R)))
    (m h:Nat) (hw:h≤m/2+1) (xs:List I) (label:I→Nat) (p:I→R) (a:Nat→R)
    (hb:∀t,t∈xs→label t<h)
    (ha:∀k,k<h→a k=(xs.map (fun t=>spectralPoly m (level (label t) m) k*p t)).sum) :
    recover m h a=ranked h (density xs label p) := by
  apply inverse inj m h hw;intro k hk
  rw [ha k hk,synthesis m h k xs label p hb]

#print axioms atomic_inverse
end LQG.Geometry.NewtonSpectralInversion
