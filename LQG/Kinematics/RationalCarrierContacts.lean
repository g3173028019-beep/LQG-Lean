import Std
/-! A compact rational spatial graph needs a genuine finite-intersection
certificate. This leaf proves the elementary real-variable fact needed
offline: nonidentically-zero, everywhere-defined rational chart readings
have a finite zero set. A list is used as a kernel-verifiable certificate;
no computability of a field root or operator assumption about intersections
is needed. -/
namespace LQG.Kinematics.RationalContacts
universe u
open Lean.Grind
variable {R:Type u} [Field R]
def val : List R→R→R
  | [],_=>0
  | a::p,t=>a+t*val p t
def diffAt (x:R):List R→List R
  | []=>[]
  | [_]=>[]
  | _::b::q=>val (b::q) x::diffAt x (b::q)
theorem difference (x t:R) (p:List R):val p t-val p x=(t-x)*val (diffAt x p) t:=by
  induction p with
  | nil=>dsimp [val,diffAt];grind
  | cons a p ih=>
    cases p with
    | nil=>dsimp [val,diffAt];grind
    | cons b r=>
      change (a+t*val (b::r) t)-(a+x*val (b::r) x)=(t-x)*(val (b::r) x+t*val (diffAt x (b::r)) t)
      grind
theorem degree_falls (x:R) (p:List R):(diffAt x p).length=p.length-1:=by
  induction p with
  | nil=>rfl
  | cons a p ih=>
    cases p with
    | nil=>rfl
    | cons b r=>change (diffAt x (b::r)).length+1=(r.length+1+1)-1;simp only [List.length_cons] at ih;omega

theorem finite_roots (p:List R) (notId:∃t,val p t≠0):
    ∃hits:List R,hits.length≤p.length ∧ ∀t,val p t=0→t∈hits:=by
  suffices aux:∀n:Nat,∀q:List R,q.length=n→(∃t,val q t≠0)→
      ∃xs:List R,xs.length≤n ∧ ∀t,val q t=0→t∈xs from aux _ p rfl notId
  intro n;induction n using Nat.strongRecOn with
  | ind n ih=>
    intro q len ne;by_cases roots:∃x,val q x=0
    · obtain ⟨x,hx⟩:=roots;obtain ⟨t,ht⟩:=ne
      let d:=diffAt x q
      have small:d.length<n:=by
        rw [←len,degree_falls];cases q with
        | nil=>exact False.elim (ht rfl)
        | cons a q=>simp only [List.length_cons];omega
      have non:val d t≠0:=by intro h;have e:=difference x t q;change _=(t-x)*val d t at e;rw [h,hx] at e;grind
      obtain ⟨xs,b,cover⟩:=ih d.length small d rfl ⟨t,non⟩
      refine ⟨x::xs,by simp only [List.length_cons];omega,?_⟩
      intro z hz;by_cases eq:z=x
      · exact List.mem_cons.mpr (.inl eq)
      · have iv:=Field.mul_inv_cancel (a:=z-x) (fun h=>eq (by grind))
        have eqn:=difference x z q;rw [hx,hz] at eqn
        have zero:val d z=0:=by change val (diffAt x q) z=0;grind
        exact List.mem_cons.mpr (.inr (cover _ zero))
    · exact ⟨[],by simp,fun t h=>False.elim (roots ⟨t,h⟩)⟩

def plus : List R→List R→List R
  | [],p=>p
  | x::xs,[]=>x::xs
  | x::xs,y::ys=>(x+y)::plus xs ys
theorem plus_val (p q:List R) (x:R):val (plus p q) x=val p x+val q x:=by
  induction p generalizing q with
  | nil=>dsimp [plus,val];grind
  | cons a p ih=>cases q with
    | nil=>dsimp [plus,val];grind
    | cons b r=>change (a+b)+x*val (plus p r) x=(a+x*val p x)+(b+x*val r x);rw [ih];grind
def scale (a:R) (p:List R):List R:=p.map (fun b=>a*b)
theorem scale_val (a:R) (p:List R) (x:R):val (scale a p) x=a*val p x:=by
  induction p with
  | nil=>change 0=a*0;grind
  | cons b q ih=>change a*b+x*val (scale a q) x=a*(b+x*val q x);rw [ih];grind
def times : List R→List R→List R
  | [],_=>[]
  | a::p,q=>plus (scale a q) (0::times p q)
theorem times_val (p q:List R) (x:R):val (times p q) x=val p x*val q x:=by
  induction p with
  | nil=>dsimp [times,val];grind
  | cons a p ih=>
    change val (plus (scale a q) (0::times p q)) x=(a+x*val p x)*val q x
    rw [plus_val,scale_val];change a*val q x+(0+x*val (times p q) x)=_;rw [ih];grind
end LQG.Kinematics.RationalContacts
