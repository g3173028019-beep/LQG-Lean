import LQG.Geometry.FourFaceFiniteTransform
import LQG.Geometry.ShapeCrossRatioInterpolation
/-! Polynomial uniqueness for the actual coherent chart. Distinct roots
are removed by synthetic division over Rat. Thus equality at finitely
many explicit magnetic evaluations implies equality of all coefficients. -/
namespace LQG.Geometry.ShapePolynomialUniqueness
open Lean.Grind LQG.Geometry.SchwingerShapeReduction LQG.Geometry.ShapeCrossRatioInterpolation
open LQG.Geometry.LegendreSchwingerChart LQG.Geometry.FourFaceFiniteTransform
set_option maxHeartbeats 1400000
def H : List Rat→Rat→Rat | [],_=>0 | p::t,x=>p+x*H t x
def Q : List Rat→Rat→List Rat
 | [],_=>[] | [p],_=>[]
 | _::q::t,a=>H (q::t) a::Q (q::t) a

theorem factor (ps:List Rat) (a x:Rat) : H ps x-H ps a=(x-a)*H (Q ps a) x := by
 induction ps with
 | nil=>simp [H,Q];grind
 | cons p t ih=>
   cases t with
   | nil=>simp [H,Q];grind
   | cons q t=>
     change p+x*H (q::t) x-(p+a*H (q::t) a)=
       (x-a)*(H (q::t) a+x*H (Q (q::t) a) x)
     calc _ = (x-a)*H (q::t) a+x*(H (q::t) x-H (q::t) a) := by grind
          _ = _ := by rw [ih];grind

theorem lengthQ (ps:List Rat) (a:Rat) : (Q ps a).length=ps.length-1 := by
 induction ps with
 | nil=>rfl
 | cons p t ih=>cases t with
                 | nil=>rfl
                 | cons q t=>simp only [Q,List.length_cons,ih];omega

theorem extract (ps:List Rat) (a:Rat) (hv:H ps a=0) (hq:∀c∈Q ps a,c=0) : ∀c∈ps,c=0 := by
 induction ps with
 | nil=>simp
 | cons p t ih=>
   cases t with
   | nil=>simp [H] at hv;intro c hc;rw [List.mem_singleton.mp hc];grind
   | cons q t=>
     have hx:=hq (H (q::t) a) (by simp [Q])
     have ht:=ih hx (fun c hc=>hq c (by rw [Q];exact .tail _ hc))
     change p+a*H (q::t) a=0 at hv;rw [hx] at hv
     intro c hc;rcases List.mem_cons.mp hc with rfl|h;grind;exact ht c h

theorem roots (xs:List Rat) (ps:List Rat) (nd:xs.Nodup) (l:ps.length≤xs.length)
    (h:∀x∈xs,H ps x=0) : ∀c∈ps,c=0 := by
 induction xs generalizing ps with
 | nil=>
   change ps.length≤0 at l
   have he:ps=[]:=List.length_eq_zero_iff.mp (by omega)
   simp [he]
 | cons a xs ih=>
   obtain ⟨ha,ht⟩:=List.nodup_cons.mp nd
   have hv:=h a (by simp)
   apply extract ps a hv
   apply ih (Q ps a) ht (by rw [lengthQ];simp at l;omega)
   intro x hx
   have hp:=h x (by simp [hx]);have e:=factor ps a x
   have ne:x-a≠0:=by
     intro eq
     have ex:x=a:=by grind
     exact ha (ex ▸ hx)
   apply cancel _ _ _ ne;rw [←e,hp,hv];grind

theorem snoc (ps:List Rat) (c x:Rat) : H (ps++[c]) x=H ps x+c*x^ps.length := by
 induction ps with
 | nil=>simp [H];grind
 | cons p ps ih=>simp only [List.cons_append,H,List.length_cons,Semiring.pow_succ,ih];grind

theorem indexed (n:Nat) (f:Nat→Rat) (x:Rat) :
    H ((List.range n).map f) x=sums n (fun k=>f k*x^k) := by
 induction n with
 | zero=>rfl
 | succ n ih=>simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,snoc,ih,
                            List.length_map,List.length_range,sums]

theorem onepow (n:Nat) : (1:Rat)^n=1 := by induction n with
                                            | zero=>rfl
                                            | succ n ih=>rw [Semiring.pow_succ,ih];grind

theorem evaluation (n:Nat) (f:Nat→Rat) (x:Rat) :
    eval n f (chart 1 x)=H ((List.range (n+1)).map f) x := by
 unfold eval;rw [indexed];apply sum_congr;intro k hk
 simp only [F,(values 1 x).1,(values 1 x).2,onepow];grind

theorem chart_unique (n:Nat) (f:Nat→Rat) (h:∀z:Boundary Rat,eval n f z=0) :
    ∀k,k≤n→f k=0 := by
 let xs:List Rat:=(List.range (n+1)).map (fun k:Nat=>(k:Rat))
 have nd:xs.Nodup := by
   change List.Pairwise _ ((List.range (n+1)).map (fun k:Nat=>(k:Rat)))
   apply List.pairwise_map.mpr
   exact (List.nodup_range (n:=n+1)).imp (fun h e=>h (Rat.natCast_inj.mp e))
 have all0:=roots xs ((List.range (n+1)).map f) nd (by simp [xs]) (fun x _=>(evaluation n f x).symm.trans (h _))
 intro k hk;apply all0;exact List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),rfl⟩
#print axioms chart_unique
end LQG.Geometry.ShapePolynomialUniqueness
