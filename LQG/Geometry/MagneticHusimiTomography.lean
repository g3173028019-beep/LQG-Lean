import LQG.Geometry.HusimiClosedProbeGrid
/-! Direct finite extraction of the UNKNOWN magnetic density coefficients
from product-coherent readings. No separability, diagonality, all-equal
spins or prior classical phase constraints on the matrix are assumed.
Binomial weights from occupation-state normalization are nonzero diagonal
basis factors and are included in the coefficients C. -/
namespace LQG.Geometry.MagneticHusimiTomography
open Lean.Grind Std LQG.Geometry.HusimiAngularInterpolation LQG.Geometry.HusimiConicDivision
open LQG.Geometry.HusimiClosedProbeGrid
variable {R:Type} [Field R]
def read (m:Nat) (C:Nat→Nat→R) (x y:R):R:=
 sigma (m+1) (fun i=>sigma (m+1) (fun j=>C i j*x^i*y^j))

theorem finite_sum (m K:Nat) (f:Nat→Biv R) (h:∀i,i<K→Bound m (f i)):
 Bound m (fun x y=>sigma K (fun i=>f i x y)) := by
 induction K with
 | zero=>exact bound_zero _
 | succ k ih=>
   have a:=ih (fun i hi=>h i (by omega));have b:=h k (by omega)
   have s:=Bound.lin (1:R) 1 a b
   have eq:(fun x y=>1*sigma k (fun i=>f i x y)+1*f k x y)=fun x y=>sigma (k+1) (fun i=>f i x y):=by
    funext x y;rw [sigma_succ];grind
   rw [eq] at s;exact s

theorem degree (m:Nat) (C:Nat→Nat→R):Bound m (read m C):=by
 apply finite_sum m (m+1) (fun i x y=>sigma (m+1) (fun j=>C i j*x^i*y^j))
 intro i hi
 apply finite_sum m (m+1) (fun j x y=>C i j*x^i*y^j)
 intro j hj;have h:=Bound.mon (R:=R) i j (show i≤m by omega) (show j≤m by omega)
 have s:=Bound.lin (C i j) 0 h h
 have eq:(fun x y:R=>C i j*(x^i*y^j)+0*(x^i*y^j))=fun x y=>C i j*x^i*y^j:=by funext x y;grind
 rw [eq] at s;exact s

theorem enough_x {m:Nat} {q:List (Cloud R)} (v:Valid m q):
 ∃xs:List R,xs.Nodup ∧ m+1≤xs.length := by
 cases v with
 | base r h=>exact ⟨r.nodes.map Prod.fst,h.2.1,by rw [List.length_map,h.2.2.1];omega⟩
 | step r h _ _=>exact ⟨r.nodes.map Prod.fst,h.2.1,by rw [List.length_map,h.2.2.1];omega⟩

theorem coefficients (m:Nat) (V:List R) (nd:V.Nodup) (sg:m+1≤V.length) (f:Nat→R)
 (h:∀x∈V,sigma (m+1) (fun i=>f i*x^i)=0):∀i,i≤m→f i=0 := by
 have z:=roots V ((List.range (m+1)).map f) nd (by simpa using sg) (fun x hx=>by rw [indexed];exact h x hx)
 intro i hi;exact z _ (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩)

theorem single_magnetic {m:Nat} {q:List (Cloud R)} (V:Valid m q) (C:Nat→Nat→R)
 (null:∀p,sampled q p→read m C p.1 p.2=0):∀i j,i≤m→j≤m→C i j=0 := by
 have H:=unique V (degree m C) null
 obtain ⟨xs,nd,lg⟩:=enough_x V
 have ycoef (y:R) (x:R):
 read m C x y=sigma (m+1) (fun i=>(sigma (m+1) (fun j=>C i j*y^j))*x^i) := by
  unfold read;apply sigma_eq;intro i _
  have z:=sigma_scale (m+1) (x^i) (fun j=>C i j*y^j)
  calc _=sigma (m+1) (fun j=>x^i*(C i j*y^j)):=by apply sigma_eq;intro k _;grind
       _=_:=by rw [z];grind
 have cols (i:Nat) (y:R) (hi:i≤m):sigma (m+1) (fun j=>C i j*y^j)=0 :=
   coefficients m xs nd lg _ (fun x _=>by rw [←ycoef];exact H x y) i hi
 intro i j hi hj;exact coefficients m xs nd lg (C i) (fun y _=>cols i y hi) j hj

abbrev Matrix (R:Type):=List Nat→List Nat→R
def magnetic : List (Setup R)→ Matrix R→List (R×R)→R
 | [],C,_=>C [] []
 | s::ss,C,p::ps=>read s.1 (fun a b=>magnetic ss (fun i j=>C (a::i) (b::j)) ps) p.1 p.2
 | _::_,_,[]=>0
def labels : List (Setup R)→ List Nat→Prop
 | [],[]=>True | s::ss,a::t=>a≤s.1 ∧ labels ss t | _,_=>False
theorem all_magnetic (sets:List (Setup R)) (ok:admissible sets) (C:Matrix R)
 (Z:∀v,productSample sets v→magnetic sets C v=0):
 ∀i j,labels sets i→labels sets j→C i j=0 := by
 induction sets generalizing C with
 | nil=>
  intro i j hi hj
  cases i with
  | cons _ _=>exact False.elim hi
  | nil=>cases j with
    | cons _ _=>exact False.elim hj
    | nil=>exact Z [] trivial
 | cons s ss ih=>
  intro i j hi hj;cases i with
  | nil=>exact False.elim hi
  | cons a I=>cases j with
    | nil=>exact False.elim hj
    | cons b J=>
      have v:=ok s (by simp);have more:admissible ss:=fun r hr=>ok r (.tail _ hr)
      apply ih more (fun k l=>C (a::k) (b::l)) _ I J hi.2 hj.2
      intro tail htail
      have all:=single_magnetic v (fun a b=>magnetic ss (fun i j=>C (a::i) (b::j)) tail)
         (fun p hp=>Z (p::tail) ⟨hp,htail⟩)
      exact all _ _ hi.1 hj.1
#print axioms single_magnetic
#print axioms all_magnetic
end LQG.Geometry.MagneticHusimiTomography
