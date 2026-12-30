import LQG.Kinematics.ClosedCarrierDeckGroup
/-! Exact kinematics of many unresolved interior punctures on one coarse
edge. The actual fine links are in bijection with their ordered prefixes
and their final coarse product. The path with inserted pulses reads as
independently conjugated kicks only after the individual prefixes are
kept: simply commuting them through the coarse holonomy is incorrect. -/
namespace LQG.Kinematics.HiddenOrderedLinks
open ClosedCarrier ClosedCarrier.Laws
universe u
variable {G:Type u} [One G] [Mul G] [Inv G] [Laws G]
def prefixes (s:G):List G→List G
  | []=>[]
  | a::r=>s*a::prefixes (s*a) r
def differences (s:G):List G→List G
  | []=>[]
  | a::r=>s⁻¹*a::differences a r
def last (s:G):List G→G
  | []=>s
  | a::r=>last a r
def total (s:G):List G→G
  | []=>s
  | a::r=>total (s*a) r
theorem invert_prefix (s:G) (w:List G):differences s (prefixes s w)=w:=by
  induction w generalizing s with
  | nil=>rfl
  | cons a w ih=>simp only [prefixes,differences,inv_left,ih]
theorem invert_difference (s:G) (w:List G):prefixes s (differences s w)=w:=by
  induction w generalizing s with
  | nil=>rfl
  | cons a w ih=>simp only [prefixes,differences,inv_right,ih]
theorem ends (s:G) (w:List G):last s (prefixes s w)=total s w:=by
  induction w generalizing s with
  | nil=>rfl
  | cons a w ih=>exact ih (s*a)
def forward (q:List G×G):List G×G:=(prefixes 1 q.1,total 1 q.1*q.2)
def backward (q:List G×G):List G×G:=(differences 1 q.1,(last 1 q.1)⁻¹*q.2)
theorem forward_backward (q:List G×G):forward (backward q)=q:=by
  rcases q with ⟨p,m⟩
  change (prefixes 1 (differences 1 p),total 1 (differences 1 p)*((last 1 p)⁻¹*m))=(p,m)
  rw [←ends,invert_difference,inv_right]
theorem backward_forward (q:List G×G):backward (forward q)=q:=by
  rcases q with ⟨p,m⟩
  change (differences 1 (prefixes 1 p),(last 1 (prefixes 1 p))⁻¹*(total 1 p*m))=(p,m)
  rw [invert_prefix,ends,inv_left]
/-- (fine link, pulse at its end), followed by one plain last fine link. -/
def inserted : List (G×G)→G→G
  | [],tail=>tail
  | (a,k)::w,tail=>a*k*inserted w tail
def factors (s:G):List (G×G)→List G
  | []=>[]
  | (a,k)::w=>(s*a*k*(s*a)⁻¹)::factors (s*a) w
def mult (w:List G):G:=w.foldr (·*·) 1
theorem telescopes (s:G) (w:List (G×G)) (tail:G):
    s*inserted w tail=mult (factors s w)*(total s (w.map Prod.fst)*tail):=by
  induction w generalizing s with
  | nil=>simp only [inserted,factors,mult,List.foldr_nil,List.map_nil,total,unitL]
  | cons pair w ih=>
    rcases pair with ⟨a,k⟩
    change s*(a*k*inserted w tail)=(s*a*k*(s*a)⁻¹*mult (factors (s*a) w))*(total (s*a) (w.map Prod.fst)*tail)
    simp only [assoc]
    rw [←ih (s*a)]
    simp only [assoc,inv_mul,inv_left]
theorem actual_factorization (w:List (G×G)) (tail:G):
    inserted w tail=mult (factors 1 w)*(forward (w.map Prod.fst,tail)).2:=by
  simpa only [unitL,forward] using telescopes (1:G) w tail
#print axioms forward_backward
#print axioms actual_factorization
end LQG.Kinematics.HiddenOrderedLinks
