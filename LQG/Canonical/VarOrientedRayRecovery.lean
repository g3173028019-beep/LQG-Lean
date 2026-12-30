import LQG.Canonical.VarCubicMaxima
/-! The seven selected nested-constraint measurements recover the
unlabelled set of the four genuine oriented outgoing unit tangents
of any orthogonally transformed regular tetrahedron in one fixed
normal chart. All pair brackets are insensitive to that rotation. -/
namespace LQG.Canonical.VarReadout.Third
open Lean.Grind Std Cofactor
variable {R:Type}[Field R][LT R][LE R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
structure Matrix (R:Type) where
  r:V R
  s:V R
  t:V R
def forward(A:Matrix R)(v:V R):V R:=⟨dot A.r v,dot A.s v,dot A.t v⟩
def transpose(A:Matrix R)(v:V R):V R:=⟨A.r.x*v.x+A.s.x*v.y+A.t.x*v.z,
    A.r.y*v.x+A.s.y*v.y+A.t.y*v.z,A.r.z*v.x+A.s.z*v.y+A.t.z*v.z⟩
def orth(A:Matrix R):Prop:=(∀v,forward A (transpose A v)=v) ∧ (∀v,transpose A (forward A v)=v)
private theorem pairing(A:Matrix R)(u v:V R):dot v (forward A u)=dot (transpose A v) u:=by
    dsimp only [dot,forward,transpose];grind
private theorem transpose_dot(A:Matrix R)(o:orth A)(u v:V R):dot (transpose A u) (transpose A v)=dot u v:=by
  rw [←pairing,o.1 v]
def rotated(A:Matrix R)(k:R)(i:Ray):V R:=forward A (tetra k i)
private theorem unit_star(A:Matrix R)(o:orth A)(k:R)(norm:3*k^2=1)(i:Ray):dot (rotated A k i) (rotated A k i)=1:=by
  unfold rotated;rw [pairing,o.2];exact (pair k norm i i).1
private theorem center(A:Matrix R)(k:R):centered (rotated A k):=by
  dsimp only [centered,rotated,forward,four,dot,tetra,starA,mul];grind
private theorem pull_moment(A:Matrix R)(k:R)(v:V R):
      moment (rotated A k) v=moment (tetra k) (transpose A v):=by
  simp only [moment,rotated,four,pairing]
theorem rotated_max(A:Matrix R)(o:orth A)(k:R)(kp:0<k)(n:3*k^2=1)(v:V R)(unit:dot v v=1):
    9*moment (rotated A k) v=8 ↔ ∃i,v=rotated A k i:=by
  rw [pull_moment,(maxima k kp n _ ((transpose_dot A o v v).trans unit)).2]
  constructor
  · rintro ⟨i,eq⟩;have p:=congrArg (forward A) eq;rw [o.1] at p;exact ⟨i,p⟩
  · rintro ⟨i,eq⟩;rw [eq];exact ⟨i,o.2 _⟩
theorem pair_same(A:Matrix R)(o:orth A)(k:R)(u v:V R):
   four (fun i=>dot u (rotated A k i)*dot v (rotated A k i))=4*k^2*dot u v:=by
   simp only [rotated,pairing]
   have e (a b:V R):four (fun i=>dot a (tetra k i)*dot b (tetra k i))=4*k^2*dot a b:=by
     dsimp only [four,dot,tetra,starA,mul];grind
   rw [e,transpose_dot A o]

/-- Both implications: a direction is a physical ray of A iff a ray
of B. No identifying of labels or of transformations in the tetrahedral
stabilizer from these equal-colour central tangents. -/
theorem recover_rays(A B:Matrix R)(a:orth A)(b:orth B)(k:R)(kp:0<k)(n:3*k^2=1)
    (obs:∀i,moment (rotated A k) (direction i)=moment (rotated B k) (direction i)):
    ∀v:V R,(∃i,v=rotated A k i) ↔ (∃j,v=rotated B k j):=by
  have e:=reconstruct _ _ (unit_star A a k n) (unit_star B b k n) (center A k) (center B k) obs
  intro v;constructor
  · rintro ⟨i,eq⟩;have unit:=unit_star A a k n i;rw [←eq] at unit
    apply (rotated_max B b k kp n v unit).1
    rw [←e v];exact (rotated_max A a k kp n v unit).2 ⟨i,eq⟩
  · rintro ⟨i,eq⟩;have unit:=unit_star B b k n i;rw [←eq] at unit
    apply (rotated_max A a k kp n v unit).1
    rw [e v];exact (rotated_max B b k kp n v unit).2 ⟨i,eq⟩
#print axioms pair_same
#print axioms recover_rays
end LQG.Canonical.VarReadout.Third
