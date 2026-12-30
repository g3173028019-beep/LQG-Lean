import Lean
/-! CP14 exact four-cycle old-flux recoupling: a macroscopic response
absent for every other permutation class. The physical/probability
interpretation is separate from these finite algebra certificates. -/
namespace LQG.Geometry.ALM2015ScreenedCycleNondegenerateLaw

/-- After vectorizing the true singlets, G_i=L_(i+1)−R_i acts on
matrix space. A repeated adjacent site in the antisymmetric product
gives i times a dot, all other terms are genuine 3-site triples. -/
inductive Component where
  | dot (i j : Nat)
  | cubic (i j k : Nat)
deriving DecidableEq, Repr

def contracted (i j k : Nat) : Component :=
  if i=j then .dot i k else if j=k then .dot i j else .cubic i j k

def splitRay (i : Nat) : List (Nat×Int) := [(i+1,1),(i,-1)]
def expanded : List (Component × Int) :=
  (splitRay 1).flatMap fun ia =>
  (splitRay 2).flatMap fun jb =>
  (splitRay 3).map fun kc =>
    (contracted ia.1 jb.1 kc.1,ia.2*jb.2*kc.2)

def coeff (t : Component) : Int :=
  ((expanded.filter (fun e => e.1=t)).map Prod.snd).sum

/-- In particular the two formally imaginary G_2·G_3 contributions
cancel, while the two opposite diagonal pair corrections survive. -/
theorem fullEightTerms :
    expanded.length=8 ∧ coeff (.cubic 2 3 4)=1 ∧
    coeff (.cubic 1 3 4)= -1 ∧ coeff (.cubic 1 2 4)=1 ∧
    coeff (.cubic 1 2 3)= -1 ∧ coeff (.dot 1 3)=1 ∧
    coeff (.dot 2 4)= -1 ∧ coeff (.dot 2 3)=0 := by decide

/-- At each omitted-vertex triple, the squared SO(3) epsilon sums
to six. Uniform independent normalized traces give 6*(x/3)^3. -/
theorem fullCycleFourthMoment (x : Rat) :
    16*(4*(6*(x/3)^3)+2*(3*(x/3)^2)) =
      (32/9)*x^2*(4*x+3) := by grind

theorem pairedVsCyclic (x : Rat) :
    (32/9)*x^2*(4*x+3)-(64/3)*x^2 =
      (32/9)*x^2*(4*x-3) := by grind

theorem halfSpinCoincidence :
    (32/9:Rat)*(3/4)^2*(4*(3/4)+3)=12 ∧
    (64/3:Rat)*(3/4)^2=12 := by constructor <;> grind

/-- The affine oriented determinant of four points is the alternating
sum of their three-point determinants. Here the three differences
are written along the actual cyclic path, not all from vertex one. -/
structure P where
  x : Int
  y : Int
  z : Int

def sub (a b : P) : P := ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩
def det (a b c : P) : Int :=
  a.x*(b.y*c.z-b.z*c.y)-a.y*(b.x*c.z-b.z*c.x)+a.z*(b.x*c.y-b.y*c.x)

theorem signedCell (a b c d : P) :
    det (sub b a) (sub c b) (sub d c)=
      det b c d-det a c d+det a b d-det a b c := by
  cases a; cases b; cases c; cases d
  unfold det sub
  grind

/-- M=sum(v−mean)(v−mean)^T. Writing the 3 edges from the fourth
point as columns U, 4M=U (4I−11ᵀ) Uᵀ. det(4I−11ᵀ)=16, hence
det(edge matrix)^2=4 det(M). -/
theorem covarianceDet :
    det ⟨3,-1,-1⟩ ⟨-1,3,-1⟩ ⟨-1,-1,3⟩=16 := by decide

/-- E[D²]=8/9, max D²=256/27. This rational implication turns the
exact limiting 2nd moment and sharp tetrahedral support into an
explicit uniformly positive tail of normalized V. -/
theorem positiveLimitingTail (prob : Rat)
    (h : 8/9≤(1-prob)*(4/9)+prob*(256/27)) :
    3/61≤prob := by grind

#print axioms fullEightTerms
#print axioms fullCycleFourthMoment
#print axioms signedCell
#print axioms covarianceDet
#print axioms positiveLimitingTail
end LQG.Geometry.ALM2015ScreenedCycleNondegenerateLaw
