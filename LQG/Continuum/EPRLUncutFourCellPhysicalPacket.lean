import Init.Grind

namespace LQG.Continuum.EPRLUncutFourCellPhysicalPacket

/-! A projectively normalized null direction cannot be perpendicular to
all the exterior as-seen faces of either true internal tetrahedron.
The noncompact EPRL estimate uses this for an arbitrary *unmeasured*
interior state after the actual CP1 link integration. -/

def bounded (x a : Rat) := -a≤x ∧ x≤a
def rims : List (Rat × Rat × Rat × Rat) :=
 [(1/128,1,1/4,1/6),(1/128,-1,1/3,1/10),
  (-1/128,-1,2/3,1/4),(-1/128,1,3/4,1/7)]

theorem boundSquare (x a : Rat) (h : bounded x a) : x^2≤a^2 := by
  obtain ⟨hl,hu⟩:=h
  have p := Rat.mul_nonneg (show 0≤a+x by grind) (show 0≤a-x by grind)
  grind

theorem nullRayConflict (rim : Rat × Rat × Rat × Rat) (mem : rim∈rims)
    (px py pz : Rat) (nullRay : px^2+py^2+pz^2=1)
    (ab : bounded py (1/4)) (ac : bounded (pz/2) (1/4)) :
    ¬ bounded (rim.2.1*px+rim.2.2.1*py+rim.2.2.2*pz-rim.1) (1/4) := by
  intro av
  have hy := ab
  have ax : bounded px (73/128) := by
    unfold rims at mem
    simp at mem
    unfold bounded at *
    rcases mem with h | h | h | h <;> subst rim <;> dsimp at * <;> grind
  have az : bounded pz (1/2) := by
    unfold bounded at *
    grind
  have xx:=boundSquare px _ ax
  have yy:=boundSquare py _ hy
  have zz:=boundSquare pz _ az
  grind

def exteriorMinSines : List Rat :=
 [80106336604127232/241427903157497953,10322659685952/70205354954833,
  26675356096512/785892553174157,22087453616/18301216427459]

theorem separatedAllCells : exteriorMinSines.all (fun q => decide (1/1000 < q))=true := by
  decide +kernel

theorem fiveStarMargin : (9/10:Rat)*5/2>2 := by decide +kernel

end LQG.Continuum.EPRLUncutFourCellPhysicalPacket
