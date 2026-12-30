import LQG.Continuum.EPRLBulkGeometricPencil

/-! Mod-three color separation of all actual hinge-star vertices in
the full Lorentzian Freudenthal lattice. Used to eliminate mixed
geometric chirality stationary points through true flat metric
perturbations, without any interior parity or spin projector. -/
namespace LQG.Continuum.EPRLBulkChiralityGap

abbrev Pt := List Int
def coords (m : Nat) : Pt :=
 (List.range 4).map fun i=>Int.ofNat ((m/2^i)%2)
def base (m : Nat) : Pt := (coords m).map (·-1)
def zero : Pt := [0,0,0,0]
def advance (v : Pt) (i : Nat) := v.set i (v[i]!+1)
def chart (v : Pt) (order : List Nat) : List Pt :=
 order.foldl (fun p i=>p++[advance p.getLast! i]) [v]
def st : List (List Pt) :=
 ((List.range 16).flatMap fun k=>
    LQG.Continuum.EPRLBulkGeometricPencil.certificates.map fun (s,_)=>chart (base k) s
 ).filter (·.contains zero)

def disjoint (a b : Nat) : Bool :=
 (List.range 4).all fun i=>((a/2^i)%2)*((b/2^i)%2)==0
def pairs : List (Nat × Nat) :=
 ((List.range 15).flatMap fun i=>
  (List.range 15).map fun j=>(i+1,j+1)).filter fun (a,b)=>disjoint a b
def star (a b : Nat) :=
 st.filter fun v=>v.contains (coords a) && v.contains (coords (a+b))
def color (v : Pt) := v.map (·%3)

def separated (a b : Nat) : Bool :=
 let vs:=((star a b).flatMap id).eraseDups
 (vs.map color).eraseDups.length==vs.length

theorem nativeStarCounts :
 st.length=120 ∧ pairs.length=50 ∧
 (pairs.filter fun (a,b)=>(star a b).length==4).length=30 ∧
 (pairs.filter fun (a,b)=>(star a b).length==6).length=20 :=
 by decide +kernel

theorem physicalStarColorSeparation :
 pairs.all (fun (a,b)=>separated a b)=true := by decide +kernel

theorem mixedOrientationCount :
 30*(2^4-2)+20*(2^6-2)=1660 ∧ 3^4*1660=134460 := by decide +kernel

/-- The real oriented boost derivative on a closed four/six-cell
hinge depends only on differences of adjacent chirality signs. -/
theorem fourBoostTelescoping (x₀ x₁ x₂ x₃ e₀ e₁ e₂ e₃ : Rat) :
 e₀*(x₁-x₀)+e₁*(x₂-x₁)+e₂*(x₃-x₂)+e₃*(x₀-x₃)=
 (e₃-e₀)*x₀+(e₀-e₁)*x₁+(e₁-e₂)*x₂+(e₂-e₃)*x₃ := by grind

theorem sixBoostTelescoping (x₀ x₁ x₂ x₃ x₄ x₅ e₀ e₁ e₂ e₃ e₄ e₅ : Rat) :
 e₀*(x₁-x₀)+e₁*(x₂-x₁)+e₂*(x₃-x₂)+e₃*(x₄-x₃)+e₄*(x₅-x₄)+e₅*(x₀-x₅)=
 (e₅-e₀)*x₀+(e₀-e₁)*x₁+(e₁-e₂)*x₂+(e₂-e₃)*x₃+
 (e₃-e₄)*x₄+(e₄-e₅)*x₅ := by grind

theorem mixedFourDerivative (a b c d : Rat)
 (mixed : ¬(a=b ∧ b=c ∧ c=d)) :
 (d-a≠0 ∨ a-b≠0 ∨ b-c≠0 ∨ c-d≠0) := by grind

theorem mixedSixDerivative (a b c d e f : Rat)
 (mixed : ¬(a=b ∧ b=c ∧ c=d ∧ d=e ∧ e=f)) :
 (f-a≠0 ∨ a-b≠0 ∨ b-c≠0 ∨ c-d≠0 ∨ d-e≠0 ∨ e-f≠0) := by grind

end LQG.Continuum.EPRLBulkChiralityGap
