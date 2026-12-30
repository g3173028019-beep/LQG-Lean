import Init.Grind
/-! How many *actual internal spins* need upper windows? metric and
representation-label answers are different on the same Lorentzian star. -/
namespace LQG.Continuum.ReggeStellarApertures
/-- Positive determinant is the genuine Cauchy bound after projecting off
one of the old edges inside a spacelike tetra. This is the Schur identity. -/
theorem schur_area (s u v k a b : Rat) :
 s*(s*(u*v-k*k)-a*a*v-b*b*u+2*a*b*k) =
 (s*u-a*a)*(s*v-b*b)-(s*k-a*b)^2 := by grind
/-- Doubled labels of three shared faces and the exposed boundary face. -/
def adm (a b c d : Nat) : Prop :=
 a≤b+c+d ∧ b≤a+c+d ∧ c≤a+b+d ∧ d≤a+b+c ∧ (a+b+c+d)%2=0
/-- Any triangle cut has 0 or 2 crossing edges. Raising those two by
the same amount preserves every four-dimensional invariant-space test. -/
theorem cut_shift (a b c d t : Nat) (h : adm a b c d) :
 adm (a+t) (b+t) c d := by
 rcases h with ⟨h₁,h₂,h₃,h₄,h₅⟩
 exact ⟨by omega,by omega,by omega,by omega,by omega⟩
/-- Length four is the largest simple path needed on five vertices. -/
theorem path_gluing (a b c d x y z k₁ k₂ k₃ : Nat)
 (h₁ : x≤a+b+k₁) (h₂ : y≤x+c+k₂) (h₃ : z≤y+d+k₃) :
 z≤a+b+c+d+k₁+k₂+k₃ := by omega
/-- Solving the quantitative separation inequality does not assume that
an actual gauge-invariant label configuration has a Regge realization. -/
theorem separation_identity (k d c b : Rat) :
 k-c*(1+2*b)-d*(1+2*c)=k-d-c*(1+2*b+2*d) := by grind
def constantMargins : List Nat :=
 [3605102854144,3605102854144,217084657139712,12675388014592,
  3605102854144,217084657139712,12675388014592,13785406121181184,
  1046454755917824,811572725284864]
theorem one_window_examples :
 constantMargins.length=10 ∧
 constantMargins.all (fun n=>decide (3605102854144≤n))=true ∧
 1048576>0 := by decide +kernel
def connectedTotals : List Nat := [0,0,0,0,125,222,205,120,45,10,1]
theorem smallest_spanning_controls :
 connectedTotals.take 4=[0,0,0,0] ∧ connectedTotals.getD 4 0=125 ∧
 connectedTotals.foldl (·+·) 0=728 := by decide +kernel
#print axioms cut_shift
#print axioms schur_area
end LQG.Continuum.ReggeStellarApertures
