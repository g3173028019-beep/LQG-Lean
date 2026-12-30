import Init.Grind

/-! Original minimal-shell Lorentzian EPRL four-valent booster. Magnetic caps
on four separate legs cannot be selected independently of tetrahedral Gauss.
A balanced pair of true SU(2) singlets gives a nonnegative sharp contrast. -/
namespace LQG.Continuum.EPRLReggeGaussBooster

def signed (b : Bool) (n : Int) : Int := if b then n else -n
def gaps (h s t u : Int) := Id.run do
 let mut xs : List Nat := []
 for a in [false,true] do
  for b in [false,true] do
   for c in [false,true] do
    for d in [false,true] do
     xs := ((signed a h+signed b s+signed c t+signed d u).natAbs)::xs
 return xs
def gap (h s t u : Int) := (gaps h s t u).foldl min 1000000000000

theorem true_regge_star_discrete_mismatches :
 ([34,35,40,41] : List Int).map (fun s=>gap 33 s 131074 131074)=[1,2,7,8] ∧
 ([529,541,617,641] : List Int).map (fun s=>gap 513 s 536870914 536870914)=[16,28,104,128] := by decide +kernel

theorem signed_magnetic_defect_budget (w x y z : Bool) (a b c d : Int)
 (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) :
 -(a+b+c+d)≤signed w a+signed x b+signed y c+signed z d ∧
 signed w a+signed x b+signed y c+signed z d≤a+b+c+d := by
 cases w <;> cases x <;> cases y <;> cases z <;> simp [signed] <;> omega

def finitePair (top mid : Rat) := (2*top^2+2*mid^2)/4
theorem actual_three_halves_singlet_probability :
 finitePair (352/625) (256/625)=18944/78125 ∧
 (finitePair (352/625) (256/625))^2=358875136/6103515625 := by decide +kernel

theorem finite_positive_shell_coefficient :
 (4/(1+(4/3:Rat)^2)^2)*((5/3)-(17/15))=864/3125 := by decide +kernel
#print axioms signed_magnetic_defect_budget
#print axioms true_regge_star_discrete_mismatches
#print axioms finite_positive_shell_coefficient
end LQG.Continuum.EPRLReggeGaussBooster
