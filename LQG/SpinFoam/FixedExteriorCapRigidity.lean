import Lean

/- Exact cap-vs-side separation and modular polynomial certificate for
   ordinary fixed exterior coherent boundary of the true 24-cell link.
   The physical Lorentz transport and full analytic integration are
   separately argued; these are their exact finite arithmetic witnesses. -/
namespace LQG.SpinFoam.FixedExteriorCapRigidity

theorem capMargins :
    (80*606-1271 : Int)^2 - 80^2*313854=220024081 ∧
    (80*1010-2887 : Int)^2 - 80^2*898846=317821169 ∧
    (80*1515-3392 : Int)^2 - 80^2*2152761=101054464 ∧
    (80*202-383 : Int)^2 - 80^2*32761=39243329 := by decide

theorem twoSideMargins :
    (2000*2525+7*3796 : Int)^2 - 2000^2*6440157=10955271184 ∧
    (2000*404+9*1175 : Int)^2 - 2000^2*167211=1221030625 := by decide

theorem sideRegionStrictlyInsideCapGap :
    (7*40 : Nat)<1000 ∧ (9*40 : Nat)<1000 := by decide

def a : List Nat := [0,15,0,13,0,6,0,14,0,8,0,8,0,8,0,2,0,11,0,4,0,9,0,18,0,4,0,14,0,16,0,4,0,13,0,6,0,17,0,5,0,16]
def b : List Nat := [13,0,9,7,15,13,14,4,13,13,6,4,0,7,6,16,11,16,6,0,16,17,17,0,11,17,14,16,15,17,15,4,15,7,3,0,15,7,3,10,2,0,4,18]
def s : List Nat := [7,10,15,14,9,10,8,14,14,15,5,16,13,17,17,2,18,12,11,7,6,16,5,14,7,0,2,12,10,7,1,12,17,17,9,15,10,12,12,11,8,11,8]
def t : List Nat := [3,8,1,8,18,13,5,18,0,3,2,18,17,16,14,13,13,8,2,3,7,5,12,6,0,16,9,15,12,9,5,16,8,0,16,1,12,7,13,4,14]

def coeff (a b : List Nat) (k : Nat) : Nat :=
  (List.range (k+1)).foldl
    (fun n i => (n + a.getD i 0 * b.getD (k-i) 0) % 19) 0

def bezoutAt (k : Nat) : Bool :=
  (coeff a s k + coeff b t k) % 19 == (if k=0 then 1 else 0)

set_option maxRecDepth 4096 in
theorem bezout0 : (List.range 12).all bezoutAt = true := by decide
set_option maxRecDepth 4096 in
theorem bezout1 : (List.range 12).all (fun k => bezoutAt (k+12)) = true := by decide
set_option maxRecDepth 4096 in
theorem bezout2 : (List.range 12).all (fun k => bezoutAt (k+24)) = true := by decide
set_option maxRecDepth 4096 in
theorem bezout3 : (List.range 12).all (fun k => bezoutAt (k+36)) = true := by decide
set_option maxRecDepth 4096 in
theorem bezout4 : (List.range 12).all (fun k => bezoutAt (k+48)) = true := by decide
set_option maxRecDepth 4096 in
theorem bezout5 : (List.range 12).all (fun k => bezoutAt (k+60)) = true := by decide
set_option maxRecDepth 4096 in
theorem bezout6 : (List.range 12).all (fun k => bezoutAt (k+72)) = true := by decide

theorem preservedLeading : a.getD 41 0 = 16 ∧ b.getD 43 0 = 18 := by decide

#print axioms twoSideMargins
#print axioms bezout0
#print axioms bezout6
end LQG.SpinFoam.FixedExteriorCapRigidity
