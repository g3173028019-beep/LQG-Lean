import Lean

/-! One exact nonzero minor for the full derivative of ten true marked Weyl
phase-controlled expectations, using the actual quadratic character. The
cyclotomic ring map used in this certificate sends ζ₁₁ to 2 in F₂₃. -/
namespace LQG.Geometry.HLLActualWeylChirpJacobian

set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

abbrev M := List (List Int)
def table (f : Nat → Nat → Int) : M :=
  (List.range 10).map fun r => (List.range 10).map fun c => f r c

def atM (a : M) (r c : Nat) : Int := (a[r]?.getD [])[c]?.getD 0

def mul (a b : M) : M := table fun r c =>
  ((List.range 10).foldl (fun s k => s+atM a r k*atM b k c) 0)%23

def root (e : Int) : Int := (2^((e%11).toNat))%23

def phase (j k : Nat) : Int := (k:Int)^2-(j:Int)*k

/-- Remove common scalar i/121 from dp_j/df_l at z_k=ζ^(k²).
Drop row j=10 for unit probability sum, fix f_0=0 for global phase. -/
def chirpJ : M := table fun j c =>
  ((List.range 11).foldl (fun s k =>
    s+root (phase j (c+1)-phase j k)-root (phase j k-phase j (c+1))) 0)%23

def harmonic (r j : Nat) : Int :=
  let t := (Int.ofNat (r%5+1))*(Int.ofNat j)
  if r<5 then root t+root (-t) else root t-root (-t)

/-- Remove nonzero row scales (cos and sine), subtract the eleventh
marked branch. Physical polarization matrices multiply this on the left. -/
def tidalD : M := table fun r j => (harmonic r j-harmonic r 10)%23

/-- A valid reduction of the true primitive 11th root. -/
theorem cyclotomicReduction :
    (((List.range 11).map (fun (j : Nat) => root (Int.ofNat j))).foldl (·+·) 0)%23=0 ∧ root 1 ≠ 1 := by decide

def B : M := [
  [11,8,21,13,7,7,13,21,8,11],
  [7,13,21,8,11,18,11,8,21,13],
  [18,11,8,21,13,7,7,13,21,8],
  [7,7,13,21,8,11,18,11,8,21],
  [11,18,11,8,21,13,7,7,13,21],
  [13,7,7,13,21,8,11,18,11,8],
  [8,11,18,11,8,21,13,7,7,13],
  [21,13,7,7,13,21,8,11,18,11],
  [21,8,11,18,11,8,21,13,7,7],
  [8,21,13,7,7,13,21,8,11,18]]

def D : M := [
  [11,0,19,20,15,13,13,15,20,19],
  [15,0,19,17,1,4,4,1,17,19],
  [14,0,16,22,3,18,18,3,22,16],
  [19,0,5,8,21,4,4,21,8,5],
  [21,0,10,2,6,7,7,6,2,10],
  [13,3,11,18,16,4,22,10,8,15],
  [21,19,1,7,16,8,11,3,12,18],
  [5,10,14,7,18,8,2,15,3,19],
  [3,6,21,16,17,5,1,12,13,8],
  [14,5,1,17,16,19,9,12,11,4]]

def inv : M := [
  [20,5,21,2,9,5,2,9,19,4],
  [10,17,11,3,6,4,12,13,2,10],
  [5,15,19,12,1,12,1,20,3,21],
  [11,14,15,18,3,1,17,21,8,8],
  [7,10,14,6,13,21,9,18,16,22],
  [7,10,14,6,13,2,14,5,7,1],
  [11,14,15,18,3,22,6,2,15,15],
  [5,15,19,12,1,11,22,3,20,2],
  [10,17,11,3,6,19,11,10,21,13],
  [20,5,21,2,9,18,21,14,4,19]]

theorem trueChirpIsB : chirpJ = B := by decide

theorem trueTidesAreD : tidalD = D := by decide

def unit : M := table fun r c => if r=c then 1 else 0

/-- Left inverse is checked entrywise in the kernel. This verifies an actual
nonzero full derivative rather than separate lists of Fourier residues. -/
theorem fullWeylJacobianLeftInverse : mul inv (mul tidalD chirpJ) = unit := by
  rw [trueTidesAreD, trueChirpIsB]
  decide

end LQG.Geometry.HLLActualWeylChirpJacobian
