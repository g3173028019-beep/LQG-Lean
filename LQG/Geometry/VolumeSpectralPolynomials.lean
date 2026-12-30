import Std
/-! Algebraic core of the finite spectral readout. A monic Jacobi
continuant and its formal derivative, no choice of field or root solver.
The diagonal Christoffel-Darboux identity is a positive sum of squares
when the bond products are positive. -/
namespace LQG.Geometry.VolumeSpectralPolynomials
open Lean.Grind
set_option maxHeartbeats 1500000
variable {R:Type} [CommRing R]
def poly (L:Nat→R) (x:R) : Nat→R
 | 0=>1 | 1=>x | s+2=>x*poly L x (s+1)-L (s+1)*poly L x s
def slope (L:Nat→R) (x:R) : Nat→R
 | 0=>0 | 1=>1
 | s+2=>poly L x (s+1)+x*slope L x (s+1)-L (s+1)*slope L x s
/-- Two-variable polynomial divided difference; it specializes
to the actual formal derivative, including at arbitrary spectral roots. -/
def delta (L:Nat→R) (x y:R):Nat→R
 | 0=>0 | 1=>1
 | s+2=>poly L x (s+1)+y*delta L x y (s+1)-L (s+1)*delta L x y s
theorem difference (L:Nat→R) (x y:R) (n:Nat) :
 (x-y)*delta L x y n=poly L x n-poly L y n := by
 have h (k:Nat):(x-y)*delta L x y k=poly L x k-poly L y k ∧
      (x-y)*delta L x y (k+1)=poly L x (k+1)-poly L y (k+1) := by
   induction k with
   | zero=>simp [delta,poly] <;> grind
   | succ k ih=>
     refine ⟨ih.2,?_⟩
     simp only [delta,poly];calc _ = (x-y)*poly L x (k+1)+y*((x-y)*delta L x y (k+1))-L (k+1)*((x-y)*delta L x y k) := by grind
                                 _ = _ := by rw [ih.1,ih.2];grind
 exact (h n).1
theorem derivative (L:Nat→R) (x:R) (n:Nat) : delta L x x n=slope L x n := by
 have h (k:Nat):delta L x x k=slope L x k ∧ delta L x x (k+1)=slope L x (k+1) := by
   induction k with
   | zero=>exact ⟨rfl,rfl⟩
   | succ k ih=>exact ⟨ih.2,by simp only [delta,slope,ih.1,ih.2]⟩
 exact (h n).1

/-- For fixed x this contains every channel k≤m; L_j for all larger
channels appears via its incoming square-amplitude transfer. -/
def mass (L:Nat→R) (x:R):Nat→R
 | 0=>1
 | s+1=>(poly L x (s+1))^2+L (s+1)*mass L x s
def off (L:Nat→R) (x y:R):Nat→R
 | 0=>1
 | s+1=>poly L x (s+1)*poly L y (s+1)+L (s+1)*off L x y s
theorem CD (L:Nat→R) (x y:R) (m:Nat) :
 (x-y)*off L x y m=poly L x (m+1)*poly L y m-poly L y (m+1)*poly L x m := by
 induction m with
 | zero=>simp [off,poly] <;> grind
 | succ m ih=>
   simp only [off,poly]
   calc _ = (x-y)*poly L x (m+1)*poly L y (m+1)+L (m+1)*((x-y)*off L x y m) := by grind
        _ = _ := by rw [ih];grind
theorem CD_diagonal (L:Nat→R) (x:R) (m:Nat) :
 slope L x (m+1)*poly L x m-poly L x (m+1)*slope L x m=mass L x m := by
 induction m with
 | zero=>simp [slope,poly,mass] <;> grind
 | succ m ih=>
   simp only [slope,poly,mass]
   calc _ = (poly L x (m+1))^2+L (m+1)*(slope L x (m+1)*poly L x m-poly L x (m+1)*slope L x m) := by grind
        _ = _ := by rw [ih]
#print axioms CD
#print axioms CD_diagonal
end LQG.Geometry.VolumeSpectralPolynomials
