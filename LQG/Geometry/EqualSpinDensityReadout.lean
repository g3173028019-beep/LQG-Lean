import LQG.Geometry.EqualSpinMatrixUnits
/-! All-spin density readout using genuine shape words. An individual
non-selfadjoint transfer is not taken as a separately measurable real
observable: use its Hermitian and anti-Hermitian quadratures. These
are fixed by the *measured*, generally nonconstant, weight of the basis. -/
namespace LQG.Geometry.EqualSpinDensityReadout
open Lean.Grind LQG.Geometry.EqualSpinMatrixUnits LQG.Geometry.EqualSpinShapeSelectors
open LQG.Geometry.JacobiShapeMetric LQG.Geometry.FourFaceVolumeTrace LQG.Geometry.FourFaceFiniteTransform
set_option maxHeartbeats 1600000
abbrev Mat := Nat→Nat→Rat
def weight (i j:Nat) := wt i/wt j
def measured (n:Nat) (M:Mat) (w:Word) :=
 sums (n+1) (fun k=>sums (n+1) (fun r=>M k r*act n w (basis k) r))
theorem unit_read (n i j:Nat) (hi:i≤n) (hj:j≤n) (M:Mat) :
 measured n M (polyUnit n i j)=M j i := by
 have h:=complete_units n i j hi hj
 have row (k:Nat) : sums (n+1) (fun r=>M k r*act n (polyUnit n i j) (basis k) r)=M k i*basis k j := by
   rw [isolated _ i (by omega) _ (by intro r hr e;rw [h _ r (by omega),ite_eq_right e];grind)]
   rw [h _ i hi,ite_eq_left rfl]
 unfold measured;rw [sum_congr _ _ _ (fun k _=>row k)]
 rw [isolated _ j (by omega) _ (by intro r hr e;unfold basis;rw [ite_eq_right (by omega : j≠r)];grind)]
 simp only [basis,ite_eq_left rfl] <;> grind

/-- The physical density matrix is Hermitian for metric diag(wt), not
necessarily for the artificial unweighted coordinate norm. -/
def herm (n:Nat) (R I:Mat) := ∀i j,i≤n→j≤n→
 wt i*R i j=wt j*R j i ∧ wt i*I i j= -(wt j*I j i)
def X (n i j:Nat) (R:Mat) :=
 (measured n R (polyUnit n i j)+weight i j*measured n R (polyUnit n j i))/2
def Y (n i j:Nat) (I:Mat) :=
 (measured n I (polyUnit n i j)-weight i j*measured n I (polyUnit n j i))/2

theorem tomography (n i j:Nat) (hi:i≤n) (hj:j≤n) (R I:Mat) (hρ:herm n R I) :
 X n i j R=R j i ∧ Y n i j I=I j i := by
 have ⟨r,t⟩:=hρ i j hi hj
 have s:wt j*weight i j=wt i:=divide _ _ (wtNz _)
 have re:weight i j*R i j=R j i := by
   apply LQG.Geometry.LegendreSchwingerChart.cancel _ _ (wt j) (wtNz _);grind
 have im:weight i j*I i j= -I j i := by
   apply LQG.Geometry.LegendreSchwingerChart.cancel _ _ (wt j) (wtNz _);grind
 unfold X Y;rw [unit_read n i j hi hj,unit_read n j i hj hi,unit_read n i j hi hj,unit_read n j i hj hi,re,im]
 constructor
 · have e:=divide (R j i+R j i) 2 (by decide);grind
 · have e:=divide (I j i- -I j i) 2 (by decide);grind

/-- Diagonal plus both Hermitian quadratures for each unordered pair
distinguish all density matrices. This is not tomography using the
bare pair/volume histograms alone; ordered words are essential. -/
theorem distinguish (n:Nat) (R I S T:Mat) (h₁:herm n R I) (h₂:herm n S T)
 (diag:∀i,i≤n→measured n R (polyUnit n i i)=measured n S (polyUnit n i i))
 (cross:∀i j,i<j→j≤n→X n i j R=X n i j S ∧ Y n i j I=Y n i j T) :
 ∀i j,i≤n→j≤n→R i j=S i j ∧ I i j=T i j := by
 have lower (i j:Nat) (ij:i<j) (hj:j≤n) :
     R j i=S j i ∧ I j i=T j i := by
   have a:=tomography n i j (by omega) hj R I h₁;have b:=tomography n i j (by omega) hj S T h₂
   have c:=cross i j ij hj;grind
 intro i j hi hj
 by_cases e:i=j
 · subst j;have d:=diag i hi;rw [unit_read _ _ _ hi hi,unit_read _ _ _ hi hi] at d
   have a:=(h₁ i i hi hi).2;have b:=(h₂ i i hi hi).2
   refine ⟨d,?_⟩;apply LQG.Geometry.LegendreSchwingerChart.cancel _ _ (wt i) (wtNz _);grind
 · by_cases ij:j<i
   · exact lower j i ij hi
   · have h:=lower i j (by omega) hj;have a:=h₁ i j hi hj;have b:=h₂ i j hi hj
     constructor <;> apply LQG.Geometry.LegendreSchwingerChart.cancel _ _ (wt i) (wtNz _) <;> grind
#print axioms tomography
#print axioms distinguish
end LQG.Geometry.EqualSpinDensityReadout
