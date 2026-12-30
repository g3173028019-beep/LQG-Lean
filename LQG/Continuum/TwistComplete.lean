import LQG.Continuum.TorusFourier
/-! Identify the actual shifted SU(2) lattice plane waves with the standard
four-torus Fourier characters times one nonsingular phase. Applying the
inverse transform separately in the three true traceless polarizations
yields a reconstruction for *every* complexified adjoint field in a
fundamental cell; hence no scalar adjoint Fourier families are being omitted. -/
noncomputable section
open Matrix Complex
open scoped BigOperators
namespace LQG.Continuum.Sheet.Twist
open LQG.Continuum.Cube
def liftSite {l:ℕ} (x:Lattice l):Site:=fun i=>(x i).val
def frequencies {l:ℕ} (n:Lattice l):Dir→ℤ:=fun i=>(n i).val

theorem product_wave (k:Dir→ℝ) (x:Site):wave k x=∏i:Dir,Complex.exp ((x i:ℂ)*(k i:ℂ)*Complex.I):=by
  unfold wave dotPhase;push_cast;rw [Finset.sum_mul,Complex.exp_sum]
private theorem single_factor {l:ℕ} (a x:Cycle l) (b:F):
    Complex.exp ((x.val:ℂ)*(freq (l+1) (a.val:ℤ) b:ℂ)*Complex.I)=
    Complex.exp ((x.val:ℂ)*(freq (l+1) 0 b:ℂ)*Complex.I)*ZMod.stdAddChar (a*x):=by
  have h:=ZMod.stdAddChar_coe (N:=l+1) ((a.val:ℤ)*(x.val:ℤ))
  simp only [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val] at h
  rw [h,←Complex.exp_add];congr 1
  unfold freq;push_cast;ring
theorem wave_factor {l:ℕ} (v:Dir→Plane) (c:Fin 3) (n x:Lattice l):
    wave (momentum (l+1) (frequencies n) v c) (liftSite x) =
      wave (momentum (l+1) (fun _=>0) v c) (liftSite x)*char4 n x:=by
  rw [product_wave,product_wave];unfold char4;rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl;intro i _
  simpa only [momentum,frequencies,liftSite,Int.cast_natCast] using single_factor (n i) (x i) (shift v c i)

def dualColour (X:ColourMat):Fin 3→ℂ:=![-Complex.I*X 0 0,(X 1 0-X 0 1)/2,Complex.I*(X 0 1+X 1 0)/2]
theorem colour_resolution (X:ColourMat) (ht:X.trace=0):
    (∑c:Fin 3,dualColour X c • matrices c)=X:=by
  have h:X 0 0+X 1 1=0:=by simpa [Matrix.trace,Fin.sum_univ_two] using ht
  have hd:X 1 1= -X 0 0:=by linear_combination h
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three,matrices,dualColour,hd,Matrix.smul_apply] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem complete_colour_fields {l:ℕ} (v:Dir→Plane) (X:Lattice l → ColourMat) (ht:∀x,(X x).trace=0):
    ∃a:Fin 3→Lattice l→ℂ,∀x,X x=∑c:Fin 3,∑n:Lattice l,
      a c n • field (momentum (l+1) (frequencies n) v c) c (liftSite x):=by
  let dc:=fun c:Fin 3=>fun x:Lattice l=>dualColour (X x) c
  let chirp:=fun c:Fin 3=>fun x:Lattice l=>wave (momentum (l+1) (fun _=>0) v c) (liftSite x)
  have hn (c:Fin 3) (x:Lattice l):chirp c x≠0:=Complex.exp_ne_zero _
  choose a ha using fun c:Fin 3=>chirped_complete (chirp c) (dc c) (hn c)
  refine ⟨a,?_⟩;intro x
  rw [←colour_resolution (X x) (ht x)] 
  apply Finset.sum_congr rfl;intro c _
  calc dualColour (X x) c • matrices c=(∑n:Lattice l,a c n*(chirp c x*char4 n x)) • matrices c:=by rw [←ha]
       _=∑n:Lattice l,a c n • field (momentum (l+1) (frequencies n) v c) c (liftSite x):=by
          rw [Finset.sum_smul];apply Finset.sum_congr rfl;intro n _
          rw [field,wave_factor,←mul_smul]
#print axioms colour_resolution
#print axioms complete_colour_fields
end LQG.Continuum.Sheet.Twist
