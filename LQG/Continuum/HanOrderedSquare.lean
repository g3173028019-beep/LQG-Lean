import LQG.Continuum.HanUniformCellPocket
/-! Write the genuine four-corner noncompact spin trace with an ordered
axis pair. Reversing the square conjugates the trace by reversing all
four CP¹ matrices. Its real normalized face reading is unchanged. -/
noncomputable section
open Matrix Finset
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket HanReflect LQG.SpinFoam LQG.SpinFoam.Magnetic
def squareRead {J:Type*}[Fintype J](A B C D:Matrix J J ℂ)(n:ℕ):ℝ:=
 ((A*(B*(C*D))).trace/((n:ℂ)+1)).re
theorem square_reverse {J:Type*}[Fintype J](A B C D:Matrix J J ℂ)(n:ℕ):
 squareRead Aᴴ Dᴴ Cᴴ Bᴴ n=squareRead A B C D n:=by
  have eq:(Aᴴ*(Dᴴ*(Cᴴ*Bᴴ))).trace=Star.star (A*(B*(C*D))).trace:=by
    rw [←Matrix.trace_conjTranspose]
    rw [show Aᴴ*(Dᴴ*(Cᴴ*Bᴴ))=((B*(C*D))*A)ᴴ by simp [Matrix.mul_assoc]]
    rw [Matrix.trace_conjTranspose,Matrix.trace_conjTranspose,Matrix.trace_mul_comm (B*(C*D)) A]
  unfold squareRead;rw [eq]
  have z:Star.star (A*(B*(C*D))).trace/((n:ℂ)+1)=Star.star ((A*(B*(C*D))).trace/((n:ℂ)+1)):=by
    change _=(starRingEnd ℂ) (_/_);simp
  rw [z];rfl
variable {V:Type*}[AddCommGroup V]
def orderedRead (δ:Axis→V)(g:ℝ)(v:V)(a b:Axis)(X:CubeStar.Field V)(i:ℕ):ℝ:=
 squareRead
 (matAt g (i+1) (X v) (half b false) (half a false))
 (matAt g (i+1) (X (v+δ a)) (half a true) (half b false))
 (matAt g (i+1) (X (v+(δ a+δ b))) (half b true) (half a true))
 (matAt g (i+1) (X (v+δ b)) (half a false) (half b true)) (i+1)
theorem ordered_symmetric (δ:Axis→V)(g:ℝ)(v:V)(a b:Axis)(X:CubeStar.Field V)(i:ℕ):
 orderedRead δ g v a b X i = orderedRead δ g v b a X i:=by
  unfold orderedRead
  rw [add_comm (δ b) (δ a)]
  exact (square_reverse _ _ _ _ _).symm.trans (by simp only [←mat_reverse])
theorem physical_ordered [Fintype V](δ:Axis→V)(g:ℝ)(v:V)(d:Plane)(X:CubeStar.Field V)(i:ℕ):
 rows δ g v d X i=orderedRead δ g v (firstAxis d) (secondAxis d) X i:=by
  rw [←cell_physical];simp only [cellRead,ringWord,corner,siteStep,orderedRead,squareRead,
    show (3:Fin 4)=(2:Fin 3).succ by rfl,show (2:Fin 4)=(1:Fin 3).succ by rfl,
    show (2:Fin 3)=(1:Fin 2).succ by rfl,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,add_zero]
#print axioms physical_ordered
#print axioms ordered_symmetric
end LQG.Continuum.HanBulk

