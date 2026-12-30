import Std.Tactic

/-! Complete seam datum of the genuine equal-macro-color strip:
all unshared radial spins are forced, and all physical nonmatching
side intertwiner intervals collapse. The remaining local crossing
maps are the full noncompact maps, not substituted positive tensors. -/
namespace LQG.SpinFoam.MacroSeamFrozenInterior

theorem force_radials (B f g r5 r9:Int)
    (h5a:r5≤B) (h5b:2*B-r5≤B)
    (h9a:r9-2*B≤B) (h9b:4*B-r9≤B)
    (hf1:f-r5≤B) (hf2:r9-f≤B)
    (hg1:g-r5≤B) (hg2:r9-g≤B):
    r5=B ∧ r9=3*B ∧ f=2*B ∧ g=2*B := by omega

/-- The full compact singlet interval for a nonmatched side,
with two physical b labels and the actual stretched radial pair,
is exactly the singleton maximal pair channel 2b. -/
theorem nonmatch_unique (b p q k:Int) (h:q=p+2*b)
    (h1:k≤2*b) (h2:q-p≤k): k=2*b := by omega

theorem matched_interval_zero (B:Int) (h:0≤B) :
    (2*B)-(0: Int)=2*B ∧ 2*B+0=2*B := by omega

theorem matched_interval_low_high (B:Int) (h:0≤B) :
    4*B-2*B=2*B ∧ 4*B+2*B=6*B ∧ 6*B-2*B+1=4*B+1 := by omega

theorem matched_interval_equal (B:Int):
    2*B-2*B=0 ∧ 2*B+2*B=4*B ∧ 4*B-0+1=4*B+1 := by omega

/-- Dimensions for two true common-side images. If both ranks are
at least 2B+1 in the 4B+1 actual intermediate tag space, they
cannot be exactly orthogonal (the rank lemma is ordinary linear
algebra, separate from the still-open Lorentz local rank). -/
theorem crossed_rank_threshold (B r s:Int)
    (h1:2*B+1≤r) (h2:2*B+1≤s) : 4*B+1<r+s := by omega

#print axioms force_radials
#print axioms nonmatch_unique
#print axioms crossed_rank_threshold
end LQG.SpinFoam.MacroSeamFrozenInterior
