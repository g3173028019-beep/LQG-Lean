import LQG.Continuum.HanCapSevenFugacityReflection
import LQG.Continuum.HanWilsonPerimeterGate
/-! The second real Han cutoff has a nonempty one-strand term at every
face. Extract that common term before doing an electric-centre test.
The fluctuating Z₂ surface consists of the *doubled* faces, not the
set of faces carrying the background fundamental strand. -/
noncomputable section
open Finset MeasureTheory
open scoped NNReal
namespace LQG.Continuum.HanCapSeven
open CubeStar HanPolar HanBulk
variable {V:Type*}[Fintype V][AddCommGroup V]
abbrev FaceIx (V:Type*):=V×Plane
def fRead (δ:Axis→V)(g:ℝ)(p:Both V)(i:FaceIx V):ℂ:=
 readSpin δ i.1 i.2 1 g (fieldOf p.1) p.2
def onePerFace (δ:Axis→V)(g:ℝ)(p:Both V):ℂ:=∏i:FaceIx V,fRead δ g p i
def term (δ:Axis→V)(S:Finset (FaceIx V))(g:ℝ)(p:Both V):ℂ:=
 onePerFace δ g p * ∏i∈S,fRead δ g p i
theorem physical_expansion (δ:Axis→V)(l g:ℝ)(p:Both V):
 rawModel δ 7 l g p=∑S∈(univ:Finset (FaceIx V)).powerset,
    (4*(l:ℂ))^(Fintype.card (FaceIx V)+S.card)*term δ S g p:=by
 classical
 let a:=4*(l:ℂ);let z:=fRead δ g p
 have ff(i:FaceIx V):a*z i+(a*z i)^2=(a*z i)*(1+a*z i):=by ring
 calc rawModel δ 7 l g p=∏i:FaceIx V,(a*z i+(a*z i)^2):=by
        rw [Fintype.prod_prod_type];unfold rawModel
        apply prod_congr rfl;intro v _;apply prod_congr rfl;intro d _
        rw [raw_seven];dsimp only [z,a,fRead];norm_num;ring
      _ = (∏i:FaceIx V,a*z i)*(∏i:FaceIx V,1+a*z i):=by simp only [ff,prod_mul_distrib]
      _ = _ :=by
        rw [Finset.prod_one_add,Finset.mul_sum];apply sum_congr rfl;intro S _
        simp only [Finset.prod_mul_distrib,Finset.prod_const,card_univ,term,onePerFace,pow_add]
        dsimp only [a,z];ring
theorem all_links_neutral (δ:Axis→V)(q:V×Axis→Bool)(g:ℝ)(p:Both V):
 onePerFace δ g (flipBoth q p)=onePerFace δ g p:=by
 have pEven: (-1:ℂ)^(∑i:FaceIx V,hits δ q i.1 i.2)=1:=by
   rw [Fintype.sum_prod_type,six_valences,pow_mul];norm_num
 change (∏i:FaceIx V,readSpin δ i.1 i.2 1 g (fieldOf p.1) (tagged q p.2))=_
 simp only [charged_read,one_mul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,pEven];rfl
def insertions (δ:Axis→V)(q:V×Axis→Bool)(S:Finset (FaceIx V)):ℕ:=
 ∑i∈S,hits δ q i.1 i.2
theorem doubled_only (δ:Axis→V)(q:V×Axis→Bool)(S:Finset (FaceIx V))(g:ℝ)(p:Both V):
 term δ S g (flipBoth q p)=(-1:ℂ)^(insertions δ q S)*term δ S g p:=by
 unfold term;rw [all_links_neutral]
 have T(i:FaceIx V):fRead δ g (flipBoth q p) i=(-1:ℂ)^hits δ q i.1 i.2*fRead δ g p i:=by
  change readSpin δ i.1 i.2 1 g (fieldOf p.1) (tagged q p.2)=_
  simpa using charged_read δ q i.1 i.2 1 g (fieldOf p.1) p.2
 simp only [T,prod_mul_distrib,prod_pow_eq_pow_sum,insertions];ring
def coeff (δ:Axis→V)(P:List (SourceEdge V))(j:ℕ)(S:Finset (FaceIx V))(g:ℝ)(c:ℝ≥0):ℂ:=
 ∫p,sourceChar P j p.2*term δ S g p ∂changedPolar V c
theorem coeff_ward (δ:Axis→V)(P:List (SourceEdge V))(j:ℕ)(S:Finset (FaceIx V))(g:ℝ)(c:ℝ≥0)
 (q:V×Axis→Bool)(bad:Odd (j*crossings P q+insertions δ q S)):coeff δ P j S g c=0:=by
 let f:=fun p:Both V=>sourceChar P j p.2*term δ S g p
 have anti(p:Both V):f (flipBoth q p)= -f p:=by
  change sourceChar P j (tagged q p.2)*term δ S g (flipBoth q p)=_
  rw [source_phase,doubled_only,mul_mul_mul_comm,←pow_add,bad.neg_one_pow,neg_one_mul]
 have E:(∫p,f p ∂changedPolar V c)= -(∫p,f p ∂changedPolar V c):=by
  rw [←integral_neg];exact ((flip_preserves q c).integral_comp' f).symm.trans
   (integral_congr_ae (Filter.Eventually.of_forall anti))
 change (∫p,f p ∂changedPolar V c)=0;linear_combination E/2
#print axioms physical_expansion
#print axioms coeff_ward
end LQG.Continuum.HanCapSeven
