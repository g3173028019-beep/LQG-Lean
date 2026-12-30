import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace LQG.Continuum.EPRLNativePlacementPrincipal
noncomputable section
set_option maxHeartbeats 800000
open scoped Matrix BigOperators

structure Rect where
  re : Rat
  im : Rat
  rad : Rat
def Rect.Contains (r:Rect) (z:ℂ) : Prop :=
    |z.re-(r.re:ℝ)|≤(r.rad:ℝ) ∧ |z.im-(r.im:ℝ)|≤(r.rad:ℝ)
def Rect.add (r s:Rect) : Rect := ⟨r.re+s.re,r.im+s.im,r.rad+s.rad⟩
def Rect.neg (r:Rect) : Rect := ⟨-r.re,-r.im,r.rad⟩
def Rect.sub (r s:Rect) : Rect := r.add s.neg
def Rect.mul (r s:Rect) : Rect := ⟨r.re*s.re-r.im*s.im,r.re*s.im+r.im*s.re,
    (|r.re|+|r.im|)*s.rad+(|s.re|+|s.im|)*r.rad+2*r.rad*s.rad⟩

theorem Rect.add_contains {r s:Rect} {z w:ℂ} (hz:r.Contains z) (hw:s.Contains w) :
    (r.add s).Contains (z+w) := by
  constructor
  · simp only [Rect.add,Complex.add_re,Rat.cast_add]
    rw [show z.re+w.re-((r.re:ℝ)+(s.re:ℝ))=(z.re-(r.re:ℝ))+(w.re-(s.re:ℝ)) by ring]
    exact (abs_add_le _ _).trans (add_le_add hz.1 hw.1)
  · simp only [Rect.add,Complex.add_im,Rat.cast_add]
    rw [show z.im+w.im-((r.im:ℝ)+(s.im:ℝ))=(z.im-(r.im:ℝ))+(w.im-(s.im:ℝ)) by ring]
    exact (abs_add_le _ _).trans (add_le_add hz.2 hw.2)
theorem Rect.neg_contains {r:Rect} {z:ℂ} (hz:r.Contains z) : r.neg.Contains (-z) := by
  constructor
  · simp only [Rect.neg,Complex.neg_re,Rat.cast_neg]
    rw [show -z.re-(-(r.re:ℝ))=-(z.re-(r.re:ℝ)) by ring,abs_neg]
    exact hz.1
  · simp only [Rect.neg,Complex.neg_im,Rat.cast_neg]
    rw [show -z.im-(-(r.im:ℝ))=-(z.im-(r.im:ℝ)) by ring,abs_neg]
    exact hz.2

theorem Rect.sub_contains {r s:Rect} {z w:ℂ} (hz:r.Contains z) (hw:s.Contains w) :
    (r.sub s).Contains (z-w) := by
  simpa only [Rect.sub,sub_eq_add_neg] using (Rect.add_contains hz (Rect.neg_contains hw))

theorem abs_product_error (x y a b r s:ℝ) (hx:|x-a|≤r) (hy:|y-b|≤s) :
    |x*y-a*b|≤|a| *s+|b| *r+r*s := by
  have hr:0≤r := (abs_nonneg _).trans hx
  have hs:0≤s := (abs_nonneg _).trans hy
  rw [show x*y-a*b=a*(y-b)+b*(x-a)+(x-a)*(y-b) by ring]
  calc
    _ ≤ |a*(y-b)+b*(x-a)|+|(x-a)*(y-b)| := abs_add_le _ _
    _ ≤ (|a*(y-b)|+|b*(x-a)|)+|(x-a)*(y-b)| := by
      exact add_le_add (abs_add_le (a*(y-b)) (b*(x-a))) le_rfl
    _ ≤ _ := by
      simp only [abs_mul]
      gcongr

theorem Rect.mul_contains {r s:Rect} {z w:ℂ} (hz:r.Contains z) (hw:s.Contains w) :
    (r.mul s).Contains (z*w) := by
  have hrr := abs_product_error z.re w.re (r.re:ℝ) (s.re:ℝ) (r.rad:ℝ) (s.rad:ℝ) hz.1 hw.1
  have hii := abs_product_error z.im w.im (r.im:ℝ) (s.im:ℝ) (r.rad:ℝ) (s.rad:ℝ) hz.2 hw.2
  have hri := abs_product_error z.re w.im (r.re:ℝ) (s.im:ℝ) (r.rad:ℝ) (s.rad:ℝ) hz.1 hw.2
  have hir := abs_product_error z.im w.re (r.im:ℝ) (s.re:ℝ) (r.rad:ℝ) (s.rad:ℝ) hz.2 hw.1
  constructor
  · simp only [Rect.mul,Complex.mul_re,Rat.cast_sub,Rat.cast_mul,Rat.cast_add,Rat.cast_abs,Rat.cast_ofNat]
    rw [show z.re*w.re-z.im*w.im-((r.re:ℝ)*(s.re:ℝ)-(r.im:ℝ)*(s.im:ℝ))=
      (z.re*w.re-(r.re:ℝ)*(s.re:ℝ))-(z.im*w.im-(r.im:ℝ)*(s.im:ℝ)) by ring]
    have h := abs_add_le (z.re*w.re-(r.re:ℝ)*(s.re:ℝ)) (-(z.im*w.im-(r.im:ℝ)*(s.im:ℝ)))
    rw [abs_neg,←sub_eq_add_neg] at h
    linarith
  · simp only [Rect.mul,Complex.mul_im,Rat.cast_sub,Rat.cast_mul,Rat.cast_add,Rat.cast_abs,Rat.cast_ofNat]
    rw [show z.re*w.im+z.im*w.re-((r.re:ℝ)*(s.im:ℝ)+(r.im:ℝ)*(s.re:ℝ))=
      (z.re*w.im-(r.re:ℝ)*(s.im:ℝ))+(z.im*w.re-(r.im:ℝ)*(s.re:ℝ)) by ring]
    have h := abs_add_le (z.re*w.im-(r.re:ℝ)*(s.im:ℝ)) (z.im*w.re-(r.im:ℝ)*(s.re:ℝ))
    linarith

def rectDet3 (R:Matrix (Fin 3) (Fin 3) Rect) : Rect :=
  let t0:=((R 0 0).mul (R 1 1)).mul (R 2 2)
  let t1:=((R 0 0).mul (R 1 2)).mul (R 2 1)
  let t2:=((R 0 1).mul (R 1 0)).mul (R 2 2)
  let t3:=((R 0 1).mul (R 1 2)).mul (R 2 0)
  let t4:=((R 0 2).mul (R 1 0)).mul (R 2 1)
  let t5:=((R 0 2).mul (R 1 1)).mul (R 2 0)
  ((((t0.sub t1).sub t2).add t3).add t4).sub t5

theorem rectDet3_contains (R:Matrix (Fin 3) (Fin 3) Rect)
    (A:Matrix (Fin 3) (Fin 3) ℂ) (h:∀ i j,(R i j).Contains (A i j)) :
    (rectDet3 R).Contains A.det := by
  dsimp only [rectDet3]
  rw [Matrix.det_fin_three]
  exact Rect.sub_contains
    (Rect.add_contains
      (Rect.add_contains
        (Rect.sub_contains
          (Rect.sub_contains
            (Rect.mul_contains (Rect.mul_contains (h 0 0) (h 1 1)) (h 2 2))
            (Rect.mul_contains (Rect.mul_contains (h 0 0) (h 1 2)) (h 2 1)))
          (Rect.mul_contains (Rect.mul_contains (h 0 1) (h 1 0)) (h 2 2)))
        (Rect.mul_contains (Rect.mul_contains (h 0 1) (h 1 2)) (h 2 0)))
      (Rect.mul_contains (Rect.mul_contains (h 0 2) (h 1 0)) (h 2 1)))
    (Rect.mul_contains (Rect.mul_contains (h 0 2) (h 1 1)) (h 2 0))

def rectTerm4 (R:Matrix (Fin 4) (Fin 4) Rect) (j:Fin 4) : Rect :=
  (R 0 j).mul (rectDet3 (R.submatrix Fin.succ j.succAbove))
def rectDet4 (R:Matrix (Fin 4) (Fin 4) Rect) : Rect :=
  (((rectTerm4 R 0).sub (rectTerm4 R 1)).add (rectTerm4 R 2)).sub (rectTerm4 R 3)
theorem rectDet4_contains (R:Matrix (Fin 4) (Fin 4) Rect)
    (A:Matrix (Fin 4) (Fin 4) ℂ) (h:∀ i j,(R i j).Contains (A i j)) :
    (rectDet4 R).Contains A.det := by
  have ht (j:Fin 4) : (rectTerm4 R j).Contains (A 0 j*(A.submatrix Fin.succ j.succAbove).det) :=
    Rect.mul_contains (h 0 j) (rectDet3_contains _ _ (fun i k=>h i.succ (j.succAbove k)))
  have h4:=Rect.sub_contains (Rect.add_contains (Rect.sub_contains (ht 0) (ht 1)) (ht 2)) (ht 3)
  have he : A.det=A 0 0*(A.submatrix Fin.succ (0:Fin 4).succAbove).det-
      A 0 1*(A.submatrix Fin.succ (1:Fin 4).succAbove).det+
      A 0 2*(A.submatrix Fin.succ (2:Fin 4).succAbove).det-
      A 0 3*(A.submatrix Fin.succ (3:Fin 4).succAbove).det := by
    rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
    norm_num
    ring
  rw [he]
  exact h4

/-- Exact already archived dyadic directed entry bounds from the
optical/normal and actual geometric Regge principal runs. -/
def optRe (i j:Fin 4) : Rat :=
  (!![7777047081142570016929349965237474800107769882888268072428425960413748602077332512,-56787071377069081998853646062882247913009829349943862254466176219568335229050268,260617163382245474019504459080009959518504947256627954420450497394303540161900766,596223422225446943965584606122670062588711793591318617537307889098756252466459335;
    -56787071377069081998853646062882247913009829349943862254466176219568335229050268,-7258927901602092157050339816816721104574672993043510819496929620303031062431162,22441143858139053151755133866362979630377219454980247437591898767053699129727068,-13287937422796028392164879024544674568276377601880942269561114199212798938795969;
    260617163382245474019504459080009959518504947256627954420450497394303540161900766,22441143858139053151755133866362979630377219454980247437591898767053699129727068,-65574142483226544773301884968433097704446434984822592500912526227618492623535724,30283302164765297967147467173793894485342223749812214833310158980930401578694536;
    596223422225446943965584606122670062588711793591318617537307889098756252466459335,-13287937422796028392164879024544674568276377601880942269561114199212798938795969,30283302164765297967147467173793894485342223749812214833310158980930401578694536,63635603697015968288668025933704858094785433015086907943179527714951520331386304] : Matrix (Fin 4) (Fin 4) Rat) i j / 2^256

def optIm (i j:Fin 4) : Rat :=
  (!![3051371949568570150862152712971122008817135800852857971229807574056707468501110572,91614767580992787934068708865214132485030550928881720557565359005205251373453696,-694877822988290610594212255582097684763084329600268865860763053975068553480044861,386876654335414489135525521256751304589588503729715581082944903096020912115391548;
    91614767580992787934068708865214132485030550928881720557565359005205251373453696,-72633672843338875158935758022267864709874398420170487033830323948164652372385384,4366459830543739480939790378520484996799467711065196491918590439796054242284474,27365494345671610233738547173477842464341221655327837559432118930907572942534003;
    -694877822988290610594212255582097684763084329600268865860763053975068553480044861,4366459830543739480939790378520484996799467711065196491918590439796054242284474,-115048050765305975548925970073342607547641485013713902310467862949880389782068104,-5956978498275074505961325630951241847269230109962545589742800759153328444317568;
    386876654335414489135525521256751304589588503729715581082944903096020912115391548,27365494345671610233738547173477842464341221655327837559432118930907572942534003,-5956978498275074505961325630951241847269230109962545589742800759153328444317568,-16720135180000915911984575685331867457792656669365096621719419219941341072419038] : Matrix (Fin 4) (Fin 4) Rat) i j / 2^256

def optRad (i j:Fin 4) : Rat :=
  (!![449949274515801813628492965159249006851742375118442131,1090994917138827875993865242645178376453905742779243289,519572790655415604294682660414429446265258477689529340,328822187174743525313033295376464340389685540037935871;
    1090994917138827875993865242645178376453905742779243289,178453685526793377053879768473065671137747532223543671,108534129829195743867449611600274474763639687692715707,55981269432584360172408000921634392393642147680628526;
    519572790655415604294682660414429446265258477689529340,108534129829195743867449611600274474763639687692715707,62677592709425197767173959654039624348151377588657151,33736643986007619734101158563030652760127067484085819;
    328822187174743525313033295376464340389685540037935871,55981269432584360172408000921634392393642147680628526,33736643986007619734101158563030652760127067484085819,17532457154627248717922977915229986484944037170723573] : Matrix (Fin 4) (Fin 4) Rat) i j / 2^256

def reggeMid (i j:Fin 4) : Rat :=
  (!![-2097781757311429001516457164436079228921505176758841298914989848,-3787127653763140867532677038381665103589414108454298708396798,-70083879778651612682305296588190930376308750623298212675625040,-132945795194313049756757581149700545903912106900234185257816348;
    -3787127653763140867532677038381665103589414108527533512723664,256993491766085231472284679112563938261381934862251939016496,-275571334544356453024498029409857716930879424139271720933722,-399423619732831263372587031391816241394196019262428788632066;
    -70083879778651612682305296588190930376308750623136496938723308,-275571334544356453024498029409857716930879424136921173950106,-8914268226440474474803705917651464798247211933580978047883844,-2885758244891463081110473746179633619995276666125372758072864;
    -132945795194313049756757581149700545903912106900309022618167276,-399423619732831263372587031391816241394196019274986760833382,-2885758244891463081110473746179633619995276666349176066254294,-15181193856977299878417009417938566136091031646369607089029002] : Matrix (Fin 4) (Fin 4) Rat) i j / 2^192

def reggeRad (i j:Fin 4) : Rat :=
  (!![1853639859429935820,807873047738604532,834570900764375500,822356426163057914;
    72349426005230944930,33582965483707348842,36086647344946979376,35763134136556930842;
    59192536588723541712,28242526357422023182,29052697326010660102,29690848152841737566;
    49144095072003992242,23783365209861538014,24699410222576579990,24258362535551732282] : Matrix (Fin 4) (Fin 4) Rat) i j / 2^192

def gamma : Rat := 137/500
def opticalRect (i j:Fin 4) : Rect := ⟨optRe i j,optIm i j,optRad i j⟩
def geometricRect (i j:Fin 4) : Rect := ⟨0,gamma*reggeMid i j,gamma*reggeRad i j⟩
def principalRect : Matrix (Fin 4) (Fin 4) Rect :=
  fun i j=>(opticalRect i j).add (geometricRect i j)

/-- Actual determinant certificate restored through its complete
rectangle arithmetic, independent of the coarse six-digit display. -/
theorem principal_rectangle_margin :
    (rectDet4 principalRect).rad < (rectDet4 principalRect).re := by decide +kernel

def actualPrincipal (optical:Matrix (Fin 4) (Fin 4) ℂ)
    (regge:Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
    fun i j=>optical i j+Complex.I*((gamma:Rat):ℂ)*(regge i j:ℂ)

theorem actual_principal_contains
    (optical:Matrix (Fin 4) (Fin 4) ℂ) (regge:Matrix (Fin 4) (Fin 4) ℝ)
    (hOpt:∀ i j,(opticalRect i j).Contains (optical i j))
    (hReg:∀ i j,|regge i j-(reggeMid i j:ℝ)|≤(reggeRad i j:ℝ)) :
    ∀ i j,(principalRect i j).Contains (actualPrincipal optical regge i j) := by
  intro i j
  unfold principalRect actualPrincipal
  apply Rect.add_contains (hOpt i j)
  have hg : 0<(gamma:ℝ) := by norm_num [gamma]
  constructor
  · simp [geometricRect,Complex.mul_re,Complex.mul_im]
    exact mul_nonneg hg.le ((abs_nonneg _).trans (hReg i j))
  · simp [geometricRect,Complex.mul_re,Complex.mul_im]
    rw [show (gamma:ℝ)*regge i j-(gamma:ℝ)*(reggeMid i j:ℝ)=
        (gamma:ℝ)*(regge i j-(reggeMid i j:ℝ)) by ring,abs_mul,abs_of_pos hg]
    exact mul_le_mul_of_nonneg_left (hReg i j) hg.le

/-- Noncharacteristic actual complex placement principal from the
recorded two physical directed enclosures. This is the real analytic
matrix theorem missing from the old rational display check. -/
theorem actual_native_principal_nonzero
    (optical:Matrix (Fin 4) (Fin 4) ℂ) (regge:Matrix (Fin 4) (Fin 4) ℝ)
    (hOpt:∀ i j,(opticalRect i j).Contains (optical i j))
    (hReg:∀ i j,|regge i j-(reggeMid i j:ℝ)|≤(reggeRad i j:ℝ)) :
    (actualPrincipal optical regge).det≠0 := by
  have h:=rectDet4_contains principalRect (actualPrincipal optical regge)
      (actual_principal_contains optical regge hOpt hReg)
  have hm : ((rectDet4 principalRect).rad:ℝ)<((rectDet4 principalRect).re:ℝ) := by
    exact_mod_cast principal_rectangle_margin
  intro hzero
  rw [hzero] at h
  have hr := h.1
  simp only [Complex.zero_re,zero_sub,abs_neg] at hr
  exact (not_lt_of_ge ((le_abs_self _).trans hr)) hm

theorem actual_time_acceleration_unique
    (optical:Matrix (Fin 4) (Fin 4) ℂ) (regge:Matrix (Fin 4) (Fin 4) ℝ)
    (hOpt:∀ i j,(opticalRect i j).Contains (optical i j))
    (hReg:∀ i j,|regge i j-(reggeMid i j:ℝ)|≤(reggeRad i j:ℝ)) (source:Fin 4→ℂ) :
    ∃! u : Fin 4→ℂ, actualPrincipal optical regge *ᵥ u + source=0 := by
  let A:=actualPrincipal optical regge
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr
    (isUnit_iff_ne_zero.mpr (actual_native_principal_nonzero optical regge hOpt hReg))
  obtain ⟨u,hu'⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hu) (-source)
  refine ⟨u,?_ ,?_⟩
  · change A *ᵥ u+source=0
    rw [hu',neg_add_cancel]
  · intro v hv
    apply Matrix.mulVec_injective_iff_isUnit.mpr hu
    change A *ᵥ v=A *ᵥ u
    rw [hu']
    exact eq_neg_of_add_eq_zero_left hv

#print axioms principal_rectangle_margin
#print axioms actual_native_principal_nonzero
#print axioms actual_time_acceleration_unique
end
end LQG.Continuum.EPRLNativePlacementPrincipal
