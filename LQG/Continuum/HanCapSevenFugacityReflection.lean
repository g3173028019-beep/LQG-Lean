import LQG.Continuum.HanStaggeredCenterCore
import LQG.Continuum.HanIntegratedFugacityPolynomial
import LQG.Continuum.SecondCapCenter
import LQG.Continuum.HanWilsonSourceSheets
import LQG.Continuum.HanEvenSpatialChecker
/-! Second cutoff: the unnormalized interacting signed box is invariant
under fugacity reflection when three spatial periods are even. With a
Wilson insertion the sign is its centre intersection. This is a finite
analytic-continuation identity of the unnormalized raw amplitude, not
a choice of a physical negative fugacity, nor an assumption of positivity.
No division by the normalization, which vanishes at λ=−1/4, occurs. -/
noncomputable section
open MeasureTheory Finset
open scoped NNReal
namespace LQG.Continuum.HanCapSeven
open CubeStar HanPolar HanBulk HanReflect HanFace CasimirSeven
theorem raw_seven (l:ℝ)(z:Fin 7→ℂ):
 rawObservation 7 l z=(4*(l:ℂ))*z 0+(4*(l:ℂ))^2*(z 0)^2:=by
 have h:lone 1≠lone 2:=by intro e;have c:=congrFun e 0;norm_num [lone] at c
 simp only [rawObservation,actual_states,Finset.sum_insert
   (show lone 1∉({lone 2}:Finset (Occupation 7)) by simpa using h),
   Finset.sum_singleton,lone_weight,lone_read]
 norm_num
variable {V:Type*}[Fintype V][AddCommGroup V]
def bitsOf (χ:Fin 3→V→+ZMod 2)(v:V):HanStaggered.Bits:=
 ⟨decide (χ 0 v=1),decide (χ 1 v=1),decide (χ 2 v=1)⟩
def stagger (χ:Fin 3→V→+ZMod 2)(e:V×Axis):Bool:=HanStaggered.tag (bitsOf χ e.1) e.2
def Detects (δ:Axis→V)(χ:Fin 3→V→+ZMod 2):Prop:=
 ∀k:Fin 3,∀i:Axis,χ k (δ i)=if i=k.castSucc then 1 else 0
private theorem inc_bit (z:ZMod 2):decide (z+1=1)= !(decide (z=1)):=by fin_cases z <;> decide
private theorem next_bits (δ:Axis→V)(χ:Fin 3→V→+ZMod 2)(h:Detects δ χ)(v:V)(i:Axis):
 bitsOf χ (v+δ i)=HanStaggered.plus i (bitsOf χ v):=by
 fin_cases i <;> simp [bitsOf,HanStaggered.plus,map_add,h,inc_bit]
private theorem toNat_eq (b:Bool):bitN b=b.toNat:=by cases b <;> rfl
theorem all_negative (δ:Axis→V)(χ:Fin 3→V→+ZMod 2)(h:Detects δ χ)(v:V)(d:Plane):
 Odd (hits δ (stagger χ) v d):=by
 have e:hits δ (stagger χ) v d=HanStaggered.hit (bitsOf χ v) (firstAxis d) (secondAxis d):=by
   simp [hits,edgeOf,stagger,HanStaggered.hit,toNat_eq,next_bits δ χ h]
 rw [e,Nat.odd_iff];exact of_decide_eq_true (HanStaggered.odd_square (bitsOf χ v) _ _ (axes_differ d))

/-- The three spatial clocks are genuine homomorphisms on the
periodic mesh; no temporal evenness or centre-flatness assumption. -/
def spatialChars {l:ℕ}(even:2∣l+1){T:Type*}[AddCommGroup T](k:Fin 3):
 RectFlux.Space l×T→+ZMod 2:=(RectFlux.spatialCounter even k).comp (AddMonoidHom.fst _ _)
theorem real_mesh_detects {l:ℕ}(he:2∣l+1){T:Type*}[AddCommGroup T]
 [Fintype T](e:T):Detects (directions (@RectFlux.spatialGenerator l) e) (spatialChars he):=by
 intro k i;refine Fin.lastCases ?_ (fun j=>?_) i
 · change (RectFlux.spatialCounter he k) 0=if Fin.last 3=k.castSucc then 1 else 0
   rw [map_zero,if_neg (by intro h;have v:=congrArg Fin.val h;simp at v;omega)]
 · simp [directions,spatialChars,RectFlux.counter_generator]

def flipBoth (q:V×Axis→Bool):Both V≃ᵐBoth V:=
 (MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.mulLeft (fun e=>centerTag (q e)))
theorem flip_preserves (q:V×Axis→Bool)(c:ℝ≥0):
 MeasurePreserving (flipBoth q) (changedPolar V c) (changedPolar V c):=
 (MeasurePreserving.id _).prod (link_left _)
theorem reflection_density (δ:Axis→V)(q:V×Axis→Bool)(hq:∀v d,Odd (hits δ q v d))(l g:ℝ)(p:Both V):
 rawModel δ 7 l g (flipBoth q p)=rawModel δ 7 (-l) g p:=by
 rcases p with ⟨Y,U⟩
 change (∏v:V,∏d:Plane,rawObservation 7 l (fun i=>readSpin δ v d (i.val+1) g (fieldOf Y) (tagged q U)))=_
 unfold rawModel
 apply prod_congr rfl;intro v _;apply prod_congr rfl;intro d _
 simp only [raw_seven,Fin.val_zero,zero_add,charged_read,one_mul,(hq v d).neg_one_pow,Complex.ofReal_neg]
 ring
/-- All seven independent H³ frames at each site remain integrated. -/
theorem raw_even (δ:Axis→V)(q:V×Axis→Bool)(hq:∀v d,Odd (hits δ q v d))(l g:ℝ)(c:ℝ≥0):
 rawBox δ 7 (-l) g c=rawBox δ 7 l g c:=by
 unfold rawBox;congr 1
 calc (∫p,rawModel δ 7 (-l) g p ∂changedPolar V c)=
      (∫p,rawModel δ 7 l g (flipBoth q p) ∂changedPolar V c):=by
        apply integral_congr_ae;exact Filter.Eventually.of_forall (fun p=>(reflection_density δ q hq l g p).symm)
   _= _ :=(flip_preserves q c).integral_comp' (rawModel δ 7 l g)
theorem box_even {n:ℕ}(he:2∣n+1){T:Type*}[AddCommGroup T][Fintype T](e:T)(l g:ℝ)(c:ℝ≥0):
 rawBox (directions (@RectFlux.spatialGenerator n) e) 7 (-l) g c=
 rawBox (directions (@RectFlux.spatialGenerator n) e) 7 l g c:=
 raw_even _ _ (all_negative _ _ (real_mesh_detects he e)) l g c
def rawSource (δ:Axis→V)(P:List (SourceEdge V))(j:ℕ)(l g:ℝ)(c:ℝ≥0):ℂ:=
 ∫p,sourceChar P j p.2*rawModel δ 7 l g p ∂changedPolar V c
theorem source_reflection (δ:Axis→V)(q:V×Axis→Bool)(hq:∀v d,Odd (hits δ q v d))
 (P:List (SourceEdge V))(j:ℕ)(l g:ℝ)(c:ℝ≥0):
 rawSource δ P j l g c=(-1:ℂ)^(j*crossings P q)*rawSource δ P j (-l) g c:=by
 let F:=fun p:Both V=>sourceChar P j p.2*rawModel δ 7 l g p
 have E(p:Both V):F (flipBoth q p)=(-1:ℂ)^(j*crossings P q)*(sourceChar P j p.2*rawModel δ 7 (-l) g p):=by
  dsimp only [F];rw [reflection_density δ q hq]
  change sourceChar P j (tagged q p.2)*_=_
  rw [source_phase];ring
 unfold rawSource
 calc (∫p,F p ∂changedPolar V c)=(∫p,F (flipBoth q p) ∂changedPolar V c):=((flip_preserves q c).integral_comp' F).symm
   _= _ :=by simp_rw [E];rw [integral_const_mul]
theorem unit_zero : faceUnit (-1/4:ℝ) 7=0:=by
 rw [faceUnit,CasimirSeven.actual_face];norm_num [HanFace.strand,Chebyshev.U_one]
#print axioms box_even
#print axioms source_reflection
end LQG.Continuum.HanCapSeven
