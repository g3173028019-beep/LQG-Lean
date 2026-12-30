import LQG.Geometry.TwoBundleMatchingCounts
/-! Exact Newton moments of a cut taking r sites from the first coherent
bundle and s from the second in the unique spin-N/2 dipole singlet.
The stronger mixed bra/ket identity is checked, so accidental cancellation
or division by a zero overlap is not used. -/
namespace LQG.Geometry.TwoBundleFluxMoments
open Lean.Grind
open LQG.Geometry.TwoBundleMatchingCounts LQG.Geometry.TwoRayCoherentIntertwiner
open LQG.Geometry.AllHalfProjectorCoefficients LQG.Geometry.CoherentMatchingTensor
open LQG.Geometry.LabeledMagneticFunctional LQG.Geometry.CutSingletPolynomial
open LQG.Geometry.AllOrderFluxMoments LQG.Geometry.ObservableMarkedPaths
open LQG.Geometry.MarkedBondHierarchy LQG.Geometry.MarkedMagneticRead
open LQG.Geometry.SubsetFluxCasimir
variable {A R:Type} [DecidableEq A] [CommRing R]
attribute [local instance] Ring.intCast Semiring.natCast

def wgt (u z:Bool→Spinor R) := bracket (u false) (u true)*bracket (z false) (z true)
theorem two_raw (N:Nat) (t:List A) (tag:A→Bool) (u z:Bool→Spinor R)
    (hl:t.length=N+N) (hc:cnt tag t true=N) :
    raw N (polars (u∘tag) (z∘tag) t)=(fac N:R)*(wgt u z)^N := by
  have h:=arbitrary_two_ray N (t.map tag) u z
  unfold cnt at hc
  simpa [hl,hc,wgt,raw,sites,polars,List.map_map,Function.comp_def] using h

theorem bond_gate (tag:A→Bool) (u z:Bool→Spinor R) (p q:A) :
    bondW (u (tag p),z (tag p)) (u (tag q),z (tag q))=(gate tag p q:R)*wgt u z := by
  cases e:tag p <;> cases e':tag q <;> simp [gate,bondW,wgt,e,e',bracket] <;> grind

theorem marked_w (tag:A→Bool) (u z:Bool→Spinor R) (M:List (A×A)) :
    bondProduct (markData (u∘tag) (z∘tag) M)=(mask tag M:R)*(wgt u z)^M.length := by
  induction M with
  | nil => simp [markData,mask,bondProduct];grind
  | cons p M ih =>
    rcases p with ⟨a,b⟩
    change bondW _ _*bondProduct (markData (u∘tag) (z∘tag) M)=_
    rw [ih];simp only [Function.comp_def,bond_gate,mask,List.length_cons,Semiring.pow_succ];grind

theorem marked_counts (tag:A→Bool) (M:List (A×A)) (h:mask tag M≠0) :
    cnt tag (labels M) true=M.length ∧ (labels M).length=M.length+M.length := by
  induction M with
  | nil => simp [cnt,labels]
  | cons p M ih =>
    have hm:mask tag M≠0:=by intro hz;apply h;simp [mask,hz]
    have hd:tag p.1≠tag p.2:=by intro eq;apply h;simp [mask,gate,eq]
    have ht:=ih hm
    cases e:tag p.1 <;> cases e':tag p.2 <;> simp [cnt,labels,e,e'] at * <;> omega

theorem mass_closed (n k:Nat) (tag:A→Bool) (v ext:List A) (hl:(v++ext).length=(n+k)+(n+k))
    (hc:cnt tag (v++ext) true=n+k) (u z:Bool→Spinor R) :
    markMass n k v ext (u∘tag) (z∘tag)=
    (fac n:R)*(wgt u z)^(n+k)*((fall (cnt tag v true) k*fall (cnt tag v false) k:Int):R) := by
  let a:=(fac n:R)*(wgt u z)^(n+k)
  have hmap:(paths k v).map (fun w=>bondProduct (markData (u∘tag) (z∘tag) w.1)*
      raw n (polars (u∘tag) (z∘tag) (w.2++ext)))=
      (paths k v).map (fun w=>a*(mask tag w.1:R)) := by
    apply List.map_congr_left
    intro w hw
    have hi:=path_info k v w hw
    rw [marked_w,hi.1]
    by_cases hz:mask tag w.1=0
    · simp [hz];grind
    · have hct:=marked_counts tag w.1 hz
      have hperm: (v++ext).Perm (labels w.1++(w.2++ext)):=by simpa [List.append_assoc] using hi.2.append_right ext
      have h0:=hperm.length_eq;have h1:=(hperm.map tag).count_eq true
      have hr:(w.2++ext).length=n+n := by simp only [List.length_append] at h0 hl ⊢;omega
      have ht:cnt tag (w.2++ext) true=n := by
        unfold cnt at hc hct ⊢;simp only [List.map_append,List.count_append] at h1 hc ⊢
        omega
      rw [two_raw n _ tag u z hr ht];simp only [a,Semiring.pow_add];grind
  unfold markMass
  rw [hmap,sum_out_factor]
  have hi:=sum_int_cast (R:=R) ((paths k v).map (fun w=>mask tag w.1))
  rw [List.map_map,ordered_count] at hi
  dsimp only [Function.comp_def] at hi
  rw [hi]

/-- H=raw unmarked: (N+1-k) times the kth projected Newton moment
equals (N+1) (r)_k (s)_k H. Handles arbitrary actual spinor directions
with nonzero bracket; the displayed polynomial identity needs no
nonvanishing assumption. -/
theorem cut_hypergeom (n k:Nat) (tag:A→Bool) (v ext:List A) (hd:(v++ext).Nodup)
    (hl:(v++ext).length=(n+k)+(n+k)) (hc:cnt tag (v++ext) true=n+k) (u z:Bool→Spinor R) :
    ((n+1:Int):R)*fullRead (n+k) (v++ext) (u∘tag) (M k v (waveOn (v++ext) (z∘tag)))=
    (((n+k:Nat)+1:Int):R)*((fall (cnt tag v true) k*fall (cnt tag v false) k:Int):R)*
      raw (n+k) (polars (u∘tag) (z∘tag) (v++ext)) := by
  rw [measured_newton n k v ext hd,mass_closed n k tag v ext hl hc,two_raw (n+k) _ tag u z hl hc]
  have hz:=rise_factorial n k
  rw [fac,fac] at hz
  have hh:=congrArg (fun (x:Int)=>(x:R)) hz;grind

#print axioms mass_closed
#print axioms cut_hypergeom
end LQG.Geometry.TwoBundleFluxMoments
