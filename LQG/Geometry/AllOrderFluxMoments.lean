import LQG.Geometry.ObservableMarkedPaths
/-! Exact all-order Newton moments of any partial flux Casimir in the
coherent Gauss-projected packet. Each disjoint marked bond comes from
the physical magnetic operator and, only after that contraction, becomes
the corresponding determinant weight. The expression terminates at half
the number of selected slots. -/
namespace LQG.Geometry.AllOrderFluxMoments
open Lean.Grind
open LQG.Geometry.LabeledPauliEdges LQG.Geometry.CollectivePairShift
open LQG.Geometry.CutSingletPolynomial LQG.Geometry.MarkedMagneticRead
open LQG.Geometry.LabeledMagneticFunctional LQG.Geometry.ObservableMarkedPaths
open LQG.Geometry.CoherentMatchingTensor LQG.Geometry.SubsetFluxCasimir
open LQG.Geometry.MarkedBondHierarchy LQG.Geometry.TwoRayCoherentIntertwiner
variable {A R:Type} [DecidableEq A] [CommRing R]
attribute [local instance] Ring.intCast

def markMass (n k:Nat) (cut outer:List A) (u z:A→Spinor R) :=
  ((paths k cut).map (fun w=>bondProduct (markData u z w.1)*raw n (polars u z (w.2++outer)))).sum

/-- At 2N=2(n+k) total half-spins, divide by the unchanged norm H.
Let X count internal matching edges. The result is
  E_P[ ∏_{r<k}(L−r(m−r+1)) ] = (N+1)_(k) E_match[(X)_(k)],
where L=m(m+2)/4−J_S² and (.)_(k) is a falling factorial.
Distinct marks are ordered, never replaced by independent copies. -/
theorem measured_newton (n k:Nat) (cut outer:List A) (hd:(cut++outer).Nodup) (u z:A→Spinor R) :
    fullRead (n+k) (cut++outer) u (M k cut (waveOn (cut++outer) z))=
    (rise n k:R)*markMass n k cut outer u z := by
  let g:=cut++outer
  let f:=waveOn g z
  have hfun:M k cut f=fun s=>((paths k cut).map (fun w=>markedOp w.1 f s)).sum := funext (M_expansion k cut f)
  have hmap:(paths k cut).map (fun w=>fullRead (n+k) g u (markedOp w.1 f))=
      (paths k cut).map (fun w=>(rise n k:R)*(bondProduct (markData u z w.1)*raw n (polars u z (w.2++outer)))) := by
    apply List.map_congr_left;intro w hw
    have hi:=path_info k cut w hw
    have hp:g.Perm (labels w.1++(w.2++outer)) := by simpa [g,List.append_assoc] using hi.2.append_right outer
    change fullRead (n+k) g u (markedOp w.1 (waveOn g z))=_
    rw [full_marked _ _ hd _ _ hp]
    have hl:(markData u z w.1).length=k := by simp [markData,hi.1]
    have h:=arbitrary_disjoint n (markData u z w.1) (sites (polars u z (w.2++outer)))
    rw [hl] at h;unfold raw;grind
  change fullRead (n+k) g u (M k cut f)=_
  rw [hfun,full_many,hmap,sum_out_factor];rfl

/-- Physical spectral levels: in a field, a nonzero actual eigenwave
must occur at x=j(m−j+1) on L, 0≤j≤m/2. In terms of the partial spin
the Casimir eigenvalue is (m/2−j)(m/2−j+1). -/
theorem eig_at_level (nozero:∀a b:R,a*b=0→a=0∨b=0)
    (cut:List A) (hd:cut.Nodup) (f:Wf A R) (x:R) (hx:∀s,L cut f s=x*f s)
    (s:Config A) (hf:f s≠0) : ∃r≤cut.length/2,x=level r cut.length := by
  have h:=nozero _ _ (actual_spectral_support cut hd f x hx s)
  have hv:spectralPoly cut.length x (cut.length/2+1)=0 := h.resolve_right hf
  have ind (k:Nat) (hz:spectralPoly cut.length x k=0) : ∃r<k,x=level r cut.length := by
    induction k with
    | zero => simp [spectralPoly] at hz;grind
    | succ k ih =>
      rw [spectralPoly] at hz
      rcases nozero _ _ hz with a|b
      · exact ⟨k,Nat.lt_succ_self _,by grind⟩
      · obtain ⟨r,hr,he⟩:=ih b
        exact ⟨r,by omega,he⟩
  obtain ⟨r,hr,he⟩:=ind _ hv
  exact ⟨r,by omega,he⟩
#print axioms measured_newton
#print axioms eig_at_level
end LQG.Geometry.AllOrderFluxMoments
