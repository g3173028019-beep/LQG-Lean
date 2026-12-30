import LQG.Geometry.FluxSpectralComponents
/-! Exact nonasymptotic reconstruction of ALL partial-flux spectral
readouts, not just a first/second-moment fit. The inputs to the triangular
inverse are the determinant-weighted internal matching factorial moments.
The outputs equal actual magnetic matrix contractions of every explicitly
constructed eigencomponent, with a sum rule recovering the input norm. -/
namespace LQG.Geometry.FluxWeightRecovery
open Lean.Grind
open LQG.Geometry.CutSingletPolynomial LQG.Geometry.FluxSpectralComponents
open LQG.Geometry.FluxSpectralLevels LQG.Geometry.AllOrderFluxMoments
open LQG.Geometry.ObservableMarkedPaths LQG.Geometry.MarkedMagneticRead
open LQG.Geometry.LabeledMagneticFunctional LQG.Geometry.CoherentMatchingTensor
open LQG.Geometry.LabeledPauliEdges LQG.Geometry.MarkedBondHierarchy
open LQG.Geometry.SubsetFluxCasimir
variable {R A:Type} [Field R] [DecidableEq A]
attribute [local instance] Semiring.natCast Ring.intCast

def recover (m:Nat) : Nat→(Nat→R)→List (Nat×R)
  | 0,_=>[]
  | k+1,a=>
    let w:=(diagonal m k)⁻¹*a k
    (k,w)::recover m k (fun j=>a j-spectralPoly m (level k m) j*w)

theorem full_scale (n:Nat) (g:List A) (u:A→Spinor R) (a:R) (f:Wf A R) :
    fullRead n g u (fun z=>a*f z)=a*fullRead n g u f := by
  have h:=full_linear n g u a 0 f f
  have e:(fun s=>a*f s+0*f s)=fun s=>a*f s:=by funext s;grind
  rw [e] at h;grind
theorem full_zero (n:Nat) (g:List A) (u:A→Spinor R) : fullRead n g u (fun _=>0)=0 := by
  have h:=full_sub n g u (fun _=>0) (fun _=>0)
  have he:(fun _s:Config A=>(0:R)-0)=(fun _=>0):=by funext z;grind
  rw [he] at h;grind

theorem weights_are_readings (inj:Function.Injective (fun (n:Nat)=>(n:R))) (n:Nat) (g v:List A)
    (hd:v.Nodup) (u:A→Spinor R) (h:Nat) (hr:h≤v.length/2+1) (f:Wf A R)
    (hz:∀s,M h v f s=0) :
    (components v h f).map (fun c=>(c.1,fullRead n g u c.2))=
    recover v.length h (fun k=>fullRead n g u (M k v f)) := by
  induction h generalizing f with
  | zero => rfl
  | succ k ih =>
    have ht:=top_eigen k v hd f hz
    have htop:fullRead n g u (top v k f)=(diagonal v.length k)⁻¹ * fullRead n g u (M k v f) :=
      full_scale _ _ _ _ _
    have hh:=ih (by omega) (residual v k f) (residual_killed inj k v hd (by omega) f hz)
    have mapMom:(fun j=>fullRead n g u (M j v (residual v k f)))=
      fun j=>fullRead n g u (M j v f)-spectralPoly v.length (level k v.length) j*
        ((diagonal v.length k)⁻¹ * fullRead n g u (M k v f)) := by
      funext j
      have he:M j v (top v k f)=fun s=>spectralPoly v.length (level k v.length) j*top v k f s :=
        funext (eigenvalues_marked j v hd _ _ ht)
      unfold residual;rw [M_diff,full_sub,he,full_scale,htop]
    rw [mapMom] at hh;simp only [components,recover,List.map_cons,htop,hh]

def matchingMom (n:Nat) (v ext:List A) (u z:A→Spinor R) (j:Nat) : R :=
  if j≤n then (rise (n-j) j:R)*markMass (n-j) j v ext u z else 0

theorem all_inputs_genuine (n:Nat) (v ext:List A) (hd:(v++ext).Nodup)
    (hL:(v++ext).length=n+n) (u z:A→Spinor R) (j:Nat) :
    fullRead n (v++ext) u (M j v (waveOn (v++ext) z))=matchingMom n v ext u z j := by
  by_cases he:j≤n
  · have h:=measured_newton (n-j) j v ext hd u z
    simpa [matchingMom,he,Nat.sub_add_cancel he] using h
  · have hh:v.length<j+j := by simp only [List.length_append] at hL;omega
    have hz:M j v (waveOn (v++ext) z)=fun _=>0:=funext (exhausted _ _ hh _)
    rw [hz,full_zero];simp [matchingMom,he]

/-- Labels run from floor(m/2) down to zero; the corresponding total
partial spin is m/2-r. Divide the returned amplitudes by the full Haar
probability numerator to normalize a nonzero Hermitian packet. -/
theorem actual_spectrum (inj:Function.Injective (fun (n:Nat)=>(n:R))) (n:Nat) (v ext:List A)
    (hd:(v++ext).Nodup) (hL:(v++ext).length=n+n) (u z:A→Spinor R) :
    (components v (v.length/2+1) (waveOn (v++ext) z)).map
      (fun c=>(c.1,fullRead n (v++ext) u c.2))=
    recover v.length (v.length/2+1) (matchingMom n v ext u z) := by
  have hv:v.Nodup:=(List.nodup_append.mp hd).1
  rw [weights_are_readings inj _ _ _ hv _ _ (Nat.le_refl _) _ (exhausted _ _ (by omega) _)]
  rw [funext (all_inputs_genuine n v ext hd hL u z)]

theorem sum_rule (inj:Function.Injective (fun (n:Nat)=>(n:R))) (n:Nat) (v ext:List A)
    (hd:(v++ext).Nodup) (hL:(v++ext).length=n+n) (u z:A→Spinor R) :
    ((recover v.length (v.length/2+1) (matchingMom n v ext u z)).map Prod.snd).sum=
      raw n ((v++ext).map (fun p=>(u p,z p))) := by
  rw [←actual_spectrum inj n v ext hd hL u z,List.map_map]
  have hs:=(full_split inj v ((List.nodup_append.mp hd).1) (waveOn (v++ext) z)).1
  have hfun: (fun s=>((components v (v.length/2+1) (waveOn (v++ext) z)).map (fun p=>p.2 s)).sum)=
    waveOn (v++ext) z:=funext hs
  change ((components v _ _).map (fun p=>fullRead n (v++ext) u p.2)).sum=_
  rw [←full_many,hfun,read_pure _ _ hd]

#print axioms actual_spectrum
#print axioms sum_rule
end LQG.Geometry.FluxWeightRecovery
