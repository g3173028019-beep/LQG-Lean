
import LQG.Continuum.EPRLNativeMetricDifferential
import Mathlib.Analysis.Complex.RealDeriv

namespace LQG.Continuum.EPRLNativeHingeDerivative
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeMetricDifferential (native_wedge_derivative nativeWedgeBoost)
open LQG.Continuum.EPRLBulkGeometricPencil (ed)
open LQG.Continuum.EPRLFixedAreaComplement.MicroscopicStencil (actualRows D)
noncomputable section

structure Entry where
  flag : Flag
  i : Nat
  j : Nat
  k : Nat

def flagEntries (f : Flag) : List Entry :=
  ed.flatMap fun (i,j) =>
    (List.range 5).filterMap fun k =>
      if intervalMask f.vs[i]! f.vs[j]! = modeMasks[k]! then some ⟨f,i,j,k⟩
      else none

def entries (r : Nat×Nat) : List Entry := (faceFlags r.1 r.2).flatMap flagEntries

def entryTerm (r : Nat×Nat) (e : Entry) : Term :=
  ⟨e.k,e.flag.vs[e.i]!,clearedWedge (wedgeDataI r.1 r.2 e.flag)
    (baryI e.flag.order e.i) (baryI e.flag.order e.j)⟩

theorem flag_entries_map (r : Nat×Nat) (f : Flag) :
    (flagEntries f).map (entryTerm r) = wedgeTerms r.1 r.2 f := by
  unfold flagEntries wedgeTerms
  rw [List.map_flatMap]
  congr 1
  funext p
  rcases p with ⟨i,j⟩
  rw [List.map_filterMap]
  congr 1
  funext k
  split_ifs <;> simp [entryTerm]

theorem actual_entries_map (r : Nat×Nat) :
    (entries r).map (entryTerm r) =
      (faceFlags r.1 r.2).flatMap (wedgeTerms r.1 r.2) := by
  rw [entries,List.map_flatMap]
  simp_rw [flag_entries_map]

theorem entry_flag_mem (r : Nat×Nat) (e : Entry) (he : e∈entries r) :
    e.flag ∈ faceFlags r.1 r.2 := by
  obtain ⟨f,hf,he'⟩ := List.mem_flatMap.mp he
  obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp he'
  rcases p with ⟨i,j⟩
  obtain ⟨k,_,hk⟩ := List.mem_filterMap.mp hp
  split at hk
  · have hE : (⟨f,i,j,k⟩ : Entry)=e := Option.some.inj hk
    rw [←hE]
    exact hf
  · contradiction

def charWeight (a b c d : ℂ) (x : Nat→ℂ) (e : Entry) : ℂ :=
  let p := e.flag.vs[e.i]!
  a^p.a * b^p.b * c^p.c * d^p.d * x e.k

/-- The actual per-wedge normalized boost curve weighted by its native
edge Fourier character. Real and imaginary Bloch responses are obtained
by linear extension of the genuine real edge derivative. -/
def wedgeCurve (r : Nat×Nat) (a b c d : ℂ) (x : Nat→ℂ) (e : Entry) (t : ℝ) : ℂ :=
  charWeight a b c d x e * (nativeWedgeBoost r e.flag e.i e.j t:ℂ)

theorem wedge_curve_deriv (r : Nat×Nat) (hr : r∈actualRows)
    (a b c d : ℂ) (x : Nat→ℂ) (e : Entry) (he : e∈entries r) :
    HasDerivAt (wedgeCurve r a b c d x e)
      ((729/4096:ℂ)*termEval a b c d x (entryTerm r e)) 0 := by
  have h := (native_wedge_derivative r hr e.flag (entry_flag_mem r e he) e.i e.j).ofReal_comp
  have hs := h.const_mul (charWeight a b c d x e)
  apply hs.congr_deriv
  unfold charWeight termEval entryTerm
  push_cast
  ring

private theorem list_sum_derivative {I : Type*} (xs : List I)
    (f : I→ℝ→ℂ) (u : I→ℂ)
    (h : ∀ i∈xs,HasDerivAt (f i) (u i) 0) :
    HasDerivAt (fun t=> (xs.map fun i=>f i t).sum) (xs.map u).sum 0 := by
  induction xs with
  | nil => simpa using (hasDerivAt_const (0:ℝ) (0:ℂ))
  | cons i xs ih =>
    have hi := h i (by simp)
    have ht := ih (fun j hj=>h j (by simp [hj]))
    convert hi.add ht using 1 <;> simp [List.sum_cons]
    funext t
    rfl

theorem terms_eval_is_sum (a b c d : ℂ) (x : Nat→ℂ) (ts : List Term) :
    termsEval a b c d x ts = (ts.map (termEval a b c d x)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [termsEval,ih]

/-- Complete true normalized signed deficit of the native hinge, as a
finite sum of its physically attached original wedge curves. -/
def nativeHingeCurve (r : Nat×Nat) (a b c d : ℂ) (x : Nat→ℂ) (t : ℝ) : ℂ :=
    ((entries r).map fun e=>wedgeCurve r a b c d x e t).sum

/-- This derivative is the genuine reconstructed original area-source
stencil D_np, including its actual edge phase factors. -/
theorem true_native_hinge_derivative (r : Nat×Nat) (hr : r∈actualRows)
    (a b c d x0 x1 x2 x3 x4 : ℂ) :
    HasDerivAt (nativeHingeCurve r a b c d (rodVal x0 x1 x2 x3 x4))
      ((729/4096:ℂ)*D a b c d x0 x1 x2 x3 x4 r) 0 := by
  let x := rodVal x0 x1 x2 x3 x4
  have h := list_sum_derivative (entries r) (wedgeCurve r a b c d x)
    (fun e => (729/4096:ℂ)*termEval a b c d x (entryTerm r e))
    (wedge_curve_deriv r hr a b c d x)
  have he : ((entries r).map fun e =>
      (729/4096:ℂ)*termEval a b c d x (entryTerm r e)).sum =
      (729/4096:ℂ)*D a b c d x0 x1 x2 x3 x4 r := by
    rw [List.sum_map_mul_left]
    rw [←show List.map (termEval a b c d x) (List.map (entryTerm r) (entries r)) =
      List.map (fun e=>termEval a b c d x (entryTerm r e)) (entries r) from List.map_map]
    rw [actual_entries_map,←terms_eval_is_sum,reconstruction_evaluates r hr]
  rw [he] at h
  exact h

/-- Restore the genuine physical reference twice-area in the signed
face gradient, and the Immirzi phase coefficient of the EPRL action.
This is the geometric part of the original Hessian tangent response. -/
def physicalGeometricGradient (gamma : ℝ) (r : Nat×Nat) (a b c d : ℂ)
    (x : Nat→ℂ) (t : ℝ) : ℂ :=
  ((gamma*Real.sqrt ((hingeGramI r.1 r.2:ℝ)/324^2):ℝ):ℂ)*Complex.I*
    nativeHingeCurve r a b c d x t

theorem physical_geometric_gradient_derivative (gamma : ℝ) (r : Nat×Nat)
    (hr : r∈actualRows) (a b c d x0 x1 x2 x3 x4 : ℂ) :
    HasDerivAt
      (physicalGeometricGradient gamma r a b c d (rodVal x0 x1 x2 x3 x4))
      (((gamma*Real.sqrt ((hingeGramI r.1 r.2:ℝ)/324^2):ℝ):ℂ)*Complex.I*
        ((729/4096:ℂ)*D a b c d x0 x1 x2 x3 x4 r)) 0 :=
  (true_native_hinge_derivative r hr a b c d x0 x1 x2 x3 x4).const_mul _

#print axioms flag_entries_map
#print axioms wedge_curve_deriv
#print axioms true_native_hinge_derivative
#print axioms physical_geometric_gradient_derivative
end
end LQG.Continuum.EPRLNativeHingeDerivative
