import Std

/- Finite link incidence and the all-depth stability/Gauss induction.
   Errors here are integer error budgets in common units. The actual
   SO(3) estimates, the EPRL Fourier bounds and the interval holonomy
   witnesses live in the analytic and computational companions. -/
namespace LQG.SpinFoam.CurvedBoundaryTransportFront
def nodes : List Nat := (List.range 14).map (·+1)
def inc (i j : Nat) : Bool := decide (i < j) && (i &&& j == i)
def es : List (Nat × Nat) := nodes.flatMap (fun i => (nodes.filter (inc i)).map (fun j => (i,j)))
def fs : List (Nat × Nat × Nat) := es.flatMap (fun p =>
  (nodes.filter (inc p.2)).map (fun k => (p.1,p.2,k)))
def faceHas (e : Nat × Nat) (f : Nat × Nat × Nat) : Bool :=
  (e == (f.1,f.2.1)) || (e == (f.1,f.2.2)) || (e == (f.2.1,f.2.2))
def degree (v : Nat) : Nat := (es.filter (fun e => e.1==v || e.2==v)).length
theorem realFaceLattice :
    es.length=36 ∧ fs.length=24 ∧
    es.all (fun e => (fs.filter (faceHas e)).length==2)=true ∧
    nodes.all (fun v => degree v==4 || degree v==6)=true := by decide

theorem stripBound {X E : Type} (la lb : E → X)
    (n gate tol threshold : Nat) (err : Nat → Nat)
    (r : Nat → X → Nat) (m : Nat → E → Nat)
    (base : err 0=0)
    (quiet : ∀ s, s≤n → err s≤s*tol → ∀ x, r s x≤gate)
    (gauss : ∀ s, s<n → ∀ e, m s e≤m (s+1) e+r s (la e)+r s (lb e))
    (rectangle : ∀ s, s<n → (∀ e, threshold≤m (s+1) e) → err (s+1)≤err s+tol)
    (large : ∀ e, threshold+n*(gate+gate)≤m 0 e) :
    err n≤n*tol := by
  have allSteps : ∀ s, s≤n → err s≤s*tol ∧
      ∀ e, m 0 e≤m s e+s*(gate+gate) := by
    intro s
    induction s with
    | zero =>
      intro _
      constructor
      · simp [base]
      · intro e
        simp
    | succ s ih =>
      intro hs
      have slt : s<n := by omega
      obtain ⟨de,dm⟩ := ih (by omega)
      have small := quiet s (by omega) de
      have dm' : ∀ e, m 0 e≤m (s+1) e+(s+1)*(gate+gate) := by
        intro e
        have z := dm e
        have y := gauss s slt e
        have a := small (la e)
        have b := small (lb e)
        rw [Nat.succ_mul]
        omega
      have big : ∀ e, threshold≤m (s+1) e := by
        intro e
        have a := large e
        have b := dm' e
        have c := Nat.mul_le_mul_right (gate+gate) hs
        omega
      have h := rectangle s slt big
      constructor
      · rw [Nat.succ_mul]
        omega
      · exact dm'
  exact (allSteps n (Nat.le_refl n)).1
end LQG.SpinFoam.CurvedBoundaryTransportFront
