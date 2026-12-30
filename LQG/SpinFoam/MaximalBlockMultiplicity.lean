import Lean
namespace LQG.SpinFoam.MaximalBlockMultiplicity

def scan (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | u+1 => scan f u + f (u+1)

def window (c : Nat) (f : Nat → Nat) (u : Nat) : Nat :=
  if u≤c then scan f u else scan f u - scan f (u-c-1)

def magnetic : List Nat → Nat → Nat
  | [], u => if u=0 then 1 else 0
  | c::cs, u => window c (magnetic cs) u

def freeWt : Nat → Nat → Nat
  | 0, u => if u=0 then 1 else 0
  | r+1, u => scan (freeWt r) u

def diag : Nat → Nat → Nat
  | 0, _ => 1
  | r+1, u => scan (diag r) u

theorem scan_congr (f g : Nat → Nat) (u : Nat) (H : ∀ v, v≤u → f v=g v) :
    scan f u=scan g u := by
  induction u with
  | zero => exact H 0 (by omega)
  | succ u ih =>
    change scan f u + f (u+1) = scan g u + g (u+1)
    rw [ih (fun v hv => H v (by omega)), H (u+1) (by omega)]

theorem near_cap (cs : List Nat) (u : Nat) (H : ∀ c∈cs, u≤c) :
    magnetic cs u=freeWt cs.length u := by
  induction cs generalizing u with
  | nil => rfl
  | cons c cs ih =>
    have hc : u≤c := H c (by simp)
    change window c (magnetic cs) u = scan (freeWt cs.length) u
    rw [window,if_pos hc]
    apply scan_congr
    intro v hv
    apply ih
    intro b hb
    exact Nat.le_trans hv (H b (List.mem_cons_of_mem _ hb))

theorem delta_scan (u : Nat) : scan (fun k => if k=0 then 1 else 0) u=1 := by
  induction u with
  | zero => rfl
  | succ u ih => simp [scan,ih]

theorem free_diag (r u : Nat) : freeWt (r+1) u=diag r u := by
  induction r generalizing u with
  | zero => exact delta_scan u
  | succ r ih =>
    change scan (freeWt (r+1)) u = scan (diag r) u
    exact scan_congr _ _ _ (fun k _ => ih k)

theorem pascal (r u : Nat) : diag (r+1) (u+1)=diag (r+1) u+diag r (u+1) := rfl

theorem irrep_weight_difference (a b : Nat) (cs : List Nat) (u : Nat)
    (H : ∀ x∈a::b::cs, u+1≤x) :
    magnetic (a::b::cs) (u+1) - magnetic (a::b::cs) u = diag cs.length (u+1) := by
  have H0 : ∀ x∈a::b::cs, u≤x := fun x hx => Nat.le_trans (by omega) (H x hx)
  rw [near_cap _ _ H, near_cap _ _ H0]
  change freeWt ((cs.length+1)+1) (u+1)-freeWt ((cs.length+1)+1) u=_
  rw [free_diag,free_diag,pascal]
  omega
#print axioms near_cap
#print axioms irrep_weight_difference
end LQG.SpinFoam.MaximalBlockMultiplicity
