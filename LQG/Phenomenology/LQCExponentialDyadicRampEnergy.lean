import LQG.Phenomenology.LQCExponentialDyadicPhysicalWeights

/-! Piecewise-affine dyadic ramps on the *original* LQC volume
lattice, including the endpoint-crossing difference. Their graph
energy, with link n+1/2, does not depend on the band location. -/
namespace LQG.Phenomenology.ExponentialDyadicRampEnergy
open Lean.Grind
open LQG.Phenomenology.ExponentialOriginalGapWindow
open LQG.Phenomenology.ExponentialDyadicPhysicalWeights

def trial (M : Nat) (h : Rat) (ds : List Rat) (n : Nat) : Rat :=
  match ds with
  | [] => h
  | d::tail => if n<2*M then h+d*((n:Rat)-(M:Rat))*(M:Rat)⁻¹
               else trial (2*M) (h+d) tail n

def stop (M : Nat) (ds : List Rat) : Nat :=
  match ds with
  | [] => M
  | _::tail => stop (2*M) tail

def slopes (ds : List Rat) : Rat := (ds.map (fun d => d*d)).sum

def linkEnergy (U : Nat → Rat) (n : Nat) : Rat :=
  link n*(U (n+1)-U n)^2

theorem stop_le (M : Nat) (ds : List Rat) : M≤stop M ds := by
  induction ds generalizing M with
  | nil => simp [stop]
  | cons d ds ih => have s := ih (2*M); simp only [stop]; omega

theorem stop_power (M : Nat) (ds : List Rat) : stop M ds=M*2^ds.length := by
  induction ds generalizing M with
  | nil => simp [stop]
  | cons d ds ih =>
    simp only [stop,ih,List.length_cons,Nat.pow_succ]; ac_rfl

theorem value_at_start (M : Nat) (hm : 0<M) (h : Rat) (ds : List Rat) :
    trial M h ds M=h := by
  cases ds with
  | nil => rfl
  | cons d ds =>
    have hlt : M<2*M := by omega
    simp only [trial,ite_eq_left hlt]; grind

theorem tail_value (M : Nat) (h : Rat) (d : Rat) (ds : List Rat)
    (n : Nat) (hn : 2*M≤n) :
    trial M h (d::ds) n=trial (2*M) (h+d) ds n := by
  simp [trial,show ¬n<2*M by omega]

theorem ramp_at_closed_band (M : Nat) (hm : 0<M) (h d : Rat) (ds : List Rat)
    (n : Nat) (hn : n≤2*M) : trial M h (d::ds) n=h+d*((n:Rat)-(M:Rat))*(M:Rat)⁻¹ := by
  by_cases hlt : n<2*M
  · simp [trial,hlt]
  · have hEq : n=2*M := by omega
    rw [hEq,tail_value _ _ _ _ _ (by omega),value_at_start _ (by omega)]
    have fac := Rat.mul_inv_cancel (M:Rat) (by have := Rat.natCast_pos.mpr hm; grind)
    have cast : (↑(2*M):Rat)=2*(M:Rat) := by rw [Rat.natCast_mul]; rfl
    rw [cast]; grind

theorem ramp_jump (M : Nat) (hm : 0<M) (h d : Rat) (ds : List Rat)
    (n : Nat) (hn : n<2*M) :
    trial M h (d::ds) (n+1)-trial M h (d::ds) n=d*(M:Rat)⁻¹ := by
  rw [ramp_at_closed_band M hm _ _ _ _ (by omega),ramp_at_closed_band M hm _ _ _ _ (by omega)]
  have cast : (↑(n+1):Rat)=(n:Rat)+1 := by rw [Rat.natCast_add]; rfl
  rw [cast]; grind

theorem sum_same (f g : Nat → Rat) (n m : Nat)
    (eq : ∀i,n≤i → i<n+m → f i=g i) : sumSites f n m=sumSites g n m := by
  induction m generalizing n with
  | zero => simp [sumSites]
  | succ m ih =>
    have first := eq n (by omega) (by omega)
    have rest := ih (n+1) (by intro i a b; exact eq i (by omega) (by omega))
    simp only [sumSites,first,rest]

theorem sum_factor (f : Nat → Rat) (n m : Nat) (a : Rat) :
    sumSites (fun i => f i*a) n m=sumSites f n m*a := by
  induction m generalizing n with
  | zero => simp [sumSites]
  | succ m ih => simp only [sumSites,ih]; grind

theorem link_sum (n m : Nat) :
    2*sumSites link n m=2*(n:Rat)*(m:Rat)+(m:Rat)^2 := by
  induction m generalizing n with
  | zero => simp [sumSites] <;> grind
  | succ m ih =>
    have t := ih (n+1)
    have i1 : (↑(m+1):Rat)=(m:Rat)+1 := by rw [Rat.natCast_add]; rfl
    have i2 : (↑(n+1):Rat)=(n:Rat)+1 := by rw [Rat.natCast_add]; rfl
    rw [i2] at t
    simp only [sumSites,i1,link]
    grind

theorem band_energy (M : Nat) (hm : 0<M) (h d : Rat) (ds : List Rat) :
    sumSites (linkEnergy (trial M h (d::ds))) M M=3/2*(d*d) := by
  have eq := sum_same (linkEnergy (trial M h (d::ds)))
    (fun i=>link i*(d*(M:Rat)⁻¹)^2) M M (by
      intro i ilo ihi
      unfold linkEnergy; rw [ramp_jump M hm h d ds i (by omega)])
  rw [eq,sum_factor]
  have b := link_sum M M
  have fac := Rat.mul_inv_cancel (M:Rat) (by have := Rat.natCast_pos.mpr hm; grind)
  have b' : sumSites link M M=3/2*((M:Rat)*(M:Rat)) := by grind
  rw [b']
  calc
    3/2*((M:Rat)*(M:Rat))*(d*(M:Rat)⁻¹)^2 =
       3/2*(d*d)*(((M:Rat)*(M:Rat)⁻¹)*((M:Rat)*(M:Rat)⁻¹)) := by grind
    _ = _ := by rw [fac]; grind

/-- All neighboring-site terms, including the last link entering the
tail of each dyadic interval; no continuum finite difference limit. -/
theorem full_ramp_energy (M : Nat) (hm : 0<M) (h : Rat) (ds : List Rat) :
    sumSites (linkEnergy (trial M h ds)) M (stop M ds-M)=3/2*slopes ds := by
  induction ds generalizing M h with
  | nil => simp [stop,slopes,sumSites]
  | cons d ds ih =>
    have sm := stop_le (2*M) ds
    have len : stop M (d::ds)-M=M+(stop (2*M) ds-2*M) := by simp only [stop]; omega
    have shift : M+M=2*M := by omega
    rw [len,sum_split,shift,band_energy _ hm]
    have eq := sum_same (linkEnergy (trial M h (d::ds)))
      (linkEnergy (trial (2*M) (h+d) ds)) (2*M) (stop (2*M) ds-2*M) (by
        intro i hi hj
        unfold linkEnergy
        rw [tail_value M h d ds (i+1) (by omega),tail_value M h d ds i hi])
    rw [eq,ih (2*M) (by omega)]
    simp only [slopes,List.map_cons,List.sum_cons]
    grind

end LQG.Phenomenology.ExponentialDyadicRampEnergy
