/- Exact LQG single-puncture area radicals based on Pell equations.
   Universal spacing: positive solutions to one square-free family are
   farther apart than a factor of three. No finite spin cutoff. -/
namespace LQG.Geometry.QSDPellAreaGap

theorem lt_of_square_lt {x y:Int} (hx:0≤x) (h:x*x<y*y) (hy:0≤y) : x<y := by
  by_cases hle : y≤x
  · have hh := Int.mul_self_le_mul_self hy hle
    omega
  · omega

theorem pell_gap (D m q M Q:Int) (hD:2≤D)
    (hm:0<m) (hM:0<M) (hQ:0<Q) (hq:Q<q)
    (hp:m*m-D*q*q=1) (hP:M*M-D*Q*Q=1) : 3*Q<q := by
  have hq0 : 0<q := by omega
  let u := m*M-D*q*Q
  let v := M*q-m*Q
  have hvs : (M*q)*(M*q)-(m*Q)*(m*Q)=q*q-Q*Q := by
    have ha := congrArg (fun x:Int=>x*q*q) hP
    have hb := congrArg (fun x:Int=>x*Q*Q) hp
    grind
  have hqq := Int.mul_self_lt_mul_self (by omega : 0≤Q) hq
  have hmQ := Int.mul_nonneg (by omega : 0≤m) (by omega : 0≤Q)
  have hMq := Int.mul_nonneg (by omega : 0≤M) (by omega : 0≤q)
  have hv : 0<v := by
    have hlt := lt_of_square_lt hmQ (by omega : (m*Q)*(m*Q)<(M*q)*(M*q)) hMq
    dsimp [v]
    omega
  have hus : (m*M)*(m*M)-(D*q*Q)*(D*q*Q)=D*(q*q+Q*Q)+1 := by
    have ha := congrArg (fun x:Int=>x*M*M) hp
    have hb := congrArg (fun x:Int=>x*D*q*q) hP
    grind
  have hDqQ := Int.mul_nonneg (Int.mul_nonneg (by omega : 0≤D) (by omega : 0≤q)) (by omega : 0≤Q)
  have hmM := Int.mul_nonneg (by omega : 0≤m) (by omega : 0≤M)
  have hS : 0≤D*(q*q+Q*Q) := Int.mul_nonneg (by omega) (by
    have h1 := Int.mul_nonneg (by omega : 0≤q) (by omega : 0≤q)
    have h2 := Int.mul_nonneg (by omega : 0≤Q) (by omega : 0≤Q)
    omega)
  have hu : 0<u := by
    have hlt := lt_of_square_lt hDqQ (by omega : (D*q*Q)*(D*q*Q)<(m*M)*(m*M)) hmM
    dsimp [u]
    omega
  have hunit : u*u-D*v*v=1 := by
    dsimp [u,v]
    have hh : (m*m-D*q*q)*(M*M-D*Q*Q)=1 := by rw [hp,hP]; decide
    grind
  have hu2 : 2≤u := by
    by_cases hh : 2≤u
    · exact hh
    · have hu1 : u=1 := by omega
      have hprod := Int.mul_pos (Int.mul_pos (by omega : 0<D) hv) hv
      rw [hu1] at hunit
      omega
  have hMlarger : Q<M := by
    have hQQ := Int.mul_pos hQ hQ
    have hdQQ := Int.mul_nonneg (by omega : 0≤D-1) (by omega : 0≤Q*Q)
    have hsq : (D-1)*(Q*Q)=D*Q*Q-Q*Q := by grind
    apply lt_of_square_lt (by omega) (by omega) (by omega)
  have hrel : q=u*Q+v*M := by
    dsimp [u,v]
    have hh := congrArg (fun x:Int=>x*q) hP
    grind
  have hA := Int.mul_le_mul_of_nonneg_right hu2 (by omega : 0≤Q)
  have hB := Int.mul_le_mul_of_nonneg_right (by omega : 1≤v) (by omega : 0≤M)
  omega

-- If four nonzero child areas in this Pell family are all equal,
-- a fourfold area could coincide only at the exceptional smallest case;
-- for M≥3 the prospective coarse square is strictly between squares.
theorem four_equal_no_high_spin (D M Q m q:Int) (hM:3≤M) (hm:0<m)
    (hp:m*m-D*q*q=1) (hP:M*M-D*Q*Q=1) (h4:q=4*Q) : False := by
  have heq : m*m=16*M*M-15 := by
    rw [h4] at hp
    grind
  have hlo : (4*M-1)*(4*M-1)<m*m := by
    have he : (4*M-1)*(4*M-1)=16*M*M-8*M+1 := by grind
    omega
  have hhi : m*m<(4*M)*(4*M) := by
    have he : (4*M)*(4*M)=16*M*M := by grind
    omega
  have h1 := lt_of_square_lt (by omega : 0≤4*M-1) hlo (by omega : 0≤m)
  have h2 := lt_of_square_lt (by omega : 0≤m) hhi (by omega : 0≤4*M)
  omega

#print axioms pell_gap
#print axioms four_equal_no_high_spin
end LQG.Geometry.QSDPellAreaGap
