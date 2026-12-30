import LQG.Phenomenology.HorizonReturnPacketSpacing

/-! # Packing a coarse area interval into a genuine arbitrarily narrow shell
For a chosen W>0 select two returning packets differing by δ≤W. Replacing
j of L low-cost packets by j high-cost ones produces a mesh of translated
shells. Only L,⌈h/δ⌉ packets are needed, independently of the measured
area and of the increasing Chern–Simons level. Cumulative monotonicity
and an exact telescope avoid any double-counting assumption. -/
namespace LQG.Phenomenology.Horizon.AllSpin
open Real
noncomputable section

theorem narrow_cover {u W:ℝ}(hu:0<u)(hW:0<W):
    ∃ (D:ℝ) (N:ℕ),0<N ∧ ∀(k:ℕ),2≤k→∀A:ℝ,
      shellCount k u hu (A-D) (bandWidth u) 0≤N*shellCount k u hu A W 0:=by
  obtain ⟨x,y,hd,hw,hret⟩:=arbitrary_packet_spacing hu hW
  let d:=y-x
  obtain ⟨m,hm⟩:=exists_nat_ge (bandWidth u/d)
  let N:=m+1
  have covers:bandWidth u≤(N:ℝ)*d:=by
    apply (div_le_iff₀ hd).mp;exact hm.trans (by dsimp [N];norm_num)
  refine ⟨(N:ℝ)*x,N,by simp [N],?_⟩
  intro k hk A
  let B:=A-(N:ℝ)*x
  obtain ⟨hx,hy⟩:=hret k hk
  have embeds(j:ℕ)(hj:j≤N):shellCount k u hu (B-(j:ℝ)*d) d 0≤shellCount k u hu A W 0:=by
    have H:=((hx.multiple (N-j)).add (hy.multiple j)) A W hW.le
    have ar:A-((N-j:ℕ)*x+(j:ℝ)*y)=B-(j:ℝ)*d:=by rw [Nat.cast_sub hj];unfold B d;ring
    rw [ar] at H;exact (wider_bin hu hw 0).trans H
  have telescope(n:ℕ)(hn:n≤N):stateCount k u hu B 0-stateCount k u hu (B-(n:ℝ)*d) 0≤n*shellCount k u hu A W 0:=by
    induction n with
    | zero=>simp
    | succ n ih=>
      have E:=embeds n (by omega)
      have I:=ih (by omega);change stateCount k u hu (B-n*d) 0-stateCount k u hu (B-n*d-d) 0≤_ at E
      rw [Nat.cast_succ,show B-((n:ℝ)+1)*d=B-(n:ℝ)*d-d by ring,add_mul,one_mul];linarith only [E,I]
  have T:=telescope N le_rfl
  have M:=budget_mono k hu 0 (sub_le_sub_left covers B)
  change stateCount k u hu B 0-stateCount k u hu (B-bandWidth u) 0≤_
  linarith only [T,M]

end
end LQG.Phenomenology.Horizon.AllSpin
#print axioms LQG.Phenomenology.Horizon.AllSpin.narrow_cover
