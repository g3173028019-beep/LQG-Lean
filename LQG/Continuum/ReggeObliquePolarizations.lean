import Init.Grind
/-! Geometrically computed four-phase raw length rows vs. the independently
constructed Fierz--Pauli Schur complement. Unit axes fixed on this gauge
slice; all four triple rows are still varied. -/
namespace LQG.Continuum.ReggeObliquePolarizations
structure Phase where
  t : Rat
  ti : Rat
  x : Rat
  xi : Rat
  y : Rat
  yi : Rat
  z : Rat
  zi : Rat
structure Pair where
  tx : Rat := 0
  ty : Rat := 0
  tz : Rat := 0
  xy : Rat := 0
  xz : Rat := 0
  yz : Rat := 0
structure Ten where
  tx : Rat := 0
  ty : Rat := 0
  tz : Rat := 0
  xy : Rat := 0
  xz : Rat := 0
  yz : Rat := 0
  txy : Rat := 0
  txz : Rat := 0
  tyz : Rat := 0
  xyz : Rat := 0
def raw (u : Rat) (sv : Phase) (v : Ten) : Ten where
  tx := (4*u)*v.tx + (u*sv.yi+u*sv.x)*v.ty + (u*sv.zi+u*sv.x)*v.tz + (u*sv.yi+u*sv.t)*v.xy + (u*sv.zi+u*sv.t)*v.xz + (-u*sv.yi-u)*v.txy + (-u*sv.zi-u)*v.txz
  ty := (u*sv.xi+u*sv.y)*v.tx + (4*u)*v.ty + (u*sv.zi+u*sv.y)*v.tz + (u*sv.xi+u*sv.t)*v.xy + (u*sv.zi+u*sv.t)*v.yz + (-u*sv.xi-u)*v.txy + (-u*sv.zi-u)*v.tyz
  tz := (u*sv.xi+u*sv.z)*v.tx + (u*sv.yi+u*sv.z)*v.ty + (4*u)*v.tz + (u*sv.xi+u*sv.t)*v.xz + (u*sv.yi+u*sv.t)*v.yz + (-u*sv.xi-u)*v.txz + (-u*sv.yi-u)*v.tyz
  xy := (u*sv.ti+u*sv.y)*v.tx + (u*sv.ti+u*sv.x)*v.ty + (-2+2*u)*v.xy + (-sv.zi-sv.y)*v.xz + (-sv.zi-sv.x)*v.yz + (-u*sv.ti-u)*v.txy + (sv.zi+1)*v.xyz
  xz := (u*sv.ti+u*sv.z)*v.tx + (u*sv.ti+u*sv.x)*v.tz + (-sv.yi-sv.z)*v.xy + (-2+2*u)*v.xz + (-sv.yi-sv.x)*v.yz + (-u*sv.ti-u)*v.txz + (sv.yi+1)*v.xyz
  yz := (u*sv.ti+u*sv.z)*v.ty + (u*sv.ti+u*sv.y)*v.tz + (-sv.xi-sv.z)*v.xy + (-sv.xi-sv.y)*v.xz + (-2+2*u)*v.yz + (-u*sv.ti-u)*v.tyz + (sv.xi+1)*v.xyz
  txy := (-u-u*sv.y)*v.tx + (-u-u*sv.x)*v.ty + (-u-u*sv.t)*v.xy + (2*u)*v.txy
  txz := (-u-u*sv.z)*v.tx + (-u-u*sv.x)*v.tz + (-u-u*sv.t)*v.xz + (2*u)*v.txz
  tyz := (-u-u*sv.z)*v.ty + (-u-u*sv.y)*v.tz + (-u-u*sv.t)*v.yz + (2*u)*v.tyz
  xyz := (1+sv.z)*v.xy + (1+sv.y)*v.xz + (1+sv.x)*v.yz + (-2)*v.xyz
def lifted (sv : Phase) (v : Pair) : Ten where
  tx := v.tx
  ty := v.ty
  tz := v.tz
  xy := v.xy
  xz := v.xz
  yz := v.yz
  txy := ((1+sv.t)*v.xy+(1+sv.x)*v.ty+(1+sv.y)*v.tx)/2
  txz := ((1+sv.t)*v.xz+(1+sv.x)*v.tz+(1+sv.z)*v.tx)/2
  tyz := ((1+sv.t)*v.yz+(1+sv.y)*v.tz+(1+sv.z)*v.ty)/2
  xyz := ((1+sv.x)*v.yz+(1+sv.y)*v.xz+(1+sv.z)*v.xy)/2
def fp (u : Rat) (sv : Phase) (v : Pair) : Ten where
  tx := (-(-u)*1*(1*(sv.y-1)*(sv.yi-1) + 1*(sv.z-1)*(sv.zi-1))*v.tx + (-u)*1*1*(sv.x-1)*(sv.yi-1)*v.ty + (-u)*1*1*(sv.x-1)*(sv.zi-1)*v.tz + 1*(-u)*1*(sv.t-1)*(sv.yi-1)*v.xy + 1*(-u)*1*(sv.t-1)*(sv.zi-1)*v.xz)/2
  ty := (-(-u)*1*(1*(sv.x-1)*(sv.xi-1) + 1*(sv.z-1)*(sv.zi-1))*v.ty + (-u)*1*1*(sv.y-1)*(sv.xi-1)*v.tx + (-u)*1*1*(sv.y-1)*(sv.zi-1)*v.tz + 1*(-u)*1*(sv.t-1)*(sv.xi-1)*v.xy + 1*(-u)*1*(sv.t-1)*(sv.zi-1)*v.yz)/2
  tz := (-(-u)*1*(1*(sv.x-1)*(sv.xi-1) + 1*(sv.y-1)*(sv.yi-1))*v.tz + (-u)*1*1*(sv.z-1)*(sv.xi-1)*v.tx + (-u)*1*1*(sv.z-1)*(sv.yi-1)*v.ty + 1*(-u)*1*(sv.t-1)*(sv.xi-1)*v.xz + 1*(-u)*1*(sv.t-1)*(sv.yi-1)*v.yz)/2
  xy := (-1*1*((-u)*(sv.t-1)*(sv.ti-1) + 1*(sv.z-1)*(sv.zi-1))*v.xy + 1*1*(-u)*(sv.y-1)*(sv.ti-1)*v.tx + 1*1*(-u)*(sv.x-1)*(sv.ti-1)*v.ty + 1*1*1*(sv.y-1)*(sv.zi-1)*v.xz + 1*1*1*(sv.x-1)*(sv.zi-1)*v.yz)/2
  xz := (-1*1*((-u)*(sv.t-1)*(sv.ti-1) + 1*(sv.y-1)*(sv.yi-1))*v.xz + 1*1*(-u)*(sv.z-1)*(sv.ti-1)*v.tx + 1*1*(-u)*(sv.x-1)*(sv.ti-1)*v.tz + 1*1*1*(sv.z-1)*(sv.yi-1)*v.xy + 1*1*1*(sv.x-1)*(sv.yi-1)*v.yz)/2
  yz := (-1*1*((-u)*(sv.t-1)*(sv.ti-1) + 1*(sv.x-1)*(sv.xi-1))*v.yz + 1*1*(-u)*(sv.z-1)*(sv.ti-1)*v.ty + 1*1*(-u)*(sv.y-1)*(sv.ti-1)*v.tz + 1*1*1*(sv.z-1)*(sv.xi-1)*v.xy + 1*1*1*(sv.y-1)*(sv.xi-1)*v.xz)/2
set_option maxHeartbeats 1200000 in
theorem all_ten_original_rows (u : Rat) (sv : Phase) (v : Pair)
 (ht : sv.t*sv.ti=1) (hx : sv.x*sv.xi=1)
 (hy : sv.y*sv.yi=1) (hz : sv.z*sv.zi=1) :
 raw u sv (lifted sv v) = fp u sv v := by
  simp only [raw,lifted,fp]
  congr 1 <;> grind
theorem vertex_change (a b z w : Rat) :
 (a+b)*(z*w-1)-w*a*(z-1)-z*b*(w-1)=a*(w-1)+b*(z-1) := by grind
#print axioms all_ten_original_rows
end LQG.Continuum.ReggeObliquePolarizations
