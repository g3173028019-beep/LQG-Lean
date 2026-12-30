"""Reuse the prior exact outer Taylor certificate, retaining complex optical loss.
Expanded source SHA256 9df0775037e510b1bab230b2624d8d9c39d0f1002abc94a5fa4d2db15bc80328; this exact expanded calculation completed in 307.50s.
Run from repository root. No downloads or generated files.
"""
from pathlib import Path
from hashlib import sha256
src=Path('notes/continuum-eprl-placement-ward-ck-cert.py').read_text()
assert sha256(src.encode()).hexdigest()=='71a8c74c8554fc05dd13e3fc66975fca8843f726c5cd578a6fde587bff2bc03e'
changes=[["ws=[v.real()*F(-137**2,2*500**2)for v in quad_coeff(As,bs,iterations)]","ws=[v*F(-137**2,2*500**2)for v in quad_coeff(As,bs,iterations)]"],["H=np.zeros((4,4),dtype=object);errs=np.zeros((4,4),dtype=object)","H=np.zeros((4,4),dtype=object);Hi=H.copy();errs=np.zeros((4,4),dtype=object)"],["H[i,j]=H[j,i]=int(v.a[0,0]);errs","H[i,j]=H[j,i]=int(v.a[0,0]);Hi[i,j]=Hi[j,i]=int(v.b[0,0]);errs"],["print('H',H.astype(float)/float(Q),'radius',errs.astype(float)/float(Q),flush=True)","print('H real',H.astype(float)/float(Q),'H imaginary',Hi.astype(float)/float(Q),'radius',errs.astype(float)/float(Q),flush=True)\n print('exact midpoint HRe,HIm,radius / 2^256:',H.tolist(),Hi.tolist(),errs.tolist(),flush=True)"],["H0=[[B(H[i,j],0,errs[i,j])","H0=[[B(H[i,j],Hi[i,j],errs[i,j])"],["dv=db(H0);assert abs(int(dv.a))>dv.r","dv=db(H0);print('optical complex det midpoint/radius',int(dv.a),int(dv.b),dv.r,flush=True);assert max(abs(int(dv.a)),abs(int(dv.b)))>dv.r"]]
for a,b in changes:
    assert src.count(a)==1
    src=src.replace(a,b)
assert sha256(src.encode()).hexdigest()=='9df0775037e510b1bab230b2624d8d9c39d0f1002abc94a5fa4d2db15bc80328'
exec(compile(src,'complex-optical-directed-expanded','exec'))
