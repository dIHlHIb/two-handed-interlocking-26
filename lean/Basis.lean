import Frame
import Support
namespace Lock
open Line
variable {K : Type} [Line K]

theorem lift_sm (k : Int) (v : V) : liftV (K := K) (sm k v) = timesV (ofZ k) (liftV v) := by
  simp only [liftV,sm,timesV,im]

theorem byColumn (f : Form K) (u v d : V) (x y z : Int) :
    ofZ x * f.val (liftV u) + ofZ y * f.val (liftV v) + ofZ z * f.val (liftV d)
      = f.val (liftV (column u v d x y z)) := by
  simp only [column,lift_plus,lift_sm,f.add,f.scale]

/-- A checked right inverse reconstructs every linear measurement. -/
theorem reconstruct (f : Form K) (t : Frame) {n : V} (ht : t.ok n = true) (p : Point K) :
    projectV t.a p * f.val (liftV t.u) + projectV t.b p * f.val (liftV t.v) +
    projectV t.h p * f.val (liftV t.d) = ofZ t.det * f.val p := by
  simp only [Frame.ok,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨_,hx⟩,hy⟩,hz⟩ := ht
  have decomp : timesV (ofZ t.det) p =
      plusV (plusV (timesV p.x (liftV ⟨t.det,0,0⟩)) (timesV p.y (liftV ⟨0,t.det,0⟩)))
        (timesV p.z (liftV ⟨0,0,t.det⟩)) := by
    simp only [timesV,liftV,plusV,iz,mz,az,za,mc]
  rw [← f.scale (ofZ t.det) p,decomp, f.add, f.add, f.scale, f.scale, f.scale, ← hx, ← hy, ← hz,
    ← byColumn, ← byColumn, ← byColumn]
  simp only [projectV,dm,md,ma,mc,mlc,aa,ac,alc]

theorem spans (f : Form K) (t : Frame) {n : V} (ht : t.ok n = true)
    (a : f.val (liftV t.u) = 0) (b : f.val (liftV t.v) = 0)
    (d : f.val (liftV t.d) = 0) : False := by
  obtain ⟨p,hp⟩ := f.live
  have h := reconstruct f t ht p
  simp only [Frame.ok,Bool.and_eq_true,decide_eq_true_eq] at ht
  rw [a,b,d,mz,mz,mz,az,az] at h
  exact hp (zeroOf (ip ht.1.1.1.1.1) h.symm)

end Lock
