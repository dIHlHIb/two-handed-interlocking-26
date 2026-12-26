import Geometry
namespace Lock

/-- Three columns u,v,d from P, three dual rows a,b,h. -/
structure Frame where
  u : V
  v : V
  d : V
  a : V
  b : V
  h : V
  det : Int
  factor : Int

def sm (k : Int) (p : V) : V := ⟨k*p.x,k*p.y,k*p.z⟩
def column (u v d : V) (x y z : Int) :=
  translate (translate (sm x u) (sm y v)) (sm z d)

def inward (c : Contact) (right : Bool) := if right then c.n else sm (-1) c.n
def which (c : Contact) (right : Bool) := if right then c.j else c.i

/-- The apex is the first generator strictly on the indicated side.
    The order of u,v makes the determinant positive. -/
def frame (c : Contact) (right : Bool) : Frame :=
  let n := inward c right
  let p := center c.x
  let q := ((body (which c right)).find? fun z => inner p n < inner z n).getD p
  let d := translate q (sm (-1) p)
  let e : V := ⟨1,0,0⟩
  let f : V := ⟨0,1,0⟩
  let g : V := ⟨0,0,1⟩
  let i := if n.z = 0 then g else e
  let j := if n.z = 0 then e else f
  let k := if n.z = 0 then n.y else n.z
  let u := cross (if 0 < k then i else j) c.n
  let v := cross (if 0 < k then j else i) c.n
  let h := cross u v
  ⟨u,v,d,cross v d,cross d u,h,inner d h,k.natAbs⟩

def Frame.ok (t : Frame) (n : V) : Bool :=
  decide (0 < t.det) && decide (0 < t.factor) && decide (t.h = sm t.factor n) &&
  decide (column t.u t.v t.d t.a.x t.b.x t.h.x = ⟨t.det,0,0⟩) &&
  decide (column t.u t.v t.d t.a.y t.b.y t.h.y = ⟨0,t.det,0⟩) &&
  decide (column t.u t.v t.d t.a.z t.b.z t.h.z = ⟨0,0,t.det⟩)

def frameOK (c : Contact) (right : Bool) : Bool :=
  let t := frame c right
  let p := center c.x
  t.ok (inward c right) &&
  [t.u,sm (-1) t.u,t.v,sm (-1) t.v,t.d].all fun z =>
    decide (translate p z ∈ body (which c right))

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem frames : contacts.all (fun c => frameOK c false && frameOK c true) = true := by
  iterate 22
    apply chunk 5
    · decide +kernel
  decide +kernel

theorem checked (c : Contact) (hc : c ∈ contacts) (r : Bool) :
    frameOK c r = true := by
  have t := Bool.and_eq_true_iff.mp (List.all_eq_true.mp frames c hc)
  cases r
  · exact t.1
  · exact t.2

end Lock
