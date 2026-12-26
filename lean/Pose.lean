import Support

namespace Lock
open Line
variable {K : Type} [Line K]

/-- Unit quaternion (w,q) and translation t. Both quaternion signs represent
    the same rotation. -/
structure Pose (K : Type) where
  w : K
  q : Point K
  t : Point K

def norm2 (p : Point K) := p.x*p.x + p.y*p.y + p.z*p.z
def UnitPose (m : Pose K) := m.w*m.w + norm2 m.q = ofZ 1
def Home (m : Pose K) := m.q = origin ∧ m.t = origin
def start (K : Type) [Line K] : Pose K := ⟨ofZ 1,origin,origin⟩

def wedge (u v : Point K) : Point K :=
  ⟨u.y*v.z + -(u.z*v.y),u.z*v.x + -(u.x*v.z),u.x*v.y + -(u.y*v.x)⟩

def twiceV (u : Point K) := plusV u u
def spin (m : Pose K) := twiceV (timesV m.w m.q)

/-- R p = p + 2 q × (q × p) + (2 w q) × p.
    Transposition negates only the last term. -/
def symmetric (m : Pose K) (p : Point K) := twiceV (wedge m.q (wedge m.q p))
def bend (m : Pose K) (forward : Bool) (p : Point K) :=
  let a := wedge (spin m) p
  plusV (symmetric m p) (if forward then a else minusV a)
def rotate (m : Pose K) (forward : Bool) (p : Point K) := plusV p (bend m forward p)
def offset (m : Pose K) (forward : Bool) :=
  if forward then m.t else minusV (rotate m false m.t)
def delta (m : Pose K) (forward : Bool) (r : K) (p : Point K) :=
  plusV (timesV r (offset m forward)) (bend m forward p)
def act (m : Pose K) (forward : Bool) (r : K) (p : Point K) :=
  plusV p (delta m forward r p)

/-- All cross pairs. Points are in the coordinates of their own body.
    If body i is fixed use the inverse map to test against moving j. -/
def Allowed (s : Side) (m : Pose K) :=
  ∀ i j, i < 26 → j < 26 → s i ≠ s j →
    ∀ r : K, 0 < r → ∀ p, Hull i r p → ¬ Inside j r (act m (s i) r p)

theorem delta_home (m : Pose K) (e : Home m) (b : Bool) (r : K) (p : Point K) :
    delta m b r p = origin := by
  cases b <;> simp [delta,offset,rotate,bend,symmetric,wedge,spin,twiceV,
    e.1,e.2,origin,plusV,timesV,minusV,zm,mz,az,nz]

theorem home_act (m : Pose K) (e : Home m) (b : Bool) (r : K) (p : Point K) :
    act m b r p = p := by rw [act,delta_home m e,plus_origin]

def atPatch (m : Pose K) (b : Bool) (c : Contact) :=
  delta m b (ofZ 1) (liftV (center c.x))

def drift (m : Pose K) := plusV m.t (rotate m false m.t)
def angular (m : Pose K) := timesV (ofZ 1000000) (twiceV (spin m))
def screw (m : Pose K) : List K :=
  [(drift m).x,(drift m).y,(drift m).z,(angular m).x,(angular m).y,(angular m).z]

theorem project_minus (n : V) (p : Point K) :
    projectV n (minusV p) = -projectV n p := by simp only [projectV,minusV,mn,na]

theorem antisymmetric (m : Pose K) (c : Contact) :
    projectV c.n (atPatch m true c) + -projectV c.n (atPatch m false c) =
    projectV c.n (drift m) + projectV c.n (wedge (twiceV (spin m)) (liftV (center c.x))) := by
  let p : Point K := liftV (center c.x)
  have add (u : Point K) : wedge (twiceV u) p = twiceV (wedge u p) := by
    simp only [wedge,twiceV,plusV,dm,na,aa,ac,alc]
  change _ = _ + projectV _ (wedge _ p)
  rw [add]
  simp only [atPatch,delta,bend,offset,drift,twiceV,project_plus,project_times,io,
    Bool.false_eq_true,if_false,if_true,project_minus,na,nn]
  generalize projectV c.n (symmetric m (liftV (center c.x))) = z
  conv => rhs; rw [← az (_ + _), ← an z]
  dsimp only [p]
  simp only [aa,ac,alc]

theorem moment (u : Point K) (x n : V) :
    projectV n (wedge u (liftV (center x))) =
    projectV (cross x n) (timesV (ofZ 1000000) u) := by
  simp only [projectV,wedge,liftV,center,cross,timesV,Int.sub_eq_add_neg,
    ia,im,ine,md,dm,nm,mn,ma,mc,mlc,aa,ac,alc]

theorem screw_row (m : Pose K) (c : Contact) (b : Bool) :
    dot (system K) (row c b) (screw m) =
    if b then projectV c.n (atPatch m true c) + -projectV c.n (atPatch m false c)
    else projectV c.n (atPatch m false c) + -projectV c.n (atPatch m true c) := by
  have e := antisymmetric m c
  rw [moment] at e
  have e' : projectV c.n (atPatch m false c) + -projectV c.n (atPatch m true c) =
      -(projectV c.n (drift m) + projectV (cross c.x c.n) (angular m)) := by
    unfold angular
    rw [← e,na,nn,ac]
  cases b
  · rw [if_neg (by decide),e']
    simp only [row,screw,dot,List.map,hd,List.headD,List.tail_cons,system,projectV,
      Bool.false_eq_true,if_false,ine,nm,na,az,aa]
  · rw [if_pos rfl,e]
    simp only [row,screw,dot,hd,List.headD,List.tail_cons,system,angular,projectV,
      if_true,az,aa]

end Lock
