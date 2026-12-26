import Line
import Geometry
namespace Lock
open Line

structure Point (K : Type) where
  x : K
  y : K
  z : K

variable {K : Type} [Line K]

def liftV (v : V) : Point K := ⟨ofZ v.x, ofZ v.y, ofZ v.z⟩
def origin : Point K := ⟨0,0,0⟩
def plusV (a b : Point K) : Point K := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def minusV (a : Point K) : Point K := ⟨-a.x,-a.y,-a.z⟩
def timesV (s : K) (a : Point K) : Point K := ⟨s*a.x,s*a.y,s*a.z⟩
def projectV (n : V) (a : Point K) := ofZ n.x * a.x + ofZ n.y * a.y + ofZ n.z * a.z
def oppV (a : V) : V := ⟨-a.x,-a.y,-a.z⟩

theorem lift_plus (a b : V) :
    liftV (K := K) (translate a b) = plusV (liftV a) (liftV b) := by
  simp only [liftV,translate,plusV,ia]
theorem lift_opp (a : V) : liftV (K := K) (oppV a) = minusV (liftV a) := by
  simp only [liftV,oppV,minusV,ine]
theorem lift_zero : liftV (K := K) ⟨0,0,0⟩ = origin := by simp only [liftV,origin,iz]
theorem plus_origin (p : Point K) : plusV p origin = p := by
  simp only [plusV,origin,az]
theorem project_lift (n p : V) : projectV n (liftV (K := K) p) = ofZ (inner p n) := by
  simp only [projectV,liftV,inner,ia,im,mc]
theorem project_opp (n : V) (p : Point K) : projectV (oppV n) p = -projectV n p := by
  simp only [projectV,oppV,ine,nm,na]
theorem project_plus (n : V) (p q : Point K) :
    projectV n (plusV p q) = projectV n p + projectV n q := by
  simp only [projectV,plusV,md,aa,ac,alc]
theorem project_times (n : V) (s : K) (p : Point K) :
    projectV n (timesV s p) = s * projectV n p := by
  simp only [projectV,timesV,md,ma,mc,mlc]

/-- Arbitrary nonzero linear functional, including all support directions. -/
structure Form (K : Type) [Line K] where
  val : Point K → K
  add (a b : Point K) : val (plusV a b) = val a + val b
  scale (s : K) (a : Point K) : val (timesV s a) = s * val a
  live : ∃ x, val x ≠ 0

theorem Form.at_zero (f : Form K) : f.val origin = 0 := by
  have h := f.scale 0 origin
  simpa only [timesV,origin,zm] using h

theorem Form.neg (f : Form K) (x : Point K) : f.val (minusV x) = -f.val x := by
  apply cancelR (z := f.val x)
  rw [← f.add,ac (-_),an,show plusV (minusV x) x = origin by
    simp only [minusV,plusV,origin,show ∀ a : K, -a+a=0 from fun a => by rw [ac,an]],f.at_zero]

def Form.rev (f : Form K) : Form K where
  val a := -f.val a
  add := by intros; rw [f.add,na]
  scale := by intros; rw [f.scale,mn]
  live := by
    obtain ⟨x,h⟩ := f.live
    refine ⟨x,fun e => h ?_⟩
    rw [← nn (f.val x),e,nz]

def planeForm (K : Type) [Line K] (n : V) (hn : n ≠ ⟨0,0,0⟩) : Form K where
  val := projectV n
  add := project_plus n
  scale := project_times n
  live := by
    refine ⟨liftV n, ?_⟩
    rw [project_lift]
    have nonneg (a : Int) : 0 ≤ a*a := by
      by_cases h : a = 0
      · simp [h]
      exact Int.le_of_lt (sq h)
    have strict (a : Int) (h : a ≠ 0) : 0 < a*a := sq h
    have h : 0 < inner n n := by
      unfold inner
      have := nonneg n.x
      have := nonneg n.y
      have := nonneg n.z
      by_cases a : n.x = 0
      · by_cases b : n.y = 0
        · have c : n.z ≠ 0 := fun e => hn (by cases n; simp_all)
          have := strict n.z c
          omega
        have := strict n.y b
        omega
      have := strict n.x a
      omega
    intro e
    have t := ip (K := K) h
    rw [e] at t
    exact ir _ t

/-- Homogeneous coordinates (p,d) stand for p/d with d positive.
    Closed and open convex hulls by weak and strict support inequalities. -/
def Hull (i : Nat) (d : K) (p : Point K) :=
  ∀ f : Form K, ∃ v ∈ body i, ¬ d * f.val (liftV v) < f.val p

def Inside (i : Nat) (d : K) (p : Point K) :=
  ∀ f : Form K, ∃ v ∈ body i, f.val p < d * f.val (liftV v)

theorem inside_hull {i : Nat} {d : K} {p : Point K} (h : Inside i d p) : Hull i d p := by
  intro f
  obtain ⟨v,hv,e⟩ := h f
  exact ⟨v,hv,fun k => ir _ (tr e k)⟩

theorem center_mem {c : Contact} (hc : c ∈ contacts) {i : Nat} (hi : c.i = i ∨ c.j = i) :
    Hull i (ofZ 1 : K) (liftV (center c.x)) := by
  intro f
  let u := cross ⟨1,0,0⟩ c.n
  have take (v : V) (hv : v ∈ patch c.x c.n) : v ∈ body i := by
    rcases hi with rfl | rfl
    · exact (shared _ hc _ hv).1
    · exact (shared _ hc _ hv).2
  have ep : translate (center c.x) u ∈ patch c.x c.n :=
    List.mem_map_of_mem (by simp)
  have em : translate (center c.x) (oppV u) ∈ patch c.x c.n := by
    have e : oppV u = cross ⟨-1,0,0⟩ c.n := by simp [u,cross,oppV]
    rw [e]
    exact List.mem_map_of_mem (by simp)
  by_cases h : f.val (liftV u) < 0
  · refine ⟨_,take _ em,?_⟩
    rw [io,lift_plus,lift_opp,f.add,f.neg,ac]
    intro e
    have t := (shift _ _ (f.val (liftV (center c.x)))).mpr (negPos.mpr h)
    rw [za] at t
    exact ir _ (tr e t)
  · refine ⟨_,take _ ep,?_⟩
    rw [io,lift_plus,f.add,ac]
    intro e
    exact h ((shift _ _ (f.val (liftV (center c.x)))).mp (by rwa [za]))
end Lock
