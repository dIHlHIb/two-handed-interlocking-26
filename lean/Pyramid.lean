import Basis
import Weights
namespace Lock
open Line
variable {K : Type} [Line K]

/-- The four lateral tests, omitting the base. r is the homogeneous
    denominator and y is the numerator of the displacement from P. -/
def Lateral (t : Frame) (r : K) (y : Point K) :=
  let w := ofZ t.det * r + -(projectV t.h y)
  Margin w (projectV t.a y) ∧ Margin w (projectV t.b y)

theorem enclosure (c : Contact) (hc : c ∈ contacts) (side : Bool)
    (r : K) (hr : 0 < r) (y : Point K) (f : Form K)
    (fail : ∀ v ∈ body (which c side),
      ¬ f.val (plusV (timesV r (liftV (center c.x))) y) < r * f.val (liftV v)) :
    let t := frame c side
    let x := f.val y
    let u := r * f.val (liftV t.u)
    let v := r * f.val (liftV t.v)
    let d := r * f.val (liftV t.d)
    (¬ x < u) ∧ (¬ x < -u) ∧ (¬ x < v) ∧ (¬ x < -v) ∧ (¬ x < d) ∧
    (u = 0 → v = 0 → d = 0 → False) := by
  let t := frame c side
  have ok : t.ok (inward c side) = true ∧
      [t.u,sm (-1) t.u,t.v,sm (-1) t.v,t.d].all
        (fun z => decide (translate (center c.x) z ∈ body (which c side))) = true :=
    Bool.and_eq_true_iff.mp (checked c hc side)
  have bd (z : V) (hz : z ∈ [t.u,sm (-1) t.u,t.v,sm (-1) t.v,t.d]) :
      ¬ f.val y < r * f.val (liftV z) := by
    have h := fail _ (of_decide_eq_true (List.all_eq_true.mp ok.2 z hz))
    rw [lift_plus,f.add,f.scale,f.add,md,ac (r * _),ac (r * f.val (liftV (center c.x))),
      shift] at h
    exact h
  have e (v : V) : r * f.val (liftV (sm (-1) v)) = -(r * f.val (liftV v)) := by
    rw [lift_sm,f.scale,ine,nm,io,mn]
  refine ⟨bd _ (by simp [t]), ?_, bd _ (by simp [t]), ?_, bd _ (by simp [t]),
    fun a b d => spans f t ok.1 (zeroOf hr a) (zeroOf hr b) (zeroOf hr d)⟩
  · rw [← e]
    exact bd _ (by simp [t])
  · rw [← e]
    exact bd _ (by simp [t])

theorem pyramid (c : Contact) (hc : c ∈ contacts) (side : Bool)
    (r : K) (hr : 0 < r) (y : Point K)
    (near : Lateral (frame c side) r y) (base : 0 < projectV (frame c side).h y) :
    Inside (which c side) r (plusV (timesV r (liftV (center c.x))) y) := by
  intro f
  apply Classical.byContradiction
  intro fail
  obtain ⟨u,u',v,v',d,live⟩ := enclosure c hc side r hr y f
    (fun z hz h => fail ⟨z,hz,h⟩)
  let t := frame c side
  have ok : t.ok (inward c side) = true := (Bool.and_eq_true_iff.mp (checked c hc side)).1
  have eq : projectV t.a y * (r * f.val (liftV t.u)) +
      projectV t.b y * (r * f.val (liftV t.v)) +
      projectV t.h y * (r * f.val (liftV t.d)) = ofZ t.det * r * f.val y := by
    rw [mlc _ r,mlc (projectV t.b y) r,mlc (projectV t.h y) r,← md,← md,
      reconstruct f t ok,← ma,mc r]
  have bu := pairBound near.1 u u'
  have bv := pairBound near.2 v v'
  have apex := nltMul (fun h => d (diffPos.mp h)) (fourPos base)
  obtain ⟨s,w⟩ := bothZero (nltAdd bu.1 bv.1) apex (balance _ _ _ _ _ _ _ _ eq)
  obtain ⟨l,k⟩ := bothZero bu.1 bv.1 s
  have a := bu.2 l
  have b := bv.2 k
  have e := zeroOf (fourPos base) w
  rw [a.2,nz,az] at e
  exact live a.1 b.1 e

theorem penetrate (c : Contact) (hc : c ∈ contacts) (side : Bool)
    (y : Point K) (near : Lateral (frame c side) (ofZ 1) y)
    (base : 0 < projectV (inward c side) y) :
    Inside (which c side) (ofZ 1) (plusV (liftV (center c.x)) y) := by
  have ok : (frame c side).ok (inward c side) = true :=
    (Bool.and_eq_true_iff.mp (checked c hc side)).1
  simp only [Frame.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
  have step : 0 < projectV (frame c side).h y := by
    rw [ok.1.1.1.2]
    have smul (a : Int) (n : V) : projectV (sm a n) y = ofZ a * projectV n y := by
      simp only [sm,projectV,im,ma,md]
    rw [smul]
    exact pos (ip ok.1.1.1.1.2) base
  simpa only [timesV,io] using pyramid c hc side (ofZ 1) (ip (by decide)) y near step

theorem lateral_zero {c : Contact} (hc : c ∈ contacts) (side : Bool) :
    Lateral (frame c side) (ofZ 1 : K) origin := by
  have ok : (frame c side).ok (inward c side) = true :=
    (Bool.and_eq_true_iff.mp (checked c hc side)).1
  simp only [Frame.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
  simp only [Lateral,Margin,projectV,origin,mz,az,nz,mc _ (ofZ 1),io]
  exact ⟨⟨ip ok.1.1.1.1.1,ip ok.1.1.1.1.1⟩,⟨ip ok.1.1.1.1.1,ip ok.1.1.1.1.1⟩⟩

end Lock
