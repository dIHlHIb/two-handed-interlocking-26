import Approach
namespace Lock
open Line
variable {K : Type} [Line K]

theorem plus_combine (a b : K) (x y z w : Point K) :
    plusV (combine a b x y) (combine a b z w) =
    combine a b (plusV x z) (plusV y w) := by
  simp only [plusV,combine,timesV,md,aa,ac,alc]

theorem times_blend (a b r s : K) (x : Point K) :
    timesV (blend a b r s) x = combine a b (timesV r x) (timesV s x) := by
  simp only [timesV,blend,combine,plusV,dm,ma]

theorem wedge_combine (a b : K) (u x y : Point K) :
    wedge u (combine a b x y) = combine a b (wedge u x) (wedge u y) := by
  simp only [wedge,combine,plusV,timesV,md,mn,na,ma,mc,mlc,aa,ac,alc]

theorem minus_combine (a b : K) (x y : Point K) :
    minusV (combine a b x y) = combine a b (minusV x) (minusV y) := by
  simp only [minusV,combine,plusV,timesV,mn,na]

theorem act_blend (m : Pose K) (forward : Bool) (a b r s : K) (x y : Point K) :
    act m forward (blend a b r s) (combine a b x y) =
      combine a b (act m forward r x) (act m forward s y) := by
  cases forward <;>
    simp only [act,delta,bend,symmetric,twiceV,Bool.false_eq_true,if_true,if_false,
      times_blend,wedge_combine,minus_combine,plus_combine]

/-- The actual collision predicate tests open interiors on BOTH sides.
    Neither touching nor a gap of zero is excluded. -/
def Free (s : Side) (m : Pose K) :=
  ∀ i j, i < 26 → j < 26 → s i ≠ s j →
    ∀ r : K, 0 < r → ∀ p, Inside i r p → ¬ Inside j r (act m (s i) r p)

theorem free_of_allowed {s : Side} {m : Pose K} (h : Allowed s m) : Free s m :=
  fun i j hi hj ne r hr p hp => h i j hi hj ne r hr p (inside_hull hp)

theorem no_crossing {s : Side} {m : Pose K} (safe : Free s m)
    {i : Nat} (hi : i < 26) (c : Contact) (hc : c ∈ contacts)
    (src : c.i = i ∨ c.j = i) (r : Bool) (hj : which c r < 26)
    (cut : s i ≠ s (which c r))
    (near : Lateral (frame c r) (ofZ 1) (atPatch m (s i) c)) :
    ¬ 0 < projectV (inward c r) (atPatch m (s i) c) := by
  intro e
  let t := frame c r
  have ok : t.ok (inward c r) = true :=
    (Bool.and_eq_true_iff.mp (checked c hc r)).1
  simp only [Frame.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
  have base : 0 < projectV t.h (atPatch m (s i) c) := by
    rw [ok.1.1.1.2]
    have smul (k : Int) (n : V) (p : Point K) :
        projectV (sm k n) p = ofZ k * projectV n p := by simp only [sm,projectV,im,ma,md]
    rw [smul]
    exact pos (ip ok.1.1.1.1.2) e
  obtain ⟨q,hq⟩ := solid K i hi
  let p : Point K := liftV (center c.x)
  let z := act m (s i) (ofZ 2) q
  let y := plusV z (minusV (timesV (ofZ 2) p))
  obtain ⟨a,b,ha,hb,l,h⟩ := perturb_pyramid t (ofZ 1) (ofZ 2) _ y near base
  have h1 : (0 : K) < ofZ 1 := ip (by decide)
  have h2 : (0 : K) < ofZ 2 := ip (by decide)
  have hr : (0 : K) < blend a b (ofZ 1) (ofZ 2) := pos_add (pos ha h1) (pos hb h2)
  have hit := pyramid c hc r _ hr _ l h
  apply safe _ _ hi hj cut _ hr _ (blend_inside h1 h2 (center_mem hc src) hq ha hb)
  rw [act_blend]
  have recover : plusV (timesV (ofZ 2) p) y = z := by
    have g (x v : K) : x + (v + -x) = v := by rw [alc,an,az]
    simp only [y,plusV,minusV,g]
  change Inside _ _ (plusV (timesV _ p) (combine a b _ y)) at hit
  rw [times_blend,plus_combine,recover,show timesV (ofZ 1) p = p by
    simp only [timesV,io]] at hit
  exact hit
end Lock
