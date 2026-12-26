import Collision

namespace Lock
open Line
variable {K : Type} [Line K]

/-- Finite open tests. The scalar quaternion coordinate excludes half
    turns. Both senses of motion are tested in both lateral pyramids. -/
def Near (m : Pose K) :=
  m.w ≠ 0 ∧ ∀ c ∈ contacts, ∀ r b : Bool,
    Lateral (frame c r) (ofZ 1) (atPatch m b c)

theorem home_near {m : Pose K} (unit : UnitPose m) (h : Home m) : Near m := by
  constructor
  · intro e
    have t : (0 : K) = ofZ 1 := by
      simpa only [UnitPose,e,h.1,norm2,origin,mz,az] using unit
    exact ir _ (t ▸ ip (K := K) (show (0:Int) < 1 by decide) : ofZ 1 < (ofZ 1 : K))
  intro c hc r b
  rw [atPatch,delta_home m h]
  exact lateral_zero hc r

theorem contact_test {s : Side} {m : Pose K} (allowed : Free s m) (near : Near m)
    (c : Contact) (hc : c ∈ contacts) (crosses : s c.i ≠ s c.j) :
    (¬ 0 < projectV c.n (atPatch m (s c.i) c)) ∧
    (¬ 0 < -projectV c.n (atPatch m (s c.j) c)) := by
  obtain ⟨lt,hj,_⟩ := contact_planes c hc
  have hi := Nat.lt_trans lt hj
  constructor
  · exact no_crossing allowed hi c hc (.inl rfl) true hj crosses (near.2 c hc true _)
  · intro e
    have h : inward c false = oppV c.n := by simp [inward,sm,oppV]
    rw [← project_opp,← h] at e
    exact no_crossing allowed hj c hc (.inr rfl) false hi (Ne.symm crosses)
      (near.2 c hc false _) e

theorem exact_cone {s : Side} {m : Pose K} (allowed : Free s m) (near : Near m) :
    Respects (system K) contacts s (screw m) := by
  intro c hc cross
  have t := contact_test allowed near c hc cross
  rw [screw_row]
  have e := nltAdd t.1 t.2
  cases a : s c.i <;> cases b : s c.j <;> simp [a,b] at cross e ⊢
  · exact e
  · exact e

theorem no_spin {m : Pose K} (w : m.w ≠ 0) {x : K}
    (e : ofZ 1000000 * ((m.w*x + m.w*x) + (m.w*x + m.w*x)) = 0) : x = 0 := by
  have h := twice (twice (zeroOf (ip (by decide)) e))
  exact zeroOf (sq w) (by rw [ma,h,mz])

theorem no_screw {m : Pose K} (w : m.w ≠ 0) (e : Still (system K) (screw m)) :
    Home m := by
  simp only [Still,screw,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,
    and_true,system] at e
  obtain ⟨a,b,c,x,y,z,_⟩ := e
  have done : m.q = origin := by
    have i : m.q.x = 0 := no_spin w x
    have j : m.q.y = 0 := no_spin w y
    have k : m.q.z = 0 := no_spin w z
    rw [← show Point.mk m.q.x m.q.y m.q.z = m.q from rfl,i,j,k]
    rfl
  refine ⟨done,?_⟩
  simp only [drift,rotate,bend,symmetric,wedge,spin,twiceV,done,origin,
    plusV,timesV,minusV,zm,mz,az,nz,Bool.false_eq_true,if_false] at a b c
  rw [← show Point.mk m.t.x m.t.y m.t.z = m.t from rfl,twice a,twice b,twice c]
  rfl

/-- Theorem 1(b) in quaternion coordinates. The implication even works
    without using normalization in the punctured chart. -/
theorem isolation (s : Side) (split : Proper s) (m : Pose K)
    (allowed : Free s m) (near : Near m) : Home m :=
  no_screw near.1 (rigidity (system K) s (screw m) split rfl (exact_cone allowed near))

theorem allowed_home (s : Side) (m : Pose K) (h : Home m) : Allowed s m := by
  intro i j hi hj ne d hd p hp
  rw [home_act m h]
  exact disjoint i j hi hj (fun e => ne (congrArg s e)) d hd p hp

theorem start_ok (K : Type) [Line K] (s : Side) :
    UnitPose (start K) ∧ Home (start K) ∧ Allowed s (start K) ∧ Near (start K) := by
  have h : Home (start K) := ⟨rfl,rfl⟩
  have u : UnitPose (start K) := by simp only [UnitPose,start,norm2,origin,mz,az,io]
  exact ⟨u,h,allowed_home s _ h,home_near u h⟩
end Lock
