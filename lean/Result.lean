import Motion
namespace Lock
open Line

/-- An indiscrete two-point time space. All continuous scalars are constant. -/
def twoTimes : Time Bool Int where
  Open p := ∀ a b, p a ↔ p b
  C f := ∀ a b, f a = f b
  full _ _ := Iff.rfl
  inter h k a b := and_congr (h a b) (k a b)
  union h k a b := or_congr (h a b) (k a b)
  connected _ h _ a e b := (h a b).mp e
  const _ _ _ := rfl
  add h k a b := by dsimp only; rw [h a b,k a b]
  neg h a b := by dsimp only; rw [h a b]
  mul h k a b := by dsimp only; rw [h a b,k a b]
  positive h a b := by dsimp only; rw [h a b]

/-- All hypotheses of isolation and of continuous immobility together. -/
theorem motion_example :
    let s : Side := fun i => decide (i ≤ 12)
    let m := fun _ : Bool => start Int
    Proper s ∧ Continuous twoTimes m ∧ Home (m false) ∧
    ∀ t, UnitPose (m t) ∧ Free s (m t) ∧ Near (m t) := by
  intro s m
  obtain ⟨u,h,f,n⟩ := start_ok Int s
  have coord (x : Point Int) : Coordinates twoTimes (fun _ => x) :=
    ⟨twoTimes.const _,twoTimes.const _,twoTimes.const _⟩
  exact ⟨⟨13, by decide, by decide⟩,
    ⟨twoTimes.const _,coord origin,coord origin,fun b p => coord (delta (start Int) b (ofZ 1) (liftV p))⟩,h,
    fun _ => ⟨u,free_of_allowed f,n⟩⟩

/-- The explicit 26 solids, initial feasibility, isolation and the
    conclusion for connected continuous time, with lengths unscaled. -/
theorem assembly {K T : Type} [Line K] (I : Time T K)
    (s : Side) (cut : ∃ i, i < 26 ∧ s i ≠ s 3) :
    (∀ i, i < 26 → (body i).length = 60 ∧ ∃ p : Point K, Inside i (ofZ 2) p) ∧
    Free s (start K) ∧
    (∀ m : Pose K, UnitPose m → Free s m → (Near m ↔ Home m)) ∧
    (∀ m : T → Pose K, Continuous I m → (∀ t, UnitPose (m t)) →
      (∀ t, Free s (m t)) → ∀ a, Home (m a) →
      ∀ t b p, act (m t) b (ofZ 1) p = timesV (ofZ 1) p) := by
  refine ⟨fun i hi => ⟨(generators i hi).1,solid K i hi⟩,
    free_of_allowed (start_ok K s).2.2.1,fun m u f => ⟨isolation s cut m f,home_near u⟩,?_⟩
  intro m c rigid safe a initial t b p
  rw [two_hands I s cut m c rigid safe a initial t b]
  simp only [timesV,io]
end Lock
