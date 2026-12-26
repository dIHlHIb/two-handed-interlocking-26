import Isolation
namespace Lock
open Line
variable {T K : Type} [Line K]

/-- Only this fragment of connectedness and scalar continuity is needed.
    Take Open to be the opens of a connected time interval and C the
    continuous scalar functions on it. -/
structure Time (T K : Type) [Line K] where
  Open : (T → Prop) → Prop
  C : (T → K) → Prop
  full : Open (fun _ => True)
  inter {p q} : Open p → Open q → Open (fun t => p t ∧ q t)
  union {p q} : Open p → Open q → Open (fun t => p t ∨ q t)
  connected (p : T → Prop) : Open p → Open (fun t => ¬ p t) → ∀ a, p a → ∀ b, p b
  const (k : K) : C (fun _ => k)
  add {f g} : C f → C g → C (fun t => f t + g t)
  neg {f} : C f → C (fun t => -f t)
  mul {f g} : C f → C g → C (fun t => f t * g t)
  positive {f} : C f → Open (fun t => 0 < f t)

variable (I : Time T K)
def Coordinates (x : T → Point K) :=
  I.C (fun t => (x t).x) ∧ I.C (fun t => (x t).y) ∧ I.C (fun t => (x t).z)

/-- Squared quaternion entries are affine functions of rotation diagonals.
    The other observables are translations and displacements of integer
    points under the pose and its inverse. All are independent of sign. -/
structure Continuous (m : T → Pose K) : Prop where
  scalar : I.C (fun t => (m t).w * (m t).w)
  vector : Coordinates I (fun t => ⟨(m t).q.x * (m t).q.x,
    (m t).q.y * (m t).q.y,(m t).q.z * (m t).q.z⟩)
  translation : Coordinates I (fun t => (m t).t)
  displacement (b : Bool) (p : V) :
    Coordinates I (fun t => delta (m t) b (ofZ 1) (liftV p))

theorem Time.replace {p q : T → Prop} (o : I.Open p) (e : ∀ t, p t ↔ q t) : I.Open q := by
  rwa [← funext (fun t => propext (e t))]

theorem Time.finite {α : Type} (l : List α) (p : α → T → Prop)
    (op : ∀ a, I.Open (p a)) : I.Open (fun t => ∀ a ∈ l, p a t) := by
  induction l with
  | nil => simpa using I.full
  | cons a l ih =>
    exact I.replace (I.inter (op a) ih) (by intro t; simp)

theorem Time.bool (p : Bool → T → Prop) (op : ∀ b, I.Open (p b)) :
    I.Open (fun t => ∀ b, p b t) := by
  apply I.replace (I.inter (op false) (op true))
  intro t
  exact ⟨fun h b => by cases b; exact h.1; exact h.2, fun h => ⟨h false,h true⟩⟩

theorem Time.square {f : T → K} (h : I.C (fun t => f t * f t)) :
    I.Open (fun t => f t ≠ 0) := by
  apply I.replace (I.positive h)
  intro t
  exact ⟨fun e a => by rw [a,mz] at e; exact ir _ e,fun a => sq a⟩

theorem Time.measure {x : T → Point K} (h : Coordinates I x) (n : V) :
    I.C (fun t => projectV n (x t)) :=
  I.add (I.add (I.mul (I.const _) h.1) (I.mul (I.const _) h.2.1)) (I.mul (I.const _) h.2.2)

theorem Time.margin {w a : T → K} (h : I.C w) (k : I.C a) :
    I.Open (fun t => Margin (w t) (a t)) :=
  I.inter (I.positive (I.add h (I.add k k))) (I.positive (I.add h (I.neg (I.add k k))))

theorem open_near {m : T → Pose K} (c : Continuous I m) :
    I.Open (fun t => Near (m t)) := by
  refine I.inter (I.square (f := fun t => (m t).w) c.scalar) ?_
  apply I.finite contacts (fun a t => ∀ r b : Bool,
    Lateral (frame a r) (ofZ 1) (atPatch (m t) b a))
  intro a
  apply I.bool (fun r t => ∀ b : Bool, Lateral (frame a r) (ofZ 1) (atPatch (m t) b a))
  intro r
  apply I.bool (fun b t => Lateral (frame a r) (ofZ 1) (atPatch (m t) b a))
  intro b
  have d := c.displacement b (center a.x)
  have w := I.add (I.const (ofZ (frame a r).det * ofZ 1))
    (I.neg (I.measure d (frame a r).h))
  exact I.inter (I.margin w (I.measure d (frame a r).a))
    (I.margin w (I.measure d (frame a r).b))

theorem point_ne (x : Point K) :
    (x.x ≠ 0 ∨ x.y ≠ 0 ∨ x.z ≠ 0) ↔ x ≠ origin := by
  constructor
  · rintro h rfl
    simp [origin] at h
  · intro h
    by_cases a : x.x = 0
    · by_cases b : x.y = 0
      · exact .inr (.inr fun d => h (by cases x; simp_all [origin]))
      · exact .inr (.inl b)
    · exact .inl a

theorem open_away {m : T → Pose K} (c : Continuous I m) :
    I.Open (fun t => ¬ Home (m t)) := by
  have a := c.vector
  have b := c.translation
  have left := I.union (I.square (f := fun t => (m t).q.x) a.1)
    (I.union (I.square (f := fun t => (m t).q.y) a.2.1)
      (I.square (f := fun t => (m t).q.z) a.2.2))
  have right := I.union (I.square (f := fun t => (m t).t.x) (I.mul b.1 b.1))
    (I.union (I.square (f := fun t => (m t).t.y) (I.mul b.2.1 b.2.1))
      (I.square (f := fun t => (m t).t.z) (I.mul b.2.2 b.2.2)))
  apply I.replace (I.union left right)
  intro t
  rw [point_ne,point_ne,Home]
  exact ⟨fun h e => h.elim (· e.1) (· e.2), fun h =>
    Classical.or_iff_not_imp_left.mpr (fun e g => h ⟨Classical.byContradiction e,g⟩)⟩

/-- A continuous admissible relative motion is pointwise the identity. -/
theorem immobile (s : Side) (split : Proper s) (m : T → Pose K) (c : Continuous I m)
    (rigid : ∀ t, UnitPose (m t)) (safe : ∀ t, Free s (m t))
    (a : T) (initial : Home (m a)) (t : T) : Home (m t) := by
  have o : I.Open (fun b => Home (m b)) :=
    I.replace (open_near I c) fun b => ⟨isolation s split _ (safe b),home_near (rigid b)⟩
  exact I.connected _ o (open_away I c) a initial t

theorem two_hands (s : Side) (split : Proper s) (m : T → Pose K) (c : Continuous I m)
    (rigid : ∀ t, UnitPose (m t)) (safe : ∀ t, Free s (m t))
    (a : T) (initial : Home (m a)) (t : T) (b : Bool) (d : K) (p : Point K) :
    act (m t) b d p = p :=
  home_act _ (immobile I s split m c rigid safe a initial t) b d p
end Lock
