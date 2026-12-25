import Cone
namespace Lock

structure V where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

def cross (u v : V) : V :=
  ⟨u.y*v.z-u.z*v.y, u.z*v.x-u.x*v.z, u.x*v.y-u.y*v.x⟩

structure Contact where
  i : Nat
  j : Nat
  x : V
  n : V

/-- At P = 10^6 x the last three velocity coordinates are 10^6 times
    angular velocity. True means body i moves. -/
def row (c : Contact) (b : Bool) : Row :=
  let m := cross c.x c.n
  let r := [c.n.x, c.n.y, c.n.z, m.x, m.y, m.z]
  if b then r else r.map (-·)

abbrev Side := Nat → Bool
def Proper (s : Side) := ∃ i, i < 26 ∧ s i ≠ s 3
variable {G : Type} (S : Scalars G)

def Respects (cs : List Contact) (s : Side) (v : List G) :=
  ∀ c ∈ cs, s c.i ≠ s c.j → S.le0 (dot S (row c (s c.i)) v)

abbrev Cut := Nat → Option Bool
def setSide (p : Cut) (i : Nat) (b : Bool) : Cut :=
  fun j => if i = j then some b else p j

def Follows (s : Side) (p : Cut) := ∀ i b, p i = some b → s i = b
def root : Cut := setSide (fun _ => none) 3 true

def fetch (cs : List Contact) (p : Cut) (id : Nat) : Option Row := do
  let c ← cs[id]?
  let a ← p c.i
  let b ← p c.j
  if a = b then none else some (row c a)

theorem fetch_sound {cs : List Contact} {p : Cut} {s : Side} {v : List G}
    (hs : Follows s p) (hv : Respects S cs s v) (id : Nat) (r : Row)
    (h : fetch cs p id = some r) : S.le0 (dot S r v) := by
  unfold fetch at h
  cases e : cs[id]? with
  | none => simp [e] at h
  | some c =>
    cases f : p c.i with
    | none => simp [e, f] at h
    | some a =>
      cases g : p c.j with
      | none => simp [e, f, g] at h
      | some b =>
        by_cases ne : a = b
        · simp [e, f, g, ne] at h
        simp [e, f, g, ne] at h
        have h1 := hs _ _ f
        have h2 := hs _ _ g
        have t := hv c (List.mem_of_getElem? e) (by rwa [h1, h2])
        rwa [h1, h] at t

/-- A leaf stores the seven contact indices and the elimination choices.
    The only leaf needing no contact is the all-moving assignment. -/
inductive Tree where
  | trivial
  | leaf (ids : List Nat) (choices : Nat)
  | fork (i : Nat) (yes no : Tree)

def check (cs : List Contact) (p : Cut) : Tree → Bool
  | .trivial => (List.range 26).all fun i => p i == some true
  | .leaf ids w =>
    let rs := ids.filterMap (fetch cs p)
    decide (rs.length = 7) && blocks rs w 6
  | .fork i l r => check cs (setSide p i true) l && check cs (setSide p i false) r

def Covered (cs : List Contact) (p : Cut) :=
  ∀ {G : Type} (S : Scalars G) (s : Side) (v : List G), Follows s p →
    Proper s → v.length = 6 → Respects S cs s v → Still S v

theorem join {cs : List Contact} {p : Cut} (i : Nat)
    (l : Covered cs (setSide p i true)) (r : Covered cs (setSide p i false)) :
    Covered cs p := by
  intro G S s v follows
  have ext : Follows s (setSide p i (s i)) := by
    intro j b h
    by_cases e : i = j
    · subst j
      simpa [setSide] using h
    · exact follows _ _ (by simpa [setSide, e] using h)
  cases e : s i
  · rw [e] at ext
    exact r S s v ext
  · rw [e] at ext
    exact l S s v ext

theorem sound {cs : List Contact} {p : Cut} (t : Tree) (ok : check cs p t = true) :
    Covered cs p := by
  induction t generalizing p with
  | trivial =>
    intro G S s v hs split
    rcases split with ⟨i, hi, hne⟩
    have all := List.all_eq_true.mp ok
    have move (k : Nat) (hk : k < 26) : s k = true :=
      hs _ _ (eq_of_beq (all k (List.mem_range.mpr hk)))
    exact (hne ((move i hi).trans (move 3 (by decide)).symm)).elim
  | leaf ids w =>
    intro G S s v hs _ len hv
    simp only [check, Bool.and_eq_true] at ok
    apply blocks_sound S (ids.filterMap (fetch cs p)) w v (by rw [len]; exact ok.2)
    intro r hr
    obtain ⟨id, _, e⟩ := List.mem_filterMap.mp hr
    exact fetch_sound S hs hv id r e
  | fork i l r hl hr =>
    simp only [check, Bool.and_eq_true] at ok
    exact join i (hl ok.1) (hr ok.2)

theorem flip_dot (r : Row) (v : List G) :
    dot S r (v.map S.neg) = dot S (r.map (-·)) v := by
  induction v generalizing r with
  | nil => rfl
  | cons x xs ih =>
    cases r with
    | nil => simp [dot, hd, List.headD, S.zMul, ih]
    | cons a as => simp [dot, hd, List.headD, S.opposite, ih]

theorem all_sides {cs : List Contact} (ok : Covered cs root)
    (s : Side) (v : List G) (proper : Proper s) (len : v.length = 6)
    (h : Respects S cs s v) : Still S v := by
  have follows (t : Side) (a : t 3 = true) : Follows t root := by
    intro i b e
    by_cases k : 3 = i
    · subst i
      simpa [root, setSide, a] using e
    · simp [root, setSide, k] at e
  cases e : s 3 with
  | true => exact ok S s v (follows s e) proper len h
  | false =>
    let t : Side := fun i => !(s i)
    have pr : Proper t := by
      obtain ⟨k,hk,ne⟩ := proper
      exact ⟨k,hk, by simpa [t] using ne⟩
    have rh : Respects S cs t (v.map S.neg) := by
      intro c hc ne
      have orig := h c hc (by simpa [t] using ne)
      rw [flip_dot]
      cases he : s c.i <;> simpa [row, t, he] using orig
    have st := ok S t _ (follows t (by simp [t,e])) pr (by simpa using len) rh
    intro x hx
    exact S.negInj _ (st _ (List.mem_map_of_mem hx))

end Lock
