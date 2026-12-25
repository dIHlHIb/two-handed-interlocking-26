import Complete
import Checks

namespace Lock

/-- Theorem 1(a), in the six coordinates of Section III. Body labels
    outside 0 through 25 have no effect on the test. -/
theorem rigidity {G : Type} (S : Scalars G) (s : Side) (v : List G)
    (split : Proper s) (size : v.length = 6) (allowed : Respects S contacts s v) :
    ∀ x ∈ v, x = S.z :=
  all_sides S complete s v split size allowed

/-- Nontrivial split from the figure, including all hypotheses. -/
theorem example_split :
    let s : Side := fun i => decide (i ≤ 12)
    let v : List Int := [0,0,0,0,0,0]
    Proper s ∧ v.length = 6 ∧ Respects integers contacts s v := by
  refine ⟨⟨13, by decide, by decide⟩, rfl, ?_⟩
  intro c _ _
  rw [dot_tail integers _ (by simp [Still, integers])]
  exact integers.zeroLe

theorem generators (i : Nat) (hi : i < 26) :
    (body i).length = 60 ∧ ∃ c ∈ contacts, c.i = i ∨ c.j = i := by
  have h := List.all_eq_true.mp bodies_ok i (List.mem_range.mpr hi)
  simpa [bodyOK, List.any_eq_true] using h

theorem contact_planes (c : Contact) (hc : c ∈ contacts) :
    c.i < c.j ∧ c.j < 26 ∧ c.n ≠ ⟨0,0,0⟩ ∧
    (∀ p ∈ patch c.x c.n, p ∈ body c.i ∧ p ∈ body c.j ∧ inner p c.n = plane c) ∧
    (∀ p ∈ body c.i, inner p c.n ≤ plane c) ∧
    (∃ p ∈ body c.i, inner p c.n < plane c) ∧
    (∀ p ∈ body c.j, plane c ≤ inner p c.n) ∧
    (∃ p ∈ body c.j, plane c < inner p c.n) := by
  have h := List.all_eq_true.mp contacts_ok c hc
  simp only [contactOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, and_assoc] at h
  obtain ⟨a,b,d,e,f,g,j,k⟩ := h
  exact ⟨a,b,d,fun p hp => ⟨(shared c hc p hp).1, (shared c hc p hp).2, e p hp⟩,
    f,g,j,k⟩

theorem strict_planes (i j : Nat) (n : V) (h : (i,j,n) ∈ separators) :
    n ≠ ⟨0,0,0⟩ ∧ ∃ z, (∀ p ∈ body i, inner p n ≤ z) ∧ (∀ p ∈ body j, z < inner p n) := by
  have a := List.all_eq_true.mp separators_ok _ h
  simp only [strictOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc] at a
  exact ⟨a.2.2.1, high i n, a.2.2.2⟩

/-- For every pair a nonzero separating normal and an integer threshold. -/
theorem separation (i j : Nat) (lt : i < j) (bound : j < 26) :
    ∃ n : V, n ≠ ⟨0,0,0⟩ ∧ ∃ z, (∀ p ∈ body i, inner p n ≤ z) ∧
      (∀ p ∈ body j, z ≤ inner p n) := by
  have h := pair_list i j lt bound
  simp only [listed, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨c,hc,rfl,rfl⟩ | ⟨⟨a,b,n⟩,hn,e,f⟩
  · obtain ⟨_,_,nz,_,l,_,r,_⟩ := contact_planes c hc
    exact ⟨c.n,nz,plane c,l,r⟩
  · change a = i at e
    change b = j at f
    subst a b
    obtain ⟨nz,z,l,r⟩ := strict_planes i j n hn
    exact ⟨n,nz,z,l,fun p hp => Int.le_of_lt (r p hp)⟩

/-- Strict velocity at every generating point on each remaining contact
    plane, with the normal sign chosen outward from k. -/
theorem removal (d : Nat) (hd : d < 26) :
    ∃ k, k < 26 ∧ k ≠ d ∧ ∃ v w : V, ∀ c ∈ contacts,
    c.i ≠ d → c.j ≠ d → (c.i = k ∨ c.j = k) →
    ∀ p ∈ body k, inner p c.n = plane c →
      (if c.i = k then 1 else -1) * (inner c.n v + inner (cross p c.n) w) < 0 := by
  obtain ⟨⟨a,k,v,w⟩,hm,e⟩ := motion_list d hd
  change a = d at e
  subst a
  have ok := List.all_eq_true.mp motions_ok _ hm
  simp only [motionOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  refine ⟨k,ok.1.1,ok.1.2,v,w,?_⟩
  intro c hc hi hj hk p hp eq
  have h := ok.2 c hc
  rw [if_pos hk] at h
  have pos := List.all_eq_true.mp h p hp
  unfold loosens at pos
  rw [if_pos ⟨hi,hj,hk,eq⟩] at pos
  by_cases a : c.i = k <;> simp [a] at pos ⊢ <;> omega

theorem sizes : contacts.length = 113 ∧ separators.length = 212 ∧ extra.length = 34 ∧
    motions.length = 26 ∧ 2^25 - 1 = 33554431 := by decide +kernel

end Lock
