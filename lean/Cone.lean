import Std

/- Integer row elimination for the seven-contact test. -/
namespace Lock

/-- Only elementary laws of integer multiples in a linearly ordered additive
    group are needed. In particular the velocity coordinates need not be integral. -/
structure Scalars (G : Type) where
  z : G
  add : G → G → G
  mul : Int → G → G
  neg : G → G
  le0 : G → Prop
  addZ : ∀ x, add x z = x
  zAdd : ∀ x, add z x = x
  mulZ : ∀ a, mul a z = z
  zMul : ∀ x, mul 0 x = z
  plus : ∀ a b x, mul (a+b) x = add (mul a x) (mul b x)
  dist : ∀ a x y, mul a (add x y) = add (mul a x) (mul a y)
  assoc : ∀ a b x, mul (a*b) x = mul a (mul b x)
  shuffle : ∀ a b c d, add (add a b) (add c d) = add (add a c) (add b d)
  opposite : ∀ a x, mul a (neg x) = mul (-a) x
  negInj : ∀ x, neg x = z → x = z
  zeroLe : le0 z
  sumLe : ∀ x y, le0 x → le0 y → le0 (add x y)
  scaleLe : ∀ a x, 0 ≤ a → le0 x → le0 (mul a x)
  pin : ∀ a b x, 0 < a → b < 0 → le0 (mul a x) → le0 (mul b x) → x = z

def integers : Scalars Int where
  z := 0
  add := (· + ·)
  mul := (· * ·)
  neg := (-·)
  le0 := (· ≤ 0)
  addZ := Int.add_zero
  zAdd := Int.zero_add
  mulZ := Int.mul_zero
  zMul := Int.zero_mul
  plus := Int.add_mul
  dist := Int.mul_add
  assoc := Int.mul_assoc
  shuffle := by intros; omega
  opposite := by intros; simp [Int.neg_mul, Int.mul_neg]
  negInj := by intros; omega
  zeroLe := by decide
  sumLe := fun _ _ => Int.add_nonpos
  scaleLe := fun _ _ => Int.mul_nonpos_of_nonneg_of_nonpos
  pin := by
    intro a b x ha hb h k
    by_cases hp : 0 < x
    · have := Int.mul_pos ha hp
      omega
    by_cases hn : x < 0
    · have := Int.mul_pos_of_neg_of_neg hb hn
      omega
    omega

abbrev Row := List Int
abbrev Rows := List Row
def hd (r : Row) := r.headD 0

variable {G : Type} (S : Scalars G)

def dot (r : Row) : List G → G
  | [] => S.z
  | x :: xs => S.add (S.mul (hd r) x) (dot r.tail xs)

def Feasible (rs : Rows) (v : List G) := ∀ r ∈ rs, S.le0 (dot S r v)
def Still (v : List G) := ∀ x ∈ v, x = S.z

/-- Form a nonnegative linear combination of the tails after cancelling
    the first coordinate. No division, no bound on the size of products. -/
def mix (a b : Int) (r s : Row) : Nat → Row
  | 0 => []
  | n+1 => (a * hd r + b * hd s) :: mix a b r.tail s.tail n

theorem dot_mix (a b : Int) (r s : Row) (v : List G) :
    dot S (mix a b r s v.length) v =
      S.add (S.mul a (dot S r v)) (S.mul b (dot S s v)) := by
  induction v generalizing r s with
  | nil => simp [dot, S.mulZ, S.addZ]
  | cons x xs ih =>
    simp only [List.length_cons, mix, dot, List.tail_cons, ih]
    change S.add (S.mul (a * hd r + b * hd s) x) _ = _
    rw [S.plus, S.assoc, S.assoc, S.dist, S.dist, S.shuffle]

theorem cancel (r s : Row) (x : G) (v : List G)
    (ha : 0 < hd r) (hb : hd s ≤ 0)
    (hr : S.le0 (dot S r (x :: v))) (hs : S.le0 (dot S s (x :: v))) :
    S.le0 (dot S (mix (-hd s) (hd r) r.tail s.tail v.length) v) := by
  have h := S.sumLe _ _ (S.scaleLe (-hd s) _ (by omega) hr)
    (S.scaleLe (hd r) _ (by omega) hs)
  have e : -hd s * hd r + hd r * hd s = 0 := by
    rw [Int.neg_mul, Int.mul_comm (hd s)]
    omega
  rw [dot_mix]
  simp only [dot, S.dist] at h
  rw [S.shuffle, ← S.assoc, ← S.assoc, ← S.plus, e, S.zMul, S.zAdd] at h
  exact h

/-- Each six-bit digit specifies a pair of row indices in the current
    system. At dimension d take d pairs and recurse on the d new rows. -/
def pick (rs : Rows) (i : Nat) : Row := rs[i]?.getD []
def left (rs : Rows) (w : Nat) := pick rs (w % 8)
def right (rs : Rows) (w : Nat) := pick rs (w / 8 % 8)

def legal (rs : Rows) (w : Nat) : Nat → Bool
  | 0 => true
  | k+1 => decide (0 < hd (left rs w)) && decide (hd (right rs w) ≤ 0) &&
           legal rs (w/64) k

def project (rs : Rows) (w n : Nat) : Nat → Rows
  | 0 => []
  | k+1 =>
    let r := left rs w
    let s := right rs w
    mix (-hd s) (hd r) r.tail s.tail n :: project rs (w/64) n k

def blocks (rs : Rows) (w : Nat) : Nat → Bool
  | 0 => true
  | n+1 => decide (hd (right rs w) < 0) && legal rs w (n+1) &&
    blocks (project rs w n (n+1)) (w / 64^(n+1)) n

theorem picked {rs : Rows} {v : List G} (h : Feasible S rs v) (i : Nat) :
    S.le0 (dot S (pick rs i) v) := by
  unfold pick
  cases e : rs[i]? with
  | some r => exact h r (List.mem_of_getElem? e)
  | none =>
    change S.le0 (dot S [] v)
    suffices dot S [] v = S.z by rw [this]; exact S.zeroLe
    clear h
    induction v with
    | nil => rfl
    | cons x xs ih => simp [dot, hd, List.headD, ih, S.zMul, S.zAdd]

theorem project_sound {rs : Rows} {x : G} {v : List G}
    (h : Feasible S rs (x::v)) (w k : Nat) (ok : legal rs w k = true) :
    Feasible S (project rs w v.length k) v := by
  induction k generalizing w with
  | zero => simp [Feasible, project]
  | succ k ih =>
    simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at ok
    intro r hr
    simp only [project, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact cancel S _ _ _ _ ok.1.1 ok.1.2 (picked S h _) (picked S h _)
    · exact ih _ ok.2 r hr

theorem dot_tail (r : Row) {v : List G} (h : Still S v) : dot S r v = S.z := by
  induction v generalizing r with
  | nil => rfl
  | cons x xs ih =>
    simp only [Still, List.forall_mem_cons] at h
    rw [dot, h.1, S.mulZ, S.zAdd, ih _ h.2]

theorem blocks_sound (rs : Rows) (w : Nat) (v : List G)
    (ok : blocks rs w v.length = true) (h : Feasible S rs v) : Still S v := by
  induction v generalizing rs w with
  | nil => simp [Still]
  | cons x xs ih =>
    simp only [List.length_cons, blocks, Bool.and_eq_true, decide_eq_true_eq] at ok
    have tail := ih _ _ ok.2 (project_sound S h w _ ok.1.2)
    have side (i : Nat) : S.le0 (S.mul (hd (pick rs i)) x) := by
      have t := picked S h i
      rw [dot, dot_tail S _ tail, S.addZ] at t
      exact t
    have pos := ok.1.2
    simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at pos
    exact List.forall_mem_cons.mpr ⟨S.pin _ _ x pos.1.1 ok.1.1 (side _) (side _), tail⟩

end Lock
