import Cone

namespace Lock

/-- Ordered arithmetic for homogeneous coordinates. Division is never used.
    The integer map specifies the units of the generator tables. -/
class Line (K : Type) extends Add K, Mul K, Neg K, Zero K, LT K where
  ofZ : Int → K
  az (x : K) : x + 0 = x
  ac (x y : K) : x + y = y + x
  aa (x y z : K) : x + y + z = x + (y + z)
  an (x : K) : x + -x = 0
  mz (x : K) : x * 0 = 0
  mc (x y : K) : x * y = y * x
  ma (x y z : K) : x * y * z = x * (y * z)
  md (x y z : K) : x * (y + z) = x * y + x * z
  mn (x y : K) : x * -y = -(x * y)
  iz : ofZ 0 = 0
  io (x : K) : ofZ 1 * x = x
  ia (x y : Int) : ofZ (x+y) = ofZ x + ofZ y
  im (x y : Int) : ofZ (x*y) = ofZ x * ofZ y
  ine (x : Int) : ofZ (-x) = -ofZ x
  ip {x : Int} : 0 < x → 0 < ofZ x
  ir (x : K) : ¬ x < x
  tr {x y z : K} : x < y → y < z → x < z
  tri (x y : K) : x < y ∨ x = y ∨ y < x
  shift (x y z : K) : x + z < y + z ↔ x < y
  pos {x y : K} : 0 < x → 0 < y → 0 < x * y
  sq {x : K} : x ≠ 0 → 0 < x * x

instance intLine : Line Int where
  ofZ := id
  az := Int.add_zero
  ac := Int.add_comm
  aa := Int.add_assoc
  an := by intros; omega
  mz := Int.mul_zero
  mc := Int.mul_comm
  ma := Int.mul_assoc
  md := Int.mul_add
  mn := Int.mul_neg
  iz := rfl
  io := Int.one_mul
  ia _ _ := rfl
  im _ _ := rfl
  ine _ := rfl
  ip h := h
  ir := Int.lt_irrefl
  tr := Int.lt_trans
  tri := by intros; omega
  shift := by intros; omega
  pos := Int.mul_pos
  sq := by
    intro x h
    by_cases a : 0 < x
    · exact Int.mul_pos a a
    · exact Int.mul_pos_of_neg_of_neg (by omega) (by omega)

namespace Line
variable {K : Type} [Line K]

theorem za (x : K) : 0 + x = x := by rw [ac,az]
theorem zm (x : K) : 0 * x = 0 := by rw [mc,mz]
theorem alc (x y z : K) : x + (y + z) = y + (x + z) := by rw [← aa, ac x y, aa]
theorem mlc (x y z : K) : x * (y * z) = y * (x * z) := by rw [← ma, mc x y, ma]
theorem dm (x y z : K) : (x + y) * z = x*z + y*z := by rw [mc, md,mc z,mc z]
theorem nm (x y : K) : -x * y = -(x * y) := by rw [mc,mn,mc]
theorem cancelR {x y z : K} (h : x+z = y+z) : x = y := by
  have a := congrArg (fun t => t + -z) h
  simpa only [aa,an,az] using a
theorem nz : -(0 : K) = 0 := by rw [← za (-0 : K),an]
theorem nn (x : K) : - -x = x := cancelR (z := -x) (by rw [ac,an,an])
theorem na (x y : K) : -(x+y) = -x + -y := by
  apply cancelR (z := x+y)
  rw [ac,an,aa,alc (-y),← aa,ac (-x),an,ac (-y),an,az]

theorem negPos {x : K} : 0 < -x ↔ x < 0 := by
  rw [← shift _ _ x, za, ac (-x), an]
theorem diffPos {x y : K} : 0 < x + -y ↔ y < x := by
  rw [← shift _ _ y, za, aa, ac (-y), an, az]
theorem zeroOf {x y : K} (p : 0 < x) (h : x*y = 0) : y = 0 := by
  rcases tri 0 y with a|a|a
  · have t := pos p a
    rw [h] at t
    exact (ir _ t).elim
  · exact a.symm
  · have t := pos p (negPos.mpr a)
    rw [mn,h,nz] at t
    exact (ir _ t).elim
theorem twice {x : K} (h : x + x = 0) : x = 0 := by
  apply zeroOf (ip (K := K) (show (0:Int) < 1+1 by decide))
  rwa [ia,dm,io]
theorem nltAdd {a b : K} (h : ¬ 0 < a) (k : ¬ 0 < b) : ¬ 0 < a+b := by
  intro e
  rcases tri 0 a with t|t|t
  · exact h t
  · rw [← t,za] at e
    exact k e
  · have u := (shift _ _ b).mpr t
    rw [za] at u
    exact k (tr e u)
theorem nltMul {a b : K} (h : ¬ 0 < a) (k : 0 < b) : ¬ 0 < b*a := by
  intro e
  rcases tri 0 a with t|t|t
  · exact h t
  · rw [← t,mz] at e
    exact ir _ e
  · have u := pos k (negPos.mpr t)
    rw [mn,negPos] at u
    exact ir _ (tr e u)

def system (K : Type) [Line K] : Scalars K where
  z := 0
  add := (· + ·)
  mul a x := ofZ a * x
  neg := (-·)
  le0 x := ¬ 0 < x
  addZ := az
  zAdd := za
  mulZ _ := mz _
  zMul := by intro x; rw [iz,zm]
  plus := by intros; rw [ia,dm]
  dist := by intros; rw [md]
  assoc := by intros; rw [im,ma]
  shuffle := by intro a b c d; rw [aa,aa,alc b]
  opposite := by intros; rw [mn,ine,nm]
  negInj := by
    intro x h
    rw [← nn x,h,nz]
  zeroLe := ir _
  sumLe _ _ := nltAdd
  scaleLe := by
    intro a x ha h
    by_cases e : a = 0
    · rw [e,iz,zm]
      exact ir _
    exact nltMul h (ip (by omega))
  pin := by
    intro a b x ha hb h k
    rcases tri 0 x with t|t|t
    · exact (h (pos (ip ha) t)).elim
    · exact t.symm
    · have u := pos (ip (show 0 < -b by omega)) (negPos.mpr t)
      rw [ine,nm,mn,nn] at u
      exact (k u).elim
end Line
end Lock
