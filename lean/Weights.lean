import Line
namespace Lock
open Line
variable {K : Type} [Line K]

theorem regroup (a b c d : K) : a+b+(c+d) = a+c+(b+d) := by rw [aa,aa,alc b]
theorem dropPair (a b : K) : a+b+(-a+b) = b+b := by rw [regroup,an,za]
theorem pairEq (w a x u : K) :
    (w+a)*(u + -x) + (w + -a)*(-u + -x) =
    (a*u + w*(-x)) + (a*u + w*(-x)) := by
  have e : -a * (-u + -x) = a*u + -(a*(-x)) := by
    rw [nm,md,na,mn a u,nn]
  rw [dm,dm,regroup,← md,dropPair,e,md,md a,regroup (a*u),an,az,ac,regroup]

def four (x : K) := (x+x)+(x+x)
theorem fourAdd (x y : K) : four (x+y) = four x + four y := by
  unfold four
  rw [regroup x y x y,regroup]
theorem fourPos {x : K} (hx : 0 < x) : 0 < four x := by
  have step {y : K} (h : 0 < y) : 0 < y+y := by
    have e := (shift _ _ y).mpr h
    rw [za] at e
    exact tr h e
  exact step (step hx)

def pairSum (w a x u : K) := (w+(a+a))*(u + -x) + (w + -(a+a))*(-u + -x)

/-- Four base weights w±2a and w±2b, and the apex weight 4h. -/
theorem balance (r a b h x u v z : K)
    (eq : a*u + b*v + h*z = r*x) :
    pairSum (r + -h) a x u + pairSum (r + -h) b x v + four h * (z + -x) = 0 := by
  unfold pairSum
  rw [pairEq,pairEq,dm a,dm b,regroup (a*u+a*u),regroup (b*v+b*v),regroup]
  have g : four h * (z + -x) = four (h*z) + four (h*(-x)) := by
    rw [← fourAdd,← md]
    simp only [four,dm]
  rw [g]
  change four (a*u) + four (b*v) + four ((r + -h)*(-x)) +
    (four (h*z) + four (h*(-x))) = 0
  rw [regroup,← fourAdd,← fourAdd,eq,← fourAdd,← dm,aa r,ac (-h),an,az,← fourAdd,
    mn,an]
  simp only [four,az]

theorem bothZero {x y : K} (a : ¬ 0 < x) (b : ¬ 0 < y) (e : x+y = 0) :
    x = 0 ∧ y = 0 := by
  have t : y = -x := cancelR (z := x) (by rw [ac y,e,ac (-x),an])
  rcases tri 0 x with h|h|h
  · exact (a h).elim
  · rw [t,← h,nz]
    exact ⟨rfl,rfl⟩
  · rw [t] at b
    exact (b (negPos.mpr h)).elim

/-- The four strict inequalities hold throughout a neighbourhood of zero. -/
def Margin (w a : K) := 0 < w+(a+a) ∧ 0 < w + -(a+a)

theorem pairBound {w a x u : K} (hw : Margin w a)
    (l : ¬ x < u) (r : ¬ x < -u) :
    (¬ 0 < pairSum w a x u) ∧ (pairSum w a x u = 0 → u = 0 ∧ x = 0) := by
  have s := nltMul (fun h => l (diffPos.mp h)) hw.1
  have t := nltMul (fun h => r (diffPos.mp h)) hw.2
  refine ⟨nltAdd s t,fun e => ?_⟩
  obtain ⟨p,q⟩ := bothZero s t e
  have left := zeroOf hw.1 p
  have right := zeroOf hw.2 q
  have eq : u = -u := cancelR (left.trans right.symm)
  have zu := twice (x := u) ((congrArg (u+·) eq).trans (an u))
  rw [zu,za] at left
  exact ⟨zu,by rw [← nn x,left,nz]⟩

end Lock
