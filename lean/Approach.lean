import Pose
import Solids
namespace Lock
open Line

variable {K : Type} [Line K]
def blend (a b x y : K) := a*x + b*y
def combine (a b : K) (x y : Point K) := plusV (timesV a x) (timesV b y)

theorem pos_add {x y : K} (h : 0 < x) (k : 0 < y) : 0 < x+y := by
  have e := (shift _ _ y).mpr h
  rw [za] at e
  exact tr k e

theorem blend_add (a b x y z w : K) :
    blend a b x y + blend a b z w = blend a b (x+z) (y+w) := by
  simp only [blend,md,aa,ac,alc]
theorem blend_mul (a b c x y : K) :
    c * blend a b x y = blend a b (c*x) (c*y) := by
  simp only [blend,md,ma,mc,mlc]
theorem blend_neg (a b x y : K) : -blend a b x y = blend a b (-x) (-y) := by
  simp only [blend,na,mn]

/-- Simultaneously preserve finitely many strict linear tests while
    adding a positive amount of an arbitrary second point. -/
theorem perturb (l : List (K × K)) (ok : ∀ p ∈ l, 0 < p.1) :
    ∃ a b : K, 0 < a ∧ 0 < b ∧ ∀ p ∈ l, 0 < blend a b p.1 p.2 := by
  induction l with
  | nil => exact ⟨ofZ 1,ofZ 1,ip (by decide),ip (by decide),by simp⟩
  | cons q l ih =>
    obtain ⟨x,y⟩ := q
    obtain ⟨hx,rest⟩ := List.forall_mem_cons.mp ok
    obtain ⟨a,b,ha,hb,h⟩ := ih rest
    change 0 < x at hx
    by_cases e : 0 < blend a b x y
    · exact ⟨a,b,ha,hb,List.forall_mem_cons.mpr ⟨e,h⟩⟩
    let c := ofZ 1 + -blend a b x y
    have hc : 0 < c := by
      rcases tri 0 (blend a b x y) with t|t|t
      · exact (e t).elim
      · unfold c
        rw [← t,nz,az]
        exact ip (by decide)
      · exact pos_add (ip (by decide)) (negPos.mpr t)
    have expand (u v : K) :
        blend (x*a+c) (x*b) u v = x * blend a b u v + c*u := by
      simp only [blend,dm,md,ma,aa,ac,alc]
    refine ⟨x*a+c,x*b,pos_add (pos hx ha) hc,pos hx hb,List.forall_mem_cons.mpr ⟨?_,?_⟩⟩
    · change 0 < blend _ _ x y
      rw [expand,mc c,← md,show blend a b x y + c = ofZ 1 by
        unfold c; rw [alc,an,az]]
      exact pos hx (ip (by decide))
    · intro p hp
      rw [expand]
      exact pos_add (pos hx (h p hp)) (pos hc (rest p hp))

theorem projection_blend (n : V) (a b : K) (x y : Point K) :
    projectV n (combine a b x y) = blend a b (projectV n x) (projectV n y) := by
  rw [combine,project_plus,project_times,project_times,blend]

theorem perturb_pyramid (t : Frame) (r s : K) (x y : Point K)
    (near : Lateral t r x) (h : 0 < projectV t.h x) :
    ∃ a b : K, 0 < a ∧ 0 < b ∧ Lateral t (blend a b r s) (combine a b x y) ∧
      0 < projectV t.h (combine a b x y) := by
  let w (d : K) (p : Point K) := ofZ t.det * d + -projectV t.h p
  let u (p : Point K) := projectV t.a p + projectV t.a p
  let v (p : Point K) := projectV t.b p + projectV t.b p
  let l := [(w r x + u x,w s y + u y),(w r x + -u x,w s y + -u y),
    (w r x + v x,w s y + v y),(w r x + -v x,w s y + -v y),
    (projectV t.h x,projectV t.h y)]
  have ok : ∀ p ∈ l, 0 < p.1 := by
    simp only [l,List.forall_mem_cons,List.not_mem_nil,false_implies]
    exact ⟨near.1.1,near.1.2,near.2.1,near.2.2,h,fun _ => trivial⟩
  obtain ⟨a,b,ha,hb,bds⟩ := perturb l ok
  simp only [l,List.forall_mem_cons] at bds
  refine ⟨a,b,ha,hb,?_⟩
  simp only [Lateral,Margin,projection_blend,blend_mul,blend_neg,blend_add]
  exact ⟨⟨⟨bds.1,bds.2.1⟩,bds.2.2.1,bds.2.2.2.1⟩,bds.2.2.2.2.1⟩

theorem mul_lt {a x y : K} (ha : 0 < a) (h : x < y) : a*x < a*y := by
  have e := pos ha (diffPos.mpr h)
  rwa [md,mn,diffPos] at e

theorem blend_inside {i : Nat} {r s : K} {x y : Point K}
    (hr : 0 < r) (hs : 0 < s) (hx : Hull i r x) (hy : Inside i s y)
    {a b : K} (ha : 0 < a) (hb : 0 < b) :
    Inside i (blend a b r s) (combine a b x y) := by
  intro f
  obtain ⟨u,hu,ku⟩ := hx f
  obtain ⟨v,hv,kv⟩ := hy f
  have big : ∃ z ∈ body i, (¬ r * f.val (liftV z) < f.val x) ∧ f.val y < s * f.val (liftV z) := by
    rcases tri (f.val (liftV u)) (f.val (liftV v)) with e|e|e
    · exact ⟨v,hv,fun h => ku (tr (mul_lt hr e) h),kv⟩
    · exact ⟨u,hu,ku,by rwa [e]⟩
    · exact ⟨u,hu,ku,tr kv (mul_lt hs e)⟩
  obtain ⟨z,hz,h,k⟩ := big
  refine ⟨z,hz,?_⟩
  rw [combine,f.add,f.scale,f.scale,blend,dm,ma,ma]
  have m := mul_lt hb k
  have l : ¬ a*(r * f.val (liftV z)) < a * f.val x := by
    rcases tri (r * f.val (liftV z)) (f.val x) with e|e|e
    · exact (h e).elim
    · rw [e]; exact ir _
    · exact fun bad => ir _ (tr bad (mul_lt ha e))
  apply chain (y := a*(r * f.val (liftV z)) + b*f.val y) (fun e => l ((shift _ _ _).mp e))
  rw [ac,ac (a * _),shift]
  exact m
end Lock
