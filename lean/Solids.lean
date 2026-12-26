import Main
import Pyramid

namespace Lock
open Line
variable {K : Type} [Line K]

theorem reverse_lt {x y : K} : -x < -y ↔ y < x := by
  rw [← diffPos,nn,ac, diffPos]

theorem chain {x y z : K} (h : ¬ y < x) (k : y < z) : x < z := by
  rcases tri x y with a|a|a
  · exact tr a k
  · rwa [a]
  · exact (h a).elim

theorem monoZ {x y : Int} (h : x ≤ y) {d : K} (hd : 0 < d) :
    ¬ d * ofZ y < d * ofZ x := by
  intro e
  by_cases a : x = y
  · subst y
    exact ir _ e
  have k := pos hd (ip (show 0 < y + -x by omega))
  rw [ia,ine,md,mn,diffPos] at k
  exact ir _ (tr e k)

/-- No point of one closed hull lies in the other's interior. -/
theorem disjoint (i j : Nat) (hi : i < 26) (hj : j < 26) (ne : i ≠ j)
    (d : K) (hd : 0 < d) (p : Point K) (a : Hull i d p) (b : Inside j d p) : False := by
  by_cases lt : i < j
  · obtain ⟨n,hn,z,l,r⟩ := separation _ _ lt hj
    obtain ⟨u,hu,hu'⟩ := a (planeForm K n hn)
    obtain ⟨v,hv,hv'⟩ := b (planeForm K n hn).rev
    change ¬ d * projectV n (liftV u) < projectV n p at hu'
    change -projectV n p < d * -projectV n (liftV v) at hv'
    rw [project_lift] at hu'
    rw [project_lift,mn,reverse_lt] at hv'
    exact hu' (chain (monoZ (Int.le_trans (l u hu) (r v hv)) hd) hv')
  · obtain ⟨n,hn,z,l,r⟩ := separation j i (by omega) hi
    obtain ⟨u,hu,hu'⟩ := a (planeForm K n hn).rev
    obtain ⟨v,hv,hv'⟩ := b (planeForm K n hn)
    change ¬ d * -projectV n (liftV u) < -projectV n p at hu'
    change projectV n p < d * projectV n (liftV v) at hv'
    rw [project_lift,mn,reverse_lt] at hu'
    rw [project_lift] at hv'
    exact monoZ (Int.le_trans (l v hv) (r u hu)) hd (chain hu' hv')

theorem midpoint (c : Contact) (hc : c ∈ contacts) (side : Bool) :
    Inside (which c side) (ofZ 2 : K)
      (plusV (timesV (ofZ 2) (liftV (center c.x))) (liftV (frame c side).d)) := by
  intro f
  apply Classical.byContradiction
  intro fail
  obtain ⟨u,u',v,v',d,live⟩ := enclosure c hc side (ofZ 2) (ip (by decide))
    (liftV (frame c side).d) f (fun z hz h => fail ⟨z,hz,h⟩)
  let x := f.val (liftV (frame c side).d)
  have small : ¬ 0 < x := by
    intro h
    apply d
    rw [show (2:Int) = 1+1 by decide,ia,dm,io]
    have t := (shift _ _ x).mpr h
    rwa [za] at t
  have force {y : K} (a : ¬ x < y) (b : ¬ x < -y) : y = 0 := by
    rcases tri 0 y with e|e|e
    · exact (a (chain small e)).elim
    · exact e.symm
    · exact (b (chain small (negPos.mpr e))).elim
  have e := force u u'
  rw [e] at u
  have z : x = 0 := by
    rcases tri 0 x with k|k|k
    · exact (small k).elim
    · exact k.symm
    · exact (u k).elim
  exact live e (force v v') (by change ofZ 2 * x = 0; rw [z,mz])

theorem solid (K : Type) [Line K] (i : Nat) (hi : i < 26) :
    ∃ p : Point K, Inside i (ofZ 2) p := by
  obtain ⟨c,hc,h⟩ := (generators i hi).2
  rcases h with rfl|rfl
  · exact ⟨_,midpoint c hc false⟩
  · exact ⟨_,midpoint c hc true⟩
end Lock
