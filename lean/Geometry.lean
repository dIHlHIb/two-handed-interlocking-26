import Tables

namespace Lock

def inner (p q : V) : Int := p.x*q.x + p.y*q.y + p.z*q.z
def center (x : V) : V := ⟨1000000*x.x,1000000*x.y,1000000*x.z⟩
def translate (p q : V) : V := ⟨p.x+q.x,p.y+q.y,p.z+q.z⟩

/-- Six generators P ± e_k × n of the patch. -/
def patch (x n : V) : List V :=
  [⟨1,0,0⟩,⟨-1,0,0⟩,⟨0,1,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩,⟨0,0,-1⟩].map
    fun e => translate (center x) (cross e n)

/-- Generating points of the hull, directly from the two patch tables. -/
def body (i : Nat) : List V :=
  (contacts.flatMap fun c =>
    if c.i = i ∨ c.j = i then patch c.x c.n else []) ++
  (extra.flatMap fun e => if e.1 = i then patch e.2.1 e.2.2 else [])

theorem shared (c : Contact) (hc : c ∈ contacts) (p : V) (hp : p ∈ patch c.x c.n) :
    p ∈ body c.i ∧ p ∈ body c.j := by
  constructor <;> apply List.mem_append_left <;> apply List.mem_flatMap.mpr <;>
    exact ⟨c, hc, by simpa using hp⟩

def plane (c : Contact) := inner (center c.x) c.n

def contactOK (c : Contact) : Bool :=
  decide (c.i < c.j) && decide (c.j < 26) && decide (c.n ≠ ⟨0,0,0⟩) &&
  (patch c.x c.n).all (fun p => decide (inner p c.n = plane c)) &&
  (body c.i).all (fun p => decide (inner p c.n ≤ plane c)) &&
  (body c.i).any (fun p => decide (inner p c.n < plane c)) &&
  (body c.j).all (fun p => decide (plane c ≤ inner p c.n)) &&
  (body c.j).any (fun p => decide (plane c < inner p c.n))

abbrev Separator := Nat × Nat × V
def high (i : Nat) (n : V) : Int :=
  (body i).foldl (fun h p => max h (inner p n)) (inner ((body i).headD ⟨0,0,0⟩) n)

def strictOK (r : Separator) : Bool :=
  let (i,j,n) := r
  let h := high i n
  decide (i < j) && decide (j < 26) && decide (n ≠ ⟨0,0,0⟩) &&
    (body i).all (fun p => decide (inner p n ≤ h)) &&
    (body j).all (fun p => decide (h < inner p n))

def listed (i j : Nat) : Bool :=
  (contacts.any fun c => c.i == i && c.j == j) ||
  (separators.any fun r => r.1 == i && r.2.1 == j)

def bodyOK (i : Nat) : Bool :=
  decide ((body i).length = 60) && contacts.any fun c => c.i == i || c.j == i

/-- The comparison uses actual patch points p (already scaled). -/
def loosens (d k : Nat) (v w : V) (c : Contact) (p : V) : Bool :=
  if c.i ≠ d ∧ c.j ≠ d ∧ (c.i = k ∨ c.j = k) ∧ inner p c.n = plane c then
    let speed := inner c.n v + inner (cross p c.n) w
    if c.i = k then decide (speed < 0) else decide (0 < speed)
  else true

def motionOK (r : Nat × Nat × V × V) : Bool :=
  let (d,k,v,w) := r
  decide (k < 26) && decide (k ≠ d) &&
    contacts.all fun c =>
      if c.i = k ∨ c.j = k then (body k).all (loosens d k v w c) else true

theorem chunk {α : Type} (n : Nat) {l : List α} {f : α → Bool}
    (a : (l.take n).all f = true) (b : (l.drop n).all f = true) : l.all f = true := by
  rw [← List.take_append_drop n l, List.all_append, a, b]
  rfl

end Lock
