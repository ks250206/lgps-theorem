module

public import LGPS.Periodic

@[expose] public section

namespace LGPS.Transverse
open Kuhn298 (Orbit Position Cell)

/-- Tetragonal metric in 10⁻⁵ Å, fractional coordinates in 10⁻⁴. -/
structure Lattice (m : ℕ) where
  a : ℤ
  c : ℤ
  pos : Fin m → Position

inductive Block where
  | none | li2 | li4 | both
  deriving DecidableEq

def Block.openAt (b : Block) (o : Orbit) : Bool :=
  match b with
  | .none => true
  | .li2 => o != .li2
  | .li4 => o != .li4
  | .both => o != .li2 && o != .li4

variable {m : ℕ}

def Lattice.shift (l : Lattice m) (i j : Fin m) : Cell :=
  let p := l.pos i
  let q := l.pos j
  ⟨Kuhn298.image p.x q.x, Kuhn298.image p.y q.y, Kuhn298.image p.z q.z⟩

/-- Exact integer squared distance in units of 10⁻¹⁸ Å². -/
def Lattice.squared (l : Lattice m) (i j : Fin m) : ℤ :=
  let p := l.pos i
  let q := l.pos j
  let t := l.shift i j
  let dx := l.a * (q.x - p.x + 10000 * t.a)
  let dy := l.a * (q.y - p.y + 10000 * t.b)
  let dz := l.c * (q.z - p.z + 10000 * t.c)
  dx * dx + dy * dy + dz * dz

structure Vertex (m : ℕ) where
  cell : Cell
  site : Fin m
  deriving DecidableEq

def Lattice.advance (l : Lattice m) (u : Vertex m) (j : Fin m) : Vertex m :=
  let t := l.shift u.site j
  ⟨⟨u.cell.a + t.a, u.cell.b + t.b, u.cell.c + t.c⟩, j⟩

def Lattice.available (l : Lattice m) (b : Block) (i j : Fin m) : Bool :=
  i != j && b.openAt (l.pos i).orbit && b.openAt (l.pos j).orbit

def Lattice.Step (l : Lattice m) (b : Block) (r : ℤ) (u v : Vertex m) : Prop :=
  l.available b u.site v.site = true ∧ l.squared u.site v.site ≤ r ∧ l.advance u v.site = v

abbrev Lattice.Reach (l : Lattice m) (b : Block) (r : ℤ) := Relation.ReflTransGen (l.Step b r)

def Lattice.follow (l : Lattice m) (b : Block) (r : ℤ) (u : Vertex m) : List (Fin m) → Option (Vertex m)
  | [] => some u
  | j :: rest => if l.available b u.site j && decide (l.squared u.site j ≤ r) then
      l.follow b r (l.advance u j) rest else none

theorem follow_sound {l : Lattice m} {b r u v route} (h : l.follow b r u route = some v) :
    l.Reach b r u v := by
  induction route generalizing u with
  | nil =>
    have huv : u = v := Option.some.inj h
    subst v
    exact .refl
  | cons j rest ih =>
    simp only [Lattice.follow] at h
    split at h
    next he =>
      obtain ⟨allowed, dist⟩ := Bool.and_eq_true_iff.mp he
      exact (Relation.ReflTransGen.single (show l.Step b r u (l.advance u j) from
        ⟨allowed, of_decide_eq_true dist, rfl⟩)).trans (ih h)
    next => contradiction

def atCell (i : Fin m) (a b c : ℤ) : Vertex m := ⟨⟨a, b, c⟩, i⟩

/-- Both lateral targets are exact images of the same reference site (no c drift).
At every smaller cutoff even an arbitrary path preserves the two lateral cell indices. -/
structure Threshold (l : Lattice m) (b : Block) (i : Fin m) (q : ℤ) : Prop where
  alongA : l.Reach b q (atCell i 0 0 0) (atCell i 1 0 0)
  alongB : l.Reach b q (atCell i 0 0 0) (atCell i 0 1 0)
  below : ∀ r < q, ∀ {u v}, l.Reach b r u v → u.cell.a = v.cell.a ∧ u.cell.b = v.cell.b

theorem reach_mono {l : Lattice m} {b small large u v} (hr : small ≤ large)
    (path : l.Reach b small u v) : l.Reach b large u v := by
  induction path with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail ⟨step.1, Int.le_trans step.2.1 hr, step.2.2⟩

/-- Validate two finite route witnesses and deduce the lower bound on walks in ℤ³. -/
theorem certify {l : Lattice m} {b i q} (routeA routeB : List (Fin m))
    (ha : l.follow b q (atCell i 0 0 0) routeA = some (atCell i 1 0 0))
    (hb : l.follow b q (atCell i 0 0 0) routeB = some (atCell i 0 1 0))
    (short : ∀ s t, l.available b s t = true → l.squared s t < q →
      (l.shift s t).a = 0 ∧ (l.shift s t).b = 0) : Threshold l b i q := by
  refine ⟨follow_sound ha, follow_sound hb, ?_⟩
  intro r hr u v path
  induction path with
  | refl => exact ⟨rfl, rfl⟩
  | tail _ step ih =>
    obtain ⟨ok, hd, dest⟩ := step
    obtain ⟨hx, hy⟩ := short _ _ ok (Int.lt_of_le_of_lt hd hr)
    have ex := congrArg (fun w => w.cell.a) dest
    have ey := congrArg (fun w => w.cell.b) dest
    simp only [Lattice.advance, hx, hy, Int.add_zero] at ex ey
    exact ⟨ih.1.trans ex, ih.2.trans ey⟩

end LGPS.Transverse
