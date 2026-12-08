module

public import LGPS.Kuhn298
public import Mathlib.Logic.Relation

@[expose] public section

namespace LGPS.Kuhn298

structure Cell where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq, Repr

structure Vertex where
  cell : Cell
  site : Site
  deriving DecidableEq, Repr

/-- Image of the destination that minimizes one orthogonal distance component.
At a half-period tie the zero shift is chosen (outside our hop radii). -/
def image (src dst : ℤ) : ℤ :=
  if dst - src > 5000 then -1 else if dst - src < -5000 then 1 else 0

def shift (i j : Site) : Cell :=
  let p := position i
  let q := position j
  ⟨image p.x q.x, image p.y q.y, image p.z q.z⟩

/-- Squared distance in (10⁻⁸ Å)²; both inputs to each product have four decimal places. -/
def distanceSq (i j : Site) : ℤ :=
  let p := position i
  let q := position j
  let t := shift i j
  let dx := 87187 * (q.x - p.x + 10000 * t.a)
  let dy := 87187 * (q.y - p.y + 10000 * t.b)
  let dz := 126385 * (q.z - p.z + 10000 * t.c)
  dx * dx + dy * dy + dz * dz

/-- An inclusive radius in hundredths of an Å. No character of the orbits is assumed. -/
def within (radius : ℕ) (i j : Site) : Bool :=
  i != j && decide (distanceSq i j ≤ ((radius : ℤ) * 1000000)^2)

def closePair := within 180
def candidate := within 330

def pairCount (test : Site → Site → Bool) : Nat :=
  ((List.finRange 32).flatMap fun i => (List.finRange 32).filter fun j =>
    decide (i < j) && test i j).length

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem pair_counts : pairCount closePair = 8 ∧ pairCount candidate = 56 := by decide

theorem close_only_li1 : ∀ i j, closePair i j = true →
    (position i).orbit = .li1 ∧ (position j).orbit = .li1 := by decide

/-- The eight close pairs match the sixteen Li1 positions in this refinement. -/
theorem close_partner : ∀ i, (position i).orbit = .li1 →
    ∃ j, closePair i j = true ∧ ∀ k, closePair i k = true → k = j := by decide

/-- Reversing a bond preserves its metric and reverses its unit-cell crossing. -/
theorem reverse_image : ∀ i j, distanceSq i j = distanceSq j i ∧
    (shift i j).a = -(shift j i).a ∧ (shift i j).b = -(shift j i).b ∧
    (shift i j).c = -(shift j i).c := by decide

def advance (u : Vertex) (dst : Site) : Vertex :=
  let t := shift u.site dst
  ⟨⟨u.cell.a + t.a, u.cell.b + t.b, u.cell.c + t.c⟩, dst⟩

abbrev Mask := Site → Bool  -- availability repeats with the unit cell
def noLi2 : Mask := fun i => (position i).orbit != .li2
def noLi4 : Mask := fun i => (position i).orbit != .li4
def channelsOnly : Mask := fun i => (position i).orbit == .li1 || (position i).orbit == .li3

def enabled (mask : Mask) (radius : ℕ) (i j : Site) : Bool :=
  mask i && mask j && within radius i j

/-- Lift each minimum-image edge to its actual destination in the infinite cell lattice. -/
def Step (mask : Mask) (radius : ℕ) (u v : Vertex) : Prop :=
  enabled mask radius u.site v.site = true ∧ advance u v.site = v

abbrev Reach (mask : Mask) (radius : ℕ) := Relation.ReflTransGen (Step mask radius)

/-- Finite route certificate using unit-cell site ids; cell translations accumulate. -/
def follow (mask : Mask) (radius : ℕ) (u : Vertex) : List Site → Option Vertex
  | [] => some u
  | j :: rest => if enabled mask radius u.site j then
      follow mask radius (advance u j) rest else none

theorem follow_sound {mask radius u v route}
    (h : follow mask radius u route = some v) : Reach mask radius u v := by
  induction route generalizing u with
  | nil =>
    have huv : u = v := Option.some.inj h
    subst v
    exact .refl
  | cons j rest ih =>
    simp only [follow] at h
    split at h
    next hstep =>
      exact (Relation.ReflTransGen.single (show Step mask radius u (advance u j) from
        ⟨hstep, rfl⟩)).trans (ih h)
    next => contradiction

/-- Site 20 is a Li3 in the channel around (1/4, 1/4). -/
def origin : Vertex := ⟨⟨0, 0, 0⟩, 20⟩
def translated (a b c : ℤ) : Vertex := ⟨⟨a, b, c⟩, 20⟩

theorem transverse_without_li2 :
    Reach noLi2 330 origin (translated 1 0 0) ∧ Reach noLi2 330 origin (translated 0 1 0) :=
  ⟨follow_sound (route := [4, 30, 10, 12, 28, 2, 4, 20]) (by decide),
   follow_sound (route := [4, 30, 5, 3, 28, 2, 4, 20]) (by decide)⟩

theorem transverse_without_li4 :
    Reach noLi4 330 origin (translated 1 0 0) ∧ Reach noLi4 330 origin (translated 0 1 0) :=
  ⟨follow_sound (route := [18, 26, 17, 20]) (by decide),
   follow_sound (route := [17, 21, 18, 20]) (by decide)⟩

/-- The Li1/Li3 columns are near the four (¼ or ¾, ¼ or ¾) planar coordinates. -/
def lane (i : Site) : Bool × Bool := ((position i).x ≥ 5000, (position i).y ≥ 5000)
def column (v : Vertex) := (v.cell.a, v.cell.b, lane v.site)

private theorem core_edges : ∀ i j, enabled channelsOnly 330 i j = true →
    (shift i j).a = 0 ∧ (shift i j).b = 0 ∧ lane i = lane j := by decide

/-- Every walk, of arbitrary length and through any periodic images, stays in one column. -/
theorem cut_column {u v} (path : Reach channelsOnly 330 u v) : column u = column v := by
  induction path with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨onEdge, dest⟩ := step
    obtain ⟨ha, hb, hl⟩ := core_edges _ _ onEdge
    exact ih.trans ((show _ = column (advance _ _) by simp [column, advance, ha, hb, hl]).trans
      (congrArg column dest))

theorem transverse_cut :
    ¬ Reach channelsOnly 330 origin (translated 1 0 0) ∧
    ¬ Reach channelsOnly 330 origin (translated 0 1 0) := by
  exact ⟨fun h => (by decide : column origin ≠ column (translated 1 0 0)) (cut_column h),
         fun h => (by decide : column origin ≠ column (translated 0 1 0)) (cut_column h)⟩

/-- Axial conduction candidates survive the transverse cut, one full c period. -/
theorem axial_after_cut : Reach channelsOnly 330 origin (translated 0 0 1) :=
  follow_sound (route := [4, 2, 22, 0, 6, 20]) (by decide)

/-- Each individual Li2/Li4 representative links at least two different Li1/Li3 columns. -/
private theorem bridge_neighbors : ∀ b, channelsOnly b = false →
    ∃ i j, channelsOnly i = true ∧ channelsOnly j = true ∧
      candidate i b = true ∧ candidate b j = true ∧ lane i ≠ lane j := by decide

/-- Exact cut among the eight bridge representatives, with all core positions retained.
Separation means that every walk between two core vertices stays in the same column
at its endpoints. A surviving bridge gives a length-two counterexample. -/
theorem bridge_cut_iff (mask : Mask) (keep : ∀ i, channelsOnly i = true → mask i = true) :
    (∀ u v, channelsOnly u.site = true → channelsOnly v.site = true →
      Reach mask 330 u v → column u = column v) ↔
    (∀ b, channelsOnly b = false → mask b = false) := by
  constructor
  · intro separated b hb
    cases hon : mask b with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨i, j, hi, hj, hib, hbj, hne⟩ := bridge_neighbors b hb
      let u : Vertex := ⟨⟨0, 0, 0⟩, i⟩
      let mid := advance u b
      let v := advance mid j
      have step₁ : Step mask 330 u mid :=
        ⟨by simpa [candidate, enabled, mid, advance, u, keep i hi, hon] using hib, rfl⟩
      have step₂ : Step mask 330 mid v :=
        ⟨by simpa [candidate, enabled, v, mid, advance, keep j hj, hon] using hbj, rfl⟩
      have eq := separated u v hi hj ((Relation.ReflTransGen.single step₁).tail step₂)
      exact hne (congrArg (fun k => k.2.2) eq)
  · intro blocked
    have eq : mask = channelsOnly := by
      funext i
      cases h : channelsOnly i with
      | false => exact blocked i h
      | true => exact keep i h
    subst mask
    exact fun _ _ _ _ path => cut_column path

/-- At 3.00 Å the Li2–Li3 distance shell is absent. Blocking Li4 then removes
all Li2 incident edges as well, so the column invariant still holds. -/
theorem tighter_cut {u v} (h : Reach noLi4 300 u v) : column u = column v := by
  apply cut_column
  have comparison : ∀ i j, enabled noLi4 300 i j = true →
      enabled channelsOnly 330 i j = true := by decide
  induction h with
  | refl => exact .refl
  | tail _ hxy ih => exact ih.tail ⟨comparison _ _ hxy.1, hxy.2⟩

/-- A 4.00 Å cutoff admits a direct cross-column Li1–Li1 edge even after both blocks. -/
theorem wider_bypass :
    let u : Vertex := ⟨⟨0, 0, 0⟩, 0⟩
    let v := advance u 14
    Step channelsOnly 400 u v ∧ column u ≠ column v := by
  exact ⟨⟨by decide, rfl⟩, by decide⟩

end LGPS.Kuhn298
