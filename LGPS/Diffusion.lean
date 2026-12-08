module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace LGPS.Diffusion

/-- Representatives in a finite local motif. a and b label two close Li1 positions. -/
inductive Site where
  | li1a | li1b | li3 | li2 | li4
  deriving DecidableEq, Inhabited

open Site

/-- One orientation for each candidate hop; the graph adds the reverse edges. -/
def link : Site → Site → Bool
  | li1a, li1b | li1b, li3 | li3, li2 | li1a, li4 => true
  | _, _ => false

def graph : SimpleGraph Site where
  Adj x y := link x y = true ∨ link y x = true
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun x => by cases x <;> decide⟩

/-- Connectivity is derived from the four declared edges. -/
theorem connected : graph.Connected := by
  suffices reach : ∀ x, graph.Reachable li1b x from
    ⟨fun x y => (reach x).symm.trans (reach y)⟩
  have ha : graph.Adj li1b li1a := Or.inr rfl
  have hc : graph.Adj li1b li3 := Or.inl rfl
  have hd : graph.Adj li3 li2 := Or.inl rfl
  have he : graph.Adj li1a li4 := Or.inl rfl
  intro x
  cases x with
  | li1a => exact ha.reachable
  | li1b => exact .rfl
  | li3 => exact hc.reachable
  | li2 => exact hc.reachable.trans hd.reachable
  | li4 => exact ha.reachable.trans he.reachable

/-- Only the indicated Li1 pair is treated as mutually exclusive. -/
def Close (x y : Site) : Prop :=
  (x = li1a ∧ y = li1b) ∨ (x = li1b ∧ y = li1a)

theorem close_symm {x y : Site} (h : Close x y) : Close y x :=
  h.elim (fun p => Or.inr p.symm) (fun p => Or.inl p.symm)

def Admissible (s : Finset Site) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ¬ Close x y

theorem close_pair_excluded {s : Finset Site} (h : Admissible s) :
    ¬ (li1a ∈ s ∧ li1b ∈ s) :=
  fun ⟨ha, hb⟩ => h li1a ha li1b hb (Or.inl ⟨rfl, rfl⟩)

/-- Check conflicts against the remaining ions after the source has been vacated. -/
structure LegalHop (s : Finset Site) (src dst : Site) : Prop where
  edge : graph.Adj src dst
  occupied : src ∈ s
  empty : dst ∉ s
  clear : ∀ y ∈ s.erase src, ¬ Close dst y

def hop (s : Finset Site) (src dst : Site) : Finset Site := insert dst (s.erase src)

theorem hop_count {s : Finset Site} {src dst : Site} (h : LegalHop s src dst) :
    (hop s src dst).card = s.card := by
  have hd : dst ∉ s.erase src := fun hm => h.empty (Finset.mem_of_mem_erase hm)
  rw [hop, Finset.card_insert_of_notMem hd, Finset.card_erase_add_one h.occupied]

theorem hop_admissible {s : Finset Site} {src dst : Site} (hs : Admissible s)
    (h : LegalHop s src dst) : Admissible (hop s src dst) := by
  intro x hx y hy
  simp only [hop, Finset.mem_insert] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · cases y <;> simp [Close]
  · exact h.clear y hy
  · exact fun hc => h.clear x hx (close_symm hc)
  · exact hs x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)

/-- The vacant destination li1b is blocked by an ion at li1a during this proposed hop. -/
theorem blocked_hop : ¬ LegalHop {li1a, li3} li3 li1b := by
  intro h
  exact h.clear li1a (by decide) (Or.inr ⟨rfl, rfl⟩)

/-- Moving the sole ion between the close positions is allowed. -/
theorem pair_exchange : LegalHop {li1a} li1a li1b where
  edge := Or.inl rfl
  occupied := by decide
  empty := by decide
  clear := by simp

end LGPS.Diffusion
