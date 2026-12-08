module

public import LGPS.Examples

@[expose] public section

namespace LGPS

/-- Resolve the divalent-anion count of an existing framework into S, O and Se.
The parent S field denotes their combined count; actual sulfur is given by sulfur. -/
structure ChalcogenFramework (n : ℕ) where
  parent : Framework n
  O : ℕ
  Se : ℕ
  capacity : O + Se ≤ parent.S

namespace ChalcogenFramework
variable {n : ℕ}

def ofFramework (c : Framework n) : ChalcogenFramework n := ⟨c, 0, 0, by simp⟩

def sulfur (c : ChalcogenFramework n) : ℕ := c.parent.S - (c.O + c.Se)

theorem divalent_count (c : ChalcogenFramework n) :
    c.sulfur + c.O + c.Se = c.parent.S := by
  have := c.capacity
  unfold sulfur
  omega

theorem neutral (c : ChalcogenFramework n) :
    c.parent.Li + 5 * c.parent.P + 4 * c.parent.m4 =
      2 * (c.sulfur + c.O + c.Se) + c.parent.Cl := by
  rw [c.divalent_count]
  exact c.parent.neutral

theorem anion_sites (c : ChalcogenFramework n) :
    c.sulfur + c.O + c.Se + c.parent.Cl = 12 * n := by
  rw [c.divalent_count]
  exact c.parent.anion_sites

def subSToO (c : ChalcogenFramework n) (h : 0 < c.sulfur) : ChalcogenFramework n :=
  { c with O := c.O + 1, capacity := by have := c.divalent_count; omega }

def subSToSe (c : ChalcogenFramework n) (h : 0 < c.sulfur) : ChalcogenFramework n :=
  { c with Se := c.Se + 1, capacity := by have := c.divalent_count; omega }

theorem substitutions_preserve_li (c : ChalcogenFramework n) (h : 0 < c.sulfur) :
    (c.subSToO h).parent.Li = c.parent.Li ∧ (c.subSToSe h).parent.Li = c.parent.Li :=
  ⟨rfl, rfl⟩

/-- Formal co-substitution example, Li₁₀GeP₂S₁₁O₀.₅Se₀.₅. -/
def mixed : ChalcogenFramework 2 :=
  let base := ofFramework (Examples.standard.rescale 2 (by decide))
  (base.subSToO (by decide)).subSToSe (by decide)

theorem mixed_counts : (mixed.parent.Li, mixed.sulfur, mixed.O, mixed.Se) = (20, 22, 1, 1) := rfl

end ChalcogenFramework
end LGPS
