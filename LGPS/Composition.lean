module

public import Mathlib.Data.Nat.Basic

@[expose] public section

namespace LGPS

/-- Formal atom counts in the Li–P–Ge–S subsystem. -/
structure Composition where
  Li : ℕ
  P : ℕ
  Ge : ℕ
  S : ℕ
  neutral : Li + 5 * P + 4 * Ge = 2 * S

namespace Composition

def add (a b : Composition) : Composition where
  Li := a.Li + b.Li
  P := a.P + b.P
  Ge := a.Ge + b.Ge
  S := a.S + b.S
  neutral := by
    have := a.neutral
    have := b.neutral
    omega

def subPToGe (c : Composition) (h : 0 < c.P) : Composition where
  Li := c.Li + 1
  P := c.P - 1
  Ge := c.Ge + 1
  S := c.S
  neutral := by have := c.neutral; omega

def li3PS4 : Composition := ⟨3, 1, 0, 4, by decide⟩
def li4GeS4 : Composition := ⟨4, 0, 1, 4, by decide⟩
def standard : Composition := ⟨10, 2, 1, 12, by decide⟩

theorem from_endmembers : (li3PS4.add li3PS4).add li4GeS4 = standard := rfl

end Composition
end LGPS
