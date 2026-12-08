module

public import LGPS.Chalcogen

@[expose] public section

namespace LGPS

inductive Halogen where
  | F | Cl | Br | I
  deriving DecidableEq

/-- Resolve the monovalent-anion count into individual elements.
In the charge model the parent Cl field stores their sum. -/
structure HalogenFramework (n : ℕ) where
  chargeModel : ChalcogenFramework n
  count : Halogen → ℕ
  inventory : count .F + count .Cl + count .Br + count .I = chargeModel.parent.Cl

namespace HalogenFramework
variable {n : ℕ}

def total (c : HalogenFramework n) := c.count .F + c.count .Cl + c.count .Br + c.count .I

/-- Preserve existing chloride, oxygen and selenium on entry. -/
def ofChalcogen (c : ChalcogenFramework n) : HalogenFramework n where
  chargeModel := c
  count x := if x = .Cl then c.parent.Cl else 0
  inventory := by simp

def subSTo (c : HalogenFramework n) (x : Halogen)
    (hS : 0 < c.chargeModel.sulfur) (hLi : 0 < c.chargeModel.parent.Li) :
    HalogenFramework n := by
  let a := c.chargeModel
  have hs := c.chargeModel.divalent_count
  have hp : 0 < a.parent.S := by dsimp [a]; omega
  let parent := a.parent.dopeCl hp hLi
  exact {
    chargeModel := {
      parent := parent
      O := a.O
      Se := a.Se
      capacity := by change a.O + a.Se ≤ a.parent.S - 1; dsimp [a]; omega }
    count y := c.count y + (if y = x then 1 else 0)
    inventory := by
      change _ = c.chargeModel.parent.Cl + 1
      have := c.inventory
      cases x <;> simp <;> omega }

theorem neutral (c : HalogenFramework n) :
    c.chargeModel.parent.Li + 5 * c.chargeModel.parent.P + 4 * c.chargeModel.parent.m4 =
      2 * (c.chargeModel.sulfur + c.chargeModel.O + c.chargeModel.Se) + c.total := by
  rw [total, c.inventory]
  exact c.chargeModel.neutral

theorem anion_sites (c : HalogenFramework n) :
    c.chargeModel.sulfur + c.chargeModel.O + c.chargeModel.Se + c.total = 12 * n := by
  rw [total, c.inventory]
  exact c.chargeModel.anion_sites

theorem li_formula (c : HalogenFramework n) :
    c.chargeModel.parent.Li + c.total = 9 * n + c.chargeModel.parent.m4 := by
  rw [total, c.inventory]
  exact c.chargeModel.parent.li_formula

theorem substitution_counts (c : HalogenFramework n) (x : Halogen) (hS hLi) :
    let d := c.subSTo x hS hLi
    d.chargeModel.parent.Li + 1 = c.chargeModel.parent.Li ∧
    d.chargeModel.sulfur + 1 = c.chargeModel.sulfur ∧
    ∀ y, d.count y = c.count y + (if y = x then 1 else 0) := by
  refine ⟨?_, ?_, fun _ => rfl⟩
  · change c.chargeModel.parent.Li - 1 + 1 = _
    omega
  · change (c.chargeModel.parent.S - 1 - (c.chargeModel.O + c.chargeModel.Se)) + 1 =
      c.chargeModel.sulfur
    have := c.chargeModel.divalent_count
    omega

/-- Reported Li₉.₉₈Ge₀.₉₉Sn₀.₀₁P₂S₁₁.₉₈F₀.₀₂, at n = 100. -/
def fluorinated : HalogenFramework 100 :=
  let sn := (Examples.standard.rescale 100 (by decide)).subGeToSn (by decide)
  let base := ofChalcogen (.ofFramework sn)
  let first := base.subSTo .F (by decide) (by decide)
  first.subSTo .F (by decide) (by decide)

theorem fluorinated_counts :
    let a := fluorinated.chargeModel
    (a.parent.Li, a.parent.Ge, a.parent.Sn, a.parent.P, a.sulfur, fluorinated.count .F) =
    (998, 99, 1, 200, 1198, 2) := rfl

end HalogenFramework
end LGPS
