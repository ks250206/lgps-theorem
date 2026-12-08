module

public import LGPS.LPSHalides

@[expose] public section

namespace LGPS.LPSHalides
variable {n : ℕ}

/-- In units of n formula units, δ is the additional anion population.
The additive equality is exact even on ℕ (no truncated subtraction). -/
theorem Composition.compensation_iff (c : Composition n) (δ : ℕ)
    (sites : c.toAnions.total = 12 * n + δ) :
    c.Neutral ↔ c.Li + (c.Br + c.I) = 9 * n + 2 * δ := by
  have hp := c.phosphorus
  unfold Composition.Neutral
  unfold Anions.total at sites
  omega

theorem compensation_from_sites (c : Composition n) (s : Sites n) (h : c.toAnions = s.anions) :
    c.Neutral ↔ c.Li + (c.Br + c.I) = 9 * n + 2 * s.extra :=
  c.compensation_iff _ (h ▸ s.total_from_sites)

theorem nominalBr_compensation : nominalBr.Li + (nominalBr.Br + nominalBr.I) = 9 * 2 + 2 * 2 :=
  (nominalBr.compensation_iff 2 rfl).mp nominalBr_total_and_neutral.2

theorem nominalI_compensation : nominalI.Li + (nominalI.Br + nominalI.I) = 9 * 4 + 2 * 4 :=
  (nominalI.compensation_iff 4 rfl).mp nominalI_total_and_neutral.2

/-- Positive minus negative formal charge, in elementary charges per batch. -/
def Composition.residual (c : Composition n) : ℤ :=
  ((c.Li + 5 * c.P : ℕ) : ℤ) - ((2 * c.S + c.Br + c.I : ℕ) : ℤ)

theorem Composition.zero_residual_iff (c : Composition n) : c.residual = 0 ↔ c.Neutral := by
  unfold Composition.residual Composition.Neutral
  omega

/-- Four Li orbit occupancies in the order Li1, Li2, Li3, Li4. -/
structure LiOccupancies (n : ℕ) where
  li1 : Occ n
  li2 : Occ n
  li3 : Occ n
  li4 : Occ n

/-- S2: (16h, 4d, 16h, 4c); S3: (8e, 4d, 8f, 4c). Multiplicities divided by Z = 2. -/
def Sites.lithium (s : Sites n) (g : LiOccupancies n) : ℕ :=
  match s with
  | .bromide .. => 8 * g.li1.val + 2 * g.li2.val + 8 * g.li3.val + 2 * g.li4.val
  | .iodide .. => 4 * g.li1.val + 2 * g.li2.val + 4 * g.li3.val + 2 * g.li4.val

def fromRows (s : Sites n) (g : LiOccupancies n) (hn : 0 < n) : Composition n where
  toAnions := s.anions
  Li := s.lithium g
  P := 3 * n
  positive := hn
  phosphorus := rfl

/-- Table S2 Li rows (0.51, 0.55, 0.35, 0.79); same scale as its anion rows. -/
def rowsBr := fromRows tableS2
  ⟨⟨5100, by decide⟩, ⟨5500, by decide⟩, ⟨3500, by decide⟩, ⟨7900, by decide⟩⟩ (by decide)

/-- Table S3 Li rows (0.740(16), 1, 0.760(16), 1); central values only. -/
def rowsI := fromRows tableS3
  ⟨⟨740, by decide⟩, ⟨1000, by decide⟩, ⟨760, by decide⟩, ⟨1000, by decide⟩⟩ (by decide)

/-- The separately printed formula at the foot of Table S2, on a 1/100 grid. -/
def footerBr : Composition 100 where
  S := 1170
  Br := 113
  I := 0
  Li := 887
  P := 300
  positive := by decide
  phosphorus := rfl

def footerI : Composition 1 where
  S := 12
  Br := 0
  I := 1
  Li := 10
  P := 3
  positive := by decide
  phosphorus := rfl

theorem rowsBr_balance : rowsBr.Li = 95600 ∧ rowsBr.residual = 9364 := by decide
theorem rowsI_balance : rowsI.Li = 10000 ∧ rowsI.residual = -10 := by decide
theorem footerBr_balance : footerBr.Li = 887 ∧ footerBr.residual = -66 := by decide
theorem footerI_balance : footerI.Li = 10 ∧ footerI.residual = 0 := by decide

end LGPS.LPSHalides
