module

public import Mathlib.Data.Nat.Basic

@[expose] public section

/-! Ge-free LGPS-type LPSBr and LPSI. Song et al., Chem. Mater. (2022),
DOI 10.1021/acs.chemmater.2c01608, supplementary Tables S1–S3.
Formula counts and diffraction site populations are independent inputs. -/

namespace LGPS.LPSHalides

structure Anions where
  S : ℕ
  Br : ℕ
  I : ℕ
  deriving DecidableEq

def Anions.total (a : Anions) := a.S + a.Br + a.I

/-- Atom counts for a batch of n formula units with three phosphorus atoms per formula. -/
structure Composition (n : ℕ) extends Anions where
  Li : ℕ
  P : ℕ
  positive : 0 < n
  phosphorus : P = 3 * n

/-- Formal valences Li⁺, P⁵⁺, S²⁻, Br⁻ and I⁻. -/
def Composition.Neutral {n : ℕ} (c : Composition n) : Prop :=
  c.Li + 5 * c.P = 2 * c.S + c.Br + c.I

/-- Stoichiometric sum of Li₂S, P₂S₅, LiBr and LiI formula counts. -/
def fromSalts {n : ℕ} (li2s p2s5 liBr liI : ℕ) (hn : 0 < n) (hp : 2 * p2s5 = 3 * n) :
    Composition n where
  Li := 2 * li2s + liBr + liI
  P := 2 * p2s5
  S := li2s + 5 * p2s5
  Br := liBr
  I := liI
  positive := hn
  phosphorus := hp

theorem fromSalts_neutral {n : ℕ} (a b br i hn hp) :
    (fromSalts (n := n) a b br i hn hp).Neutral := by
  change 2 * a + br + i + 5 * (2 * b) = 2 * (a + 5 * b) + br + i
  omega

/-- Sample #8 reported as Li₁₀P₃S₁₂Br; 9 Li₂S + 3 P₂S₅ + 2 LiBr. -/
def nominalBr : Composition 2 := fromSalts 9 3 2 0 (by decide) (by decide)

/-- Sample #18 reported as Li₁₀.₂₅P₃S₁₂.₂₅I₀.₇₅; 19 Li₂S + 6 P₂S₅ + 3 LiI. -/
def nominalI : Composition 4 := fromSalts 19 6 0 3 (by decide) (by decide)

theorem nominalBr_formula :
    (nominalBr.Li, nominalBr.P, nominalBr.S, nominalBr.Br, nominalBr.I) = (20, 6, 24, 2, 0) := rfl

theorem nominalI_formula :
    (nominalI.Li, nominalI.P, nominalI.S, nominalI.Br, nominalI.I) = (41, 12, 49, 0, 3) := rfl

theorem nominalBr_total_and_neutral :
    nominalBr.toAnions.total = 13 * 2 ∧ nominalBr.Neutral :=
  ⟨rfl, fromSalts_neutral ..⟩

theorem nominalI_total_and_neutral :
    nominalI.toAnions.total = 13 * 4 ∧ nominalI.Neutral :=
  ⟨rfl, fromSalts_neutral ..⟩

/-- Numerator of a site's mean occupancy g on the 1/n grid (n > 0 for a refinement). -/
abbrev Occ (n : ℕ) := Fin (n + 1)

/-- Anion populations specific to Tables S2 and S3. The three 8g orbits
are full in total. Br fills the complement of S on the second and third 8g
orbits. The 4c field is I1, distinct from the Li4 orbit also labelled 4c. -/
inductive Sites (n : ℕ) where
  | bromide (s2_8g s3_8g s4_2a : Occ n)
  | iodide (i1_4c : Occ n)

namespace Sites

/-- With Z = 2, a full 8g contributes 4, 2a contributes 1, and 4c contributes 2
per formula unit. Values below count atoms over n formula units. -/
def anions {n : ℕ} : Sites n → Anions
  | .bromide s2 s3 s4 =>
    ⟨4 * n + 4 * s2.val + 4 * s3.val + s4.val,
     4 * (n - s2.val) + 4 * (n - s3.val), 0⟩
  | .iodide i1 => ⟨12 * n, 0, 2 * i1.val⟩

def extra {n : ℕ} : Sites n → ℕ
  | .bromide _ _ s4 => s4.val
  | .iodide i1 => 2 * i1.val

theorem total_from_sites {n : ℕ} (s : Sites n) : s.anions.total = 12 * n + s.extra := by
  cases s with
  | bromide s2 s3 s4 =>
    have := s2.isLt
    have := s3.isLt
    simp only [anions, Anions.total, extra]
    omega
  | iodide i1 => rfl

theorem thirteen_iff {n : ℕ} (s : Sites n) :
    s.anions.total = 13 * n ↔ s.extra = n := by
  rw [total_from_sites]
  omega

/-- A fully occupied 2a is necessary for exactly 13 with the three full 8g orbits. -/
theorem bromide_thirteen_iff {n : ℕ} (s2 s3 s4 : Occ n) :
    (Sites.bromide s2 s3 s4).anions.total = 13 * n ↔ s4.val = n :=
  (Sites.bromide s2 s3 s4).thirteen_iff

theorem iodide_thirteen_iff {n : ℕ} (i1 : Occ n) :
    (Sites.iodide i1).anions.total = 13 * n ↔ 2 * i1.val = n :=
  (Sites.iodide i1).thirteen_iff

/-- All S in Table S3 is on the three full 8g orbits, whatever the 4c iodine occupancy. -/
theorem iodide_sulfur {n : ℕ} (i1 : Occ n) : (Sites.iodide i1).anions.S = 12 * n := rfl

end Sites

/-- Table S2, S2/S3/S4 rows: central values of 0.8729(12), 0.778(2), 0.510(2). -/
def tableS2 : Sites 10000 := .bromide ⟨8729, by decide⟩ ⟨7780, by decide⟩ ⟨5100, by decide⟩

/-- Table S3 prints g(I1) = 0.505(8). -/
def tableS3 : Sites 1000 := .iodide ⟨505, by decide⟩

theorem tableS2_inventory :
    tableS2.anions = ⟨111136, 13964, 0⟩ ∧ tableS2.anions.total = 125100 := by decide

theorem tableS3_inventory :
    tableS3.anions = ⟨12000, 0, 1010⟩ ∧ tableS3.anions.total = 13010 := by decide

/-- At nominalI's scale, the S3 orbit model contains 48 sulfur atoms; the reported
formula contains 49. Changing only the iodine occupancy cannot reconcile them. -/
theorem nominalI_not_from_tableS3_orbits (i1 : Occ 4) :
    (Sites.iodide i1).anions ≠ nominalI.toAnions := by
  intro h
  have hS := congrArg Anions.S h
  exact (by decide : (48 : ℕ) ≠ 49) hS

end LGPS.LPSHalides
