module

public import LGPS.Composition

@[expose] public section

namespace LGPS

/-- Ideal LGPS stoichiometry on a grid of n formula units. -/
structure Framework (n : ℕ) where
  Li : ℕ
  P : ℕ
  Ge : ℕ
  Si : ℕ
  Sn : ℕ
  S : ℕ
  Cl : ℕ
  n_pos : 0 < n
  neutral : Li + 5 * P + 4 * (Ge + Si + Sn) = 2 * S + Cl
  cation_sites : P + (Ge + Si + Sn) = 3 * n
  anion_sites : S + Cl = 12 * n

namespace Framework
variable {n : ℕ}

def m4 (c : Framework n) : ℕ := c.Ge + c.Si + c.Sn

/-- Embed the four-element subsystem once its two framework counts are known. -/
def ofSulfide (c : Composition) (hn : 0 < n)
    (hc : c.P + c.Ge = 3 * n) (ha : c.S = 12 * n) : Framework n where
  Li := c.Li
  P := c.P
  Ge := c.Ge
  Si := 0
  Sn := 0
  S := c.S
  Cl := 0
  n_pos := hn
  neutral := by simpa using c.neutral
  cation_sites := by simpa using hc
  anion_sites := by simpa using ha

/-- Re-express the same ratios at k times the original resolution. -/
def rescale (c : Framework n) (k : ℕ) (hk : 0 < k) : Framework (k * n) where
  Li := k * c.Li
  P := k * c.P
  Ge := k * c.Ge
  Si := k * c.Si
  Sn := k * c.Sn
  S := k * c.S
  Cl := k * c.Cl
  n_pos := Nat.mul_pos hk c.n_pos
  neutral := by simpa [Nat.mul_add, Nat.mul_left_comm] using congrArg (k * ·) c.neutral
  cation_sites := by simpa [Nat.mul_add, Nat.mul_left_comm] using congrArg (k * ·) c.cation_sites
  anion_sites := by simpa [Nat.mul_add, Nat.mul_left_comm] using congrArg (k * ·) c.anion_sites

theorem li_formula (c : Framework n) : c.Li + c.Cl = 9 * n + c.m4 := by
  have := c.neutral
  have := c.cation_sites
  have := c.anion_sites
  unfold m4
  omega

theorem li_p_cl_balance (c : Framework n) : c.Li + c.P + c.Cl = 12 * n := by
  have := c.li_formula
  have h : c.P + c.m4 = 3 * n := c.cation_sites
  omega

theorem m4_bound (c : Framework n) : c.m4 ≤ 3 * n := by
  have h : c.P + c.m4 = 3 * n := c.cation_sites
  omega

theorem cl_bound (c : Framework n) : c.Cl ≤ 9 * n + c.m4 := by
  have := c.li_formula
  omega

/-- Bounds at fixed Cl, with truncated subtraction on ℕ. -/
theorem li_bounds (c : Framework n) : 9 * n - c.Cl ≤ c.Li ∧ c.Li ≤ 12 * n - c.Cl := by
  have := c.li_formula
  have := c.li_p_cl_balance
  omega

theorem sulfide_bounds (c : Framework n) (h : c.Cl = 0) :
    9 * n ≤ c.Li ∧ c.Li ≤ 12 * n := by simpa [h] using c.li_bounds

theorem ge_only_formula (c : Framework n) (hSi : c.Si = 0) (hSn : c.Sn = 0)
    (hCl : c.Cl = 0) : c.Li = 9 * n + c.Ge := by
  simpa [m4, hSi, hSn, hCl] using c.li_formula

/-- Extra assumption of at least n P atoms, as required for a full P 2b orbit. -/
theorem bounds_of_p_floor (c : Framework n) (hP : n ≤ c.P) :
    c.m4 ≤ 2 * n ∧ c.Li + c.Cl ≤ 11 * n := by
  have h : c.P + c.m4 = 3 * n := c.cation_sites
  have := c.li_p_cl_balance
  omega

end Framework
end LGPS
