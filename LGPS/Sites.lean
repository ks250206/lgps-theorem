module

public import LGPS.Framework

@[expose] public section

namespace LGPS
variable {n : ℕ}

/-- Integer populations in four Li orbits of the selected average-structure model. -/
structure LiSites (c : Framework n) where
  li16h : ℕ
  li8f : ℕ
  li4d : ℕ
  li4c : ℕ
  total : li16h + li8f + li4d + li4c = c.Li
  cap16h : li16h ≤ 8 * n
  cap8f : li8f ≤ 4 * n
  cap4d : li4d ≤ 2 * n
  cap4c : li4c ≤ 2 * n

namespace LiSites
variable {c : Framework n}

/-- Sum of unused Wyckoff candidates, counted separately in each orbit. -/
def unoccupied (s : LiSites c) : ℕ :=
  (8 * n - s.li16h) + (4 * n - s.li8f) + (2 * n - s.li4d) + (2 * n - s.li4c)

theorem candidate_balance (s : LiSites c) : s.unoccupied + c.Li = 16 * n := by
  have := s.cap16h
  have := s.cap8f
  have := s.cap4d
  have := s.cap4c
  have := s.total
  unfold unoccupied
  omega

theorem unoccupied_formula (s : LiSites c) : s.unoccupied = 4 * n + c.P + c.Cl := by
  have := s.candidate_balance
  have := c.li_p_cl_balance
  omega

theorem unoccupied_lower_bound (s : LiSites c) : 4 * n ≤ s.unoccupied := by
  rw [s.unoccupied_formula]
  omega

/-- Unoccupied candidates within the 16h + 8f channel orbits. -/
def channelUnoccupied (s : LiSites c) : ℕ := 12 * n - (s.li16h + s.li8f)

theorem channel_formula (s : LiSites c) :
    s.channelUnoccupied = c.P + c.Cl + s.li4d + s.li4c := by
  have := c.li_p_cl_balance
  have := s.total
  unfold channelUnoccupied
  omega

theorem channel_bound_of_full_4d (s : LiSites c) (h : s.li4d = 2 * n) :
    2 * n ≤ s.channelUnoccupied := by
  rw [s.channel_formula, h]
  omega

end LiSites
end LGPS
