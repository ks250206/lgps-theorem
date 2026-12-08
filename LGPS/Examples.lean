module

public import LGPS.Substitution
public import LGPS.Sites

@[expose] public section

namespace LGPS.Examples

def standard : Framework 1 :=
  Framework.ofSulfide Composition.standard (by decide) (by decide) (by decide)

/-- Li20 Ge1 Sn1 P4 S24, obtained by replacing one Ge in two formula units. -/
def sn50 : Framework 2 := (standard.rescale 2 (by decide)).subGeToSn (by decide)

theorem sn50_counts :
    (sn50.Li, sn50.P, sn50.Ge, sn50.Si, sn50.Sn, sn50.S, sn50.Cl) =
    (20, 4, 1, 0, 1, 24, 0) := rfl

/-- Formal half-Cl substitution per formula unit, keeping the Ge/Sn ratio fixed. -/
def sn50Cl : Framework 2 := sn50.dopeCl (by decide) (by decide)

theorem sn50Cl_counts :
    (sn50Cl.Li, sn50Cl.P, sn50Cl.Ge, sn50Cl.Si, sn50Cl.Sn, sn50Cl.S, sn50Cl.Cl) =
    (19, 4, 1, 0, 1, 23, 1) := rfl

/-- Illustrative integer allocation, not a refinement of measured occupancies. -/
def standardSites : LiSites standard where
  li16h := 4
  li8f := 3
  li4d := 2
  li4c := 1
  total := by decide
  cap16h := by decide
  cap8f := by decide
  cap4d := by decide
  cap4c := by decide

theorem standard_unoccupied : standardSites.unoccupied = 6 := by decide

theorem sn50_unoccupied (s : LiSites sn50) : s.unoccupied = 12 := s.unoccupied_formula

end LGPS.Examples
