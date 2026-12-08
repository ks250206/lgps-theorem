module

public import LGPS.Framework

@[expose] public section

namespace LGPS.Framework
variable {n : ℕ}

/-- Each operation changes one atom in the integer counts, or 1/n per formula unit. -/
def subPToGe (c : Framework n) (hP : 0 < c.P) : Framework n :=
  { c with
    Li := c.Li + 1
    P := c.P - 1
    Ge := c.Ge + 1
    neutral := by have := c.neutral; omega
    cation_sites := by have := c.cation_sites; omega }

def subGeToSi (c : Framework n) (hGe : 0 < c.Ge) : Framework n :=
  { c with
    Ge := c.Ge - 1
    Si := c.Si + 1
    neutral := by have := c.neutral; omega
    cation_sites := by have := c.cation_sites; omega }

def subGeToSn (c : Framework n) (hGe : 0 < c.Ge) : Framework n :=
  { c with
    Ge := c.Ge - 1
    Sn := c.Sn + 1
    neutral := by have := c.neutral; omega
    cation_sites := by have := c.cation_sites; omega }

/-- Replace one S by Cl and remove one Li at fixed tetrahedral-cation counts. -/
def dopeCl (c : Framework n) (hS : 0 < c.S) (hLi : 0 < c.Li) : Framework n :=
  { c with
    Li := c.Li - 1
    S := c.S - 1
    Cl := c.Cl + 1
    neutral := by have := c.neutral; omega
    anion_sites := by have := c.anion_sites; omega }

theorem isovalent_li (c : Framework n) (h : 0 < c.Ge) :
    (c.subGeToSi h).Li = c.Li ∧ (c.subGeToSn h).Li = c.Li := ⟨rfl, rfl⟩

theorem dopeCl_li (c : Framework n) (hS : 0 < c.S) (hLi : 0 < c.Li) :
    (c.dopeCl hS hLi).Li + 1 = c.Li := by
  change c.Li - 1 + 1 = c.Li
  omega

end LGPS.Framework
