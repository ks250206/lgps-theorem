module

public import LGPS.TransverseResults

@[expose] public section

namespace LGPS.Transverse

/-- The finer metric grid reproduces every edge length and image of the original LGPS model. -/
theorem standard_metric_agrees : ∀ i j, standard.shift i j = Kuhn298.shift i j ∧
    standard.squared i j = 100 * Kuhn298.distanceSq i j := by decide

/-- At 3.30 Å, simultaneous Li2/Li4 removal in LPSBr still permits both translations. -/
theorem bromide_bypass_at_330 :
    bromide.Reach .both (3300000000^2) (atCell 20 0 0 0) (atCell 20 1 0 0) ∧
    bromide.Reach .both (3300000000^2) (atCell 20 0 0 0) (atCell 20 0 1 0) :=
  ⟨reach_mono (by decide) bromide_both.alongA, reach_mono (by decide) bromide_both.alongB⟩

/-- Li1/Li3 column near (¼ or ¾, ¼ or ¾) in the LPSI origin-1 cell. -/
def iodideLane (i : Fin 24) : Bool × Bool := ((iodide.pos i).x ≥ 5000, (iodide.pos i).y ≥ 5000)
def iodideColumn (v : Vertex 24) := (v.cell.a, v.cell.b, iodideLane v.site)

/-- Stronger than the absence of a full-cell translation: no crossing between
individual Li1/Li3 columns, even within one unit cell. -/
theorem iodide_cut_at_330 {u v} (path : iodide.Reach .both (3300000000^2) u v) :
    iodideColumn u = iodideColumn v := by
  have edges : ∀ i j, iodide.available .both i j = true → iodide.squared i j ≤ 3300000000^2 →
      (iodide.shift i j).a = 0 ∧ (iodide.shift i j).b = 0 ∧ iodideLane i = iodideLane j := by decide
  induction path with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨allowed, dist, dest⟩ := step
    obtain ⟨ha, hb, hl⟩ := edges _ _ allowed dist
    exact ih.trans ((show _ = iodideColumn (iodide.advance _ _) by
      simp [iodideColumn, Lattice.advance, ha, hb, hl]).trans (congrArg iodideColumn dest))

end LGPS.Transverse
