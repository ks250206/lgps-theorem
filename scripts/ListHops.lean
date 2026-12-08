import LGPS.Periodic

open LGPS.Kuhn298

/-- Emit exact geometry for an independent comparison with the published CSV. -/
def main : IO Unit := do
  for i in List.finRange 32 do
    for j in List.finRange 32 do
      if i < j && candidate i j then
        let t := shift i j
        let close := if closePair i j then 1 else 0
        IO.println s!"{i.val},{j.val},{t.a},{t.b},{t.c},{distanceSq i j},{close}"
