import Utmost.MacroGraph
import Utmost.MacroTest.T26
import Utmost.MacroTest.T26gen
import Utmost.MacroTest.T26graph
import Utmost.MacroTest.N34graph

/-!
# Tests of the macro-rule checker and macro graphs

`Utmost.Macro` checks symbolic rules (`checkRules_sound`); `Utmost.MacroGraph` checks graphs of
cell-only nodes and reduces `hE` to well-foundedness of the graph's transitions (`Graph.hE`).

- `T26`: six rules of T26 written by hand (crossings, `iterR`, induction on `x`, a halt).
- `T26gen`: T26's right pass over `(0 1)^x 1^y` and left pass over `1^x`, emitted by
  `utmost macro`.
- `T26graph`, `N34graph`: the graphs `utmost macro-graph --closed … --lean` builds for T26 and
  #34 (4 nodes, 82 edges; 3 nodes, 77 edges), checked by one `decide +kernel` each (3.6 s and
  1.0 s on an M5 Max).

See `decidability/targets/4x2-macro.md`.
-/
