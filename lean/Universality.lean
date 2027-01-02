import Utmost
import Universality.M2N17
import Universality.M3N9
import Universality.M5N5
import Universality.M5N4
import Universality.M7N3
import Universality.M3N7
import Universality.M11N2
import Universality.M12N2
-- Rule 110 on finite configurations: `R110F` exact, and `R110H6` a UTM at
-- (6, 3) given `R110.Universal R110.ends101`, which fails (every finite row
-- eventually ends `1 0 1`, universality/rule110-engine.md §1, not in Lean).
import Universality.R110
-- `R110D63` a UTM at (6, 3) given `R110.Universal R110.eventD`, the event a
-- `D` glider makes at the wall (open).
import Universality.R110D63
-- `R110D36` the same at (3, 6), on the same event and the same padded tape.
import Universality.R110D36
-- `R110D122` the same at (12, 2): a cell is a marker `1` and its value.
import Universality.R110D122

-- Import completed, zero-sorry standard UTM proofs here.
import Universality.M14N2
import Universality.M4N5
import Universality.M2N14
import Universality.M2N13
import Universality.M3N8
import Universality.M8N3
