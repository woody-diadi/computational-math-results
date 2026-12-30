import Rectangle
import Strip
import AllBoards
import Path
import Layers
import LocalTriple
import CutCounts
import Wires
import Attainment
import Bridge
import Packed
import Minimum
import Enumeration
import Residual
import Assembly
import Product
import CutProduct
import Line
import Linewise
import Rows
import Pair
import Two
import Independent
import Triple
import TripleEdges
import TripleCount
import Transpose
import Factors
import Family
import Zones
import ZoneSizes
import ZoneFlags
import Quarter
import GeneralSlabs
import OddZones
import OddSizes
import OddFlags
import OddShort
import OddArea
import Transfer
import Ports
import CapGeometry
import AnyParity
import EvenZones
import EvenFlags
import EvenSizes
import EvenCapFactor
import PortEdges
import CapParity
import CapCoordinates
import PortClosure
import Observed
import DecodePorts
import CapWinning
import CapCount
import ScalarMGF
import RectangleRelease
import Lean.Util.CollectAxioms
open Lean Elab Command
/-! Verify every public theorem in the project namespaces (including imported project modules). -/
run_cmd do
  let env ← getEnv
  let names := env.constants.toList.filterMap fun (n, c) =>
    if n.toString.startsWith "Rectangle" && c.isTheorem then some n else none
  if names.length < 100 then throwError "too few project declarations imported: {names.length}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let (_, totals) := ((names.forM Lean.CollectAxioms.collect).run env).run {}
  let used := totals.axioms
  for x in used do
    unless allowed.contains x do throwError "unexpected project axiom: {x}"
  logInfo m!"Checked every public Rectangle* theorem: {names.length}. Transitive axioms: {used}."
