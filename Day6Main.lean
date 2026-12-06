-- SPDX-License-Identifier: Apache-2.0

import AoC
import Std.Data.HashMap

namespace Day6

abbrev AdjacencyList := Std.HashMap Nat (List Nat)
def emptyAdjacencyList : AdjacencyList := {}

def AdjacencyList.insertEdge (g : AdjacencyList) (a b : Nat) : AdjacencyList :=
  g.insert a (g.getD a [] ++ [b])
   |>.insert b (g.getD b [] ++ [a])

def connectedFromString (s : String) : Option (List (Nat × Nat)) := do
  let [source, destinations] := s.splitOn "-" | none
  let sourceID ← source.toNat?
  let destinationIDs ← (destinations.splitOn ",").mapM String.toNat?
  return destinationIDs.map (sourceID, ·)

-- Build an adjacency list representation of the graph from a list of edge strings.
def buildAdjacencyList (xs : List String) : Option AdjacencyList := do
  let edges ← xs.mapM connectedFromString
  return edges.flatten.foldl (fun g (a, b) => g.insertEdge a b) emptyAdjacencyList

-- A corner in the grid will have exactly 2 adjacent cells
def AdjacencyList.findCorners (al : AdjacencyList) : Vector Nat 4 :=
  let corners := al.fold (fun acc k v =>
    if v.length = 2 then k :: acc else acc
  ) []
  match corners with
  | [a, b, c, d] => #v[a, b, c, d]
  | _ => panic! "Expected exactly 4 corners"

def gridWidth (al : AdjacencyList) : Nat :=
  Nat.sqrt al.size

def parseFile (path : System.FilePath) : IO AdjacencyList := do
  let lines ← IO.FS.lines path
  match buildAdjacencyList lines.toList with
  | some grid => pure grid
  | none => throw (IO.userError s!"Failed to build grid from file: {path}")

def AdjacencyList.distancesFrom (al : AdjacencyList) (start : Nat) : Std.HashMap Nat Nat := Id.run do
  let mut distances := ({} : Std.HashMap Nat Nat).insert start 0
  let mut frontier := [start]
  let mut distance := 0
  while !frontier.isEmpty do
    distance := distance + 1
    let mut next := []
    for node in frontier do
      for neighbor in al.getD node [] do
        unless distances.contains neighbor do
          distances := distances.insert neighbor distance
          next := neighbor :: next
    frontier := next
  return distances

-- The center is the unique cell at equal shortest-path distance from all four corners.
def AdjacencyList.findCenter (al : AdjacencyList) : Option Nat := do
  let corners := al.findCorners
  let otherDistances := [corners[1], corners[2], corners[3]].map (AdjacencyList.distancesFrom al)
  let candidates := (AdjacencyList.distancesFrom al corners[0]).fold (fun acc node distance =>
    if otherDistances.all (fun distances => distances.get? node == some distance) then
      node :: acc
    else acc
  ) []
  match candidates with
  | [center] => some center
  | _ => none

def AdjacencyList.findShortestPath (al : AdjacencyList) (start : Nat) (goal : Nat) : List Nat := Id.run do
  let mut frontier := [(start, [start])]
  let mut visited := ({} : Std.HashSet Nat)
  while !frontier.isEmpty do
    let (node, path) := frontier.head!
    frontier := frontier.tail
    if node = goal then
      return path
    if visited.contains node then
      continue
    visited := visited.insert node
    for neighbor in al.getD node [] do
      unless visited.contains neighbor do
        frontier := frontier.append [(neighbor, path ++ [neighbor])]
  return []

/-- Order the corners around the perimeter from an arbitrary starting corner. -/
def AdjacencyList.findCornersArrangement (al : AdjacencyList) : Vector Nat 4 :=
  let sideDistance := gridWidth al - 1
  let corners := al.findCorners
  let first := corners[0]
  let distances := al.distancesFrom first
  let (adjacent, remaining) := corners.toList.tail.partition fun corner =>
    distances.get? corner == some sideDistance
  match adjacent, remaining with
  | [next, previous], [opposite] =>
    if distances.get? opposite == some (2 * sideDistance) then
      #v[first, next, opposite, previous]
    else
      panic! "Unexpected distance to the opposite corner"
  | _, _ => panic! "Expected two adjacent corners and one opposite corner"

def AdjacencyList.intersection (al : AdjacencyList) (i j exclude : Nat) : Option Nat :=
  let top := al.getD i []
  let left := al.getD j []
  top.find? (fun node => node != exclude && left.contains node)

structure Grid (width : Nat) where
  private mk::
  grid : Vector (Option Nat) (width * width)
deriving Repr, Inhabited

def Grid.init (width : Nat) : Grid width :=
  ⟨Vector.replicate (width * width) none⟩

def Grid.width {n : Nat} (_ : Grid n) : Nat := n

private theorem Grid.flatIndex_lt {width x y : Nat} (hx : x < width) (hy : y < width) :
    y * width + x < width * width := by
  calc
    y * width + x < y * width + width := Nat.add_lt_add_left hx _
    _ = (y + 1) * width := (Nat.succ_mul y width).symm
    _ ≤ width * width := Nat.mul_le_mul_right width hy

def Grid.get (g : Grid n) (x y : Nat) (hx : x < n) (hy : y < n) : Option Nat :=
  g.grid[y * n + x]'(Grid.flatIndex_lt hx hy)

def Grid.get? (g : Grid n) (x y : Nat) : Option Nat :=
  if h : x < n ∧ y < n then
    g.get x y h.1 h.2
  else
    none

def Grid.set (g : Grid n) (x y : Nat) (val : Option Nat) (hx : x < n) (hy : y < n) : Grid n :=
  { g with grid := g.grid.set (y * n + x) val (Grid.flatIndex_lt hx hy) }

def Grid.set! (g : Grid n) (x y : Nat) (val : Option Nat) : Grid n :=
  if h : x < n ∧ y < n then
    g.set x y val h.1 h.2
  else
    panic! "Index out of bounds in Grid.set"

def Grid.getID? (g : Grid n) (id : Nat) : Option (Nat × Nat) := Id.run do
  for hx : x in [0:g.width] do
    for hy : y in [0:g.width] do
      if g.get x y hx.upper hy.upper == some id then
        return some (x, y)
  return none

def fillGrid (corners : Vector Nat 4) (al : AdjacencyList) : Grid (gridWidth al) := Id.run do
  let size := gridWidth al
  let mut g := Grid.init size
  -- (0, 0) -> (0, size - 1)
  let path := al.findShortestPath corners[0] corners[1]
  for (node, i) in path.zipIdx do
    g := g.set! 0 i (some node)
  -- (0, size - 1) -> (size - 1, size - 1)
  let path := al.findShortestPath corners[1] corners[2]
  for (node, i) in path.zipIdx do
    g := g.set! i (size - 1) (some node)
  -- (size - 1, size - 1) -> (size - 1, 0)
  let path := al.findShortestPath corners[2] corners[3]
  for (node, i) in path.zipIdx do
    g := g.set! (size - 1) (size - 1 - i) (some node)
  -- (size - 1, 0) -> (0, 0)
  let path := al.findShortestPath corners[3] corners[0]
  for (node, i) in path.zipIdx do
    g := g.set! (size - 1 - i) 0 (some node)
  for hyRange : y in [1:size-1] do
    have hy := Nat.lt_of_lt_of_le hyRange.upper (Nat.sub_le size 1)
    have hyPrev := Nat.lt_of_le_of_lt (Nat.sub_le y 1) hy
    for hxRange : x in [1:size-1] do
      have hx := Nat.lt_of_lt_of_le hxRange.upper (Nat.sub_le size 1)
      have hxPrev := Nat.lt_of_le_of_lt (Nat.sub_le x 1) hx
      let some top := g.get x (y-1) hx hyPrev | panic! s!"No top at ({x}, {y-1})"
      let some left := g.get (x-1) y hxPrev hy | panic! s!"No left at ({x-1}, {y})"
      let some diagonal := g.get (x-1) (y-1) hxPrev hyPrev | panic! s!"No diagonal at ({x-1}, {y-1})"
      -- The upper-left cell is also adjacent to both the top and left cells.
      match al.intersection top left diagonal with
      | some ID => g := g.set x y (some ID) hx hy
      | none => panic! s!"No intersection found at ({x}, {y})"
  return g

def Grid.isValid (grid : Grid n) (assumptions : List (Nat × (Nat × Nat))) : Option (Int × Int) := Id.run do
  let mut offsets : List (Int × Int) := []
  for (node, (x, y)) in assumptions do
    let some (x', y') := grid.getID? node | return none
    let dx := (x: Int) - (x': Int)
    let dy := (y: Int) - (y': Int)
    offsets := (dx, dy) :: offsets
  if offsets.all (fun (dx, dy) => dx == offsets[0]!.1 && dy == offsets[0]!.2) then
    some offsets[0]!
  else
    none

private def rotateLeft (v : Vector α n) (k : Nat) : Vector α n :=
  Vector.ofFn fun i : Fin n =>
    v[(i.val + k) % n]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))

end Day6

open Day6 in
def main (_args : List String) : IO UInt32 := do
  let log ← AoC.mkLogger

  let adjacencyList ← parseFile "Day6-1.txt"

  let some center := adjacencyList.findCenter
    | throw (IO.userError "Grid has no unique center equidistant from four corners")
  AoC.checkAnswer log "Grid center" center 1142

  let corners := adjacencyList.findCornersArrangement

  let offsets := List.range corners.size
  let allArrangements :=
    offsets.map (rotateLeft corners) ++ offsets.map (rotateLeft corners.reverse)

  let assumptions := [
    (1, (47, 30)),
    (2, (29, 59)),
    (3, (56, 35))
  ]

  for arrangement in allArrangements do
    let filledGrid := fillGrid arrangement adjacencyList
    let some (offx, offy) := filledGrid.isValid assumptions | continue
    let some (x, y) := filledGrid.getID? 2026 | continue
    let answer := ((x : Int) + offx, (y : Int) + offy)
    AoC.checkAnswer log "ID 2026 is located at" answer (35, 57)
    return 0

  throw (IO.userError "No arrangement gives a location for ID 2026")

section Tests
open Day6

def test : List String := [
  "7-8",
  "6-9,8",
  "1-4,6",
  "5-7,6,2",
  "9-2,4",
  "3-1",
  "8-3",
]

#guard test.mapM connectedFromString == some [
  [(7, 8)],
  [(6, 9), (6, 8)],
  [(1, 4), (1, 6)],
  [(5, 7), (5, 6), (5, 2)],
  [(9, 2), (9, 4)],
  [(3, 1)],
  [(8, 3)]
]

def testAL := (buildAdjacencyList test).getD {}

#guard testAL.findCorners = #v[7, 4, 3, 2]
#guard gridWidth testAL = 3
#guard testAL.findCenter = some 6

#guard testAL.findShortestPath 1 7 = [1, 6, 8, 7]
#guard testAL.findShortestPath 1 2 = [1, 4, 9, 2]
#guard testAL.findShortestPath 1 3 = [1, 3]

#guard testAL.findCornersArrangement = #v[ 7, 3, 4, 2]

private def testGrid := fillGrid #v[7, 3, 4, 2] testAL

#guard testGrid.get? 1 1 = some 6
#guard testGrid.getID? 5 = some (1, 0)
#guard testGrid.getID? 42 = none

end Tests
