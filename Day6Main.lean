-- SPDX-License-Identifier: Apache-2.0

import AoC
import Std.Data.HashMap

namespace Day6

abbrev AdjacencyList := Std.HashMap Nat (List Nat)
def emptyAdjacencyList : AdjacencyList := {}

structure Grid where
  private mk::
  grid: Array (Option Nat)
  width: Nat
deriving Repr

def Grid.init (size : Nat) : Grid :=
  { grid := Array.replicate (size * size) none, width := size }

def Grid.get (g : Grid) (x y : Nat) : Option Nat :=
  g.grid[y * g.width + x]!

def Grid.set (g : Grid) (x y : Nat) (val : Option Nat) : Grid :=
  { g with grid := g.grid.set! (y * g.width + x) val }

def Grid.getID (g : Grid) (id : Nat) : Option (Nat × Nat) := Id.run do
  for x in [0:g.width] do
    for y in [0:g.width] do
      if g.get x y == some id then
        return some (x, y)
  return none

def AdjacencyList.insertEdge (g : AdjacencyList) (a b : Nat) : AdjacencyList :=
  g.insert a (g.getD a [] ++ [b])
   |>.insert b (g.getD b [] ++ [a])

def connectedFromString (s : String) : Option (List (Nat × Nat)) :=
  match s.splitOn "-" with
  | [a, b] =>
    match a.toNat?, b.splitOn "," |> List.mapM String.toNat? with
    | some a', some bs => some (bs.map (fun b' => (a', b')))
    | _, _ => none
  | _ => none

-- Build an adjacency list representation of the graph from a list of edge strings.
def buildAdjacencyList (xs: List String) : Option AdjacencyList :=
  match xs.mapM connectedFromString with
  | some edges =>
      -- Build a list of edges to each node, represented by a pair (a,b)
      -- And insert (a, b) and (b, a) into the grid to make the adjacency list undirected
      some (edges.flatten.foldl (fun g (a, b) => AdjacencyList.insertEdge g a b) emptyAdjacencyList)
  | none => none

def parseFile (path : System.FilePath) : IO AdjacencyList := do
  let lines ← IO.FS.lines path
  match buildAdjacencyList lines.toList with
  | some grid => pure grid
  | none => throw (IO.userError s!"Failed to build grid from file: {path}")

-- A corner in the grid will have exactly 2 adjacent cells
def findCorners (grid : AdjacencyList) : Vector Nat 4 :=
  let corners := grid.fold (fun acc k v =>
    if v.length = 2 then k :: acc else acc
  ) []
  match corners with
  | [a, b, c, d] => #v[a, b, c, d]
  | _ => panic! "Expected exactly 4 corners"

def gridWidth (grid : AdjacencyList) : Nat :=
  Nat.sqrt grid.size

private def distancesFrom (grid : AdjacencyList) (start : Nat) : Std.HashMap Nat Nat := Id.run do
  let mut distances := ({} : Std.HashMap Nat Nat).insert start 0
  let mut frontier := [start]
  let mut distance := 0
  while !frontier.isEmpty do
    distance := distance + 1
    let mut next := []
    for node in frontier do
      for neighbor in grid.getD node [] do
        unless distances.contains neighbor do
          distances := distances.insert neighbor distance
          next := neighbor :: next
    frontier := next
  return distances

-- The center is the unique cell at equal shortest-path distance from all four corners.
def findCenter (grid : AdjacencyList) : Option Nat := do
  let corners := findCorners grid
  let otherDistances := [corners[1], corners[2], corners[3]].map (distancesFrom grid)
  let candidates := (distancesFrom grid corners[0]).fold (fun acc node distance =>
    if otherDistances.all (fun distances => distances.get? node == some distance) then
      node :: acc
    else acc
  ) []
  match candidates with
  | [center] => some center
  | _ => none

def findShortestPath (grid : AdjacencyList) (start : Nat) (goal : Nat) : List Nat := Id.run do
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
    for neighbor in grid.getD node [] do
      unless visited.contains neighbor do
        frontier := frontier.append [(neighbor, path ++ [neighbor])]
  return []

def getPathLen (grid : AdjacencyList) (start : Nat) (goal : Nat) : Nat :=
  (findShortestPath grid start goal).length

/-
  Get the corners of the grid in a sequence that goes around the perimeter.
  After this stage, the actual top left corner is not known and the rotation direction is not known either.
  The steps are:
   0. Get the 4 corners of the grid.
   1. Start with one corner.
   2. Find the next corner that is adjacent along the perimeter, this is one of the 2 remaining with the short distance.
   3. Continue until all corners are arranged in sequence around the perimeter.
-/
def findCornersArrangement (grid : AdjacencyList) : Vector Nat 4 := Id.run do
  let width := gridWidth grid
  let corners := findCorners grid
  let corner1 := corners[0]
  let (neighbours, far) := corners.toList.tail.partition (fun c => getPathLen grid corner1 c = width)
  #v[corner1, neighbours.head!, far.head!, neighbours.tail.head!]

def intersection (al : AdjacencyList) (i j exclude : Nat) : Option Nat :=
  let top := al.get! i
  let left := al.get! j
  top.find? (fun node => node != exclude && left.contains node)

def fillGrid (corners: Vector Nat 4) (al: AdjacencyList) : Grid := Id.run do
  let size := gridWidth al
  let mut g := Grid.init size
  -- Fill in the corners
  --let cornerCoords := corners.toList.zip [(0, 0), (0, size - 1), (size - 1, size - 1), (size - 1, 0)]
  --for (corner, (x, y)) in cornerCoords do
  --  g := g.set x y (some corner)
  -- Fill the corners and the edges of the grid between the corners. We just have to follow the path.
  -- (0, 0) -> (0, size - 1)
  let path := findShortestPath al corners[0] corners[1]
  for hi: i in [0:path.length] do
    let (x, y) := (0, i)
    g := g.set x y (some path[i])
  -- (0, size - 1) -> (size - 1, size - 1)
  let path := findShortestPath al corners[1] corners[2]
  for hi: i in [0:path.length] do
    let (x, y) := (i, size - 1)
    g := g.set x y (some path[i])
  -- (size - 1, size - 1) -> (size - 1, 0)
  let path := findShortestPath al corners[2] corners[3]
  for hi: i in [0:path.length] do
    let (x, y) := (size - 1, size - 1 - i)
    g := g.set x y (some path[i])
  -- (size - 1, 0) -> (0, 0)
  let path := findShortestPath al corners[3] corners[0]
  for hi: i in [0:path.length] do
    let (x, y) := (size - 1 - i, 0)
    g := g.set x y (some path[i])
  for y in [1:size-1] do
    for x in [1:size-1] do
      let some top := g.get x (y-1) | panic! s!"No top at ({x}, {y-1})"
      let some left := g.get (x-1) y | panic! s!"No left at ({x-1}, {y})"
      let some diagonal := g.get (x-1) (y-1) | panic! s!"No diagonal at ({x-1}, {y-1})"
      -- The upper-left cell is also adjacent to both the top and left cells.
      match intersection al top left diagonal with
      | some ID => g := g.set x y (some ID)
      | none => panic! s!"No intersection found at ({x}, {y})"
  return g

def Grid.isValid (grid: Grid) (assumptions: List (Nat × (Nat × Nat))) : Option (Nat × Nat) := Id.run do
  let mut offsets : List (Nat × Nat) := []
  for (node, (x, y)) in assumptions do
    let some (x', y') := grid.getID node | return none
    -- Achtung ! These are Nats and will create a false result.
    offsets := (x - x', y - y') :: offsets
  if offsets.all (fun (dx, dy) => dx == offsets[0]!.1 && dy == offsets[0]!.2) then
    some offsets[0]!
  else
    none

/-
  We know in assumptions the coordinates of certain nodes.
  But we do not know the orientation of the grid.
  To determine the orientation we need to:
   - determine the center of the grid
   - find the shortest paths between the center and the known nodes
   - test amongst the 4 possible iterator (+1,+0), (0,+1), (-1,+0), (0,-1) which one allows the known nodes to match their assumed coordinates
-/
--def findOrientation (grid : Grid) (assumptions: List (Nat × (Nat × Nat))) (node : Nat) : Option (Nat × Nat) := sorry

private def rotateLeft (v : Vector α n) (k : Nat) : Vector α n :=
  Vector.ofFn fun i : Fin n =>
    v[(i.val + k) % n]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))

end Day6

open Day6 in
def main (_args : List String) : IO UInt32 := do
  let log ← AoC.mkLogger

  let adjacencyList ← parseFile "Day6-1.txt"

  let some center := findCenter adjacencyList
    | throw (IO.userError "Grid has no unique center equidistant from four corners")
  AoC.checkAnswer log "Grid center" center 1142

  let corners := findCornersArrangement adjacencyList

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
    if let some (offx, offy) := filledGrid.isValid assumptions then
        if let some goal := filledGrid.getID 2026 then
          AoC.checkAnswer log "ID 2026 is located at" (goal.1 + offx, goal.2 + offy) (35, 57)

  pure 0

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

#guard findCorners testAL = #v[7, 4, 3, 2]
#guard gridWidth testAL = 3
#guard findCenter testAL = some 6

#guard findShortestPath testAL 1 7 = [1, 6, 8, 7]
#guard findShortestPath testAL 1 2 = [1, 4, 9, 2]
#guard findShortestPath testAL 1 3 = [1, 3]

#guard findCornersArrangement testAL = #v[ 7, 3, 4, 2]

#guard (fillGrid #v[7, 3, 4, 2] testAL).get 1 1 = some 6
#guard (fillGrid #v[7, 3, 4, 2] testAL).getID 5 = some (1, 0)
#guard (fillGrid #v[7, 3, 4, 2] testAL).getID 42 = none

--#eval findCoordinates testGrid [(1,(11,20)), (2,(10,20)), (3,(12,20))] 7
--#guard findCoordinates testGrid [(1,(11,20)), (2,(10,20)), (3,(12,20))] 7 = some (12, 22)


end Tests
