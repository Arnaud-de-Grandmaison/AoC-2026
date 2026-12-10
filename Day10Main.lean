-- SPDX-License-Identifier: Apache-2.0

import AoC
import Std.Data.HashMap

namespace Day10

inductive Direction
| Up
| Down
| Left
| Right
deriving Repr, BEq, Inhabited

def Direction.all : List Direction := [Direction.Up, Direction.Down, Direction.Left, Direction.Right]

def Direction.offset : Direction → Int × Int
| Up => (0, -1)
| Down => (0, 1)
| Left => (-1, 0)
| Right => (1, 0)

def Direction.move (d : Direction) (xy : Int × Int) : Int × Int :=
  let (dx, dy) := Direction.offset d
  (xy.1 + dx, xy.2 + dy)

def Direction.fromOffset (dx dy : Int) : Option Direction :=
  match (dx, dy) with
  | (0, -1) => some Up
  | (0, 1) => some Down
  | (-1, 0) => some Left
  | (1, 0) => some Right
  | _ => none

def Direction.toChar : Direction → Char
| Up => 'U'
| Down => 'D'
| Left => 'L'
| Right => 'R'

structure Map where
  -- Our map is represented as an adjacency list
  adj : Std.HashMap (Int × Int) (List (Int × Int)) := {}
  robots : List (Int × Int) := []
  shelters : List (Int × Int) := []
  width : Nat := 0
  height : Nat := 0
deriving Repr, Inhabited

def Map.insert_edge (m : Map) (source dest : Int × Int) : Map :=
  { m with adj := m.adj.insert dest (m.adj.getD dest [] ++ [source]) }

def Map.parse(lines: List String) : Map := Id.run do
  let t : Array (Array Char) := lines.toArray.map fun line => line.foldl (init := #[]) Array.push
  let height : Nat := t.size
  let some firstRow := t[0]? | return panic! "Empty map"
  let width := firstRow.size
  if hRectangular : t.all (fun row => row.size == width) = true then
    have all_rows_eq_width (i : Nat) (hi : i < t.size) : t[i].size = width :=
      beq_iff_eq.mp (Array.all_eq_true.mp hRectangular i hi)

    let isWalkable := fun (c: Char) => c = '.' || c = '@' || c = 'S'

    let mut m : Map := {}
    let mut robots : List (Int × Int) := []
    let mut shelters : List (Int × Int) := []
    for hj: j in 0...height do
      have hjBound : j < t.size := (Std.Rco.mem_iff.mp hj).2
      for hi: i in 0...width do
        have hiBound : i < t[j].size := by
          rw [all_rows_eq_width j hjBound]
          exact (Std.Rco.mem_iff.mp hi).2
        let tile := t[j][i]'hiBound
        let x : Int := Int.ofNat i
        let y : Int := Int.ofNat j
        if isWalkable tile then
          for dir in Direction.all do
            let (nx, ny) := dir.move (x, y)
            if h : 0 ≤ nx ∧ nx < (width : Int) ∧ 0 ≤ ny ∧ ny < (height : Int) then
              have hyBound : ny.toNat < t.size := by
                change ny.toNat < height
                omega
              have hxBound : nx.toNat < t[ny.toNat].size := by
                rw [all_rows_eq_width ny.toNat hyBound]
                omega
              if isWalkable (t[ny.toNat][nx.toNat]'hxBound) then
                m := Map.insert_edge m (x, y) (nx, ny)
        if tile == '@' then robots := (x, y) :: robots
        if tile == 'S' then shelters := (x, y) :: shelters
    { m with robots := robots.reverse, shelters := shelters.reverse, width := width, height := height }
  else
    return panic! "Inconsistent row width"

def Map.findShortestPath (m : Map) (start goal : Int × Int) : Option (List (Int × Int)) := Id.run do
  let mut front := [[start]]
  let mut back := []
  let mut visited : Std.HashSet (Int × Int) := ({} : Std.HashSet _).insert start
  while let (path@(position :: _)) :: rest := front do
    front := rest
    if position == goal then
      return some path.reverse
    for neighbor in m.adj.getD position [] do
      unless visited.contains neighbor do
        visited := visited.insert neighbor
        back := (neighbor :: path) :: back
    -- New paths are pushed onto the back in reverse arrival order.
    if front.isEmpty then
      front := back.reverse
      back := []
  none

def pathToString (path : List (Int × Int)) : String :=
  let steps := List.zipWith (fun (x1, y1) (x2, y2) =>
    match Direction.fromOffset (x2 - x1) (y2 - y1) with
    | some direction => direction.toChar
    | none => '?') path path.tail
  String.ofList steps

def solve1 (m : Map) : Nat := Id.run do
  let mut total  : Nat:= 0
  for (robot, shelter) in List.zip m.robots m.shelters do
    match m.findShortestPath robot shelter with
    | some path => total := total + path.length - 1
    | none => ()
  total

def readAllMaps (path : System.FilePath) : IO (List Map) := do
  let lines ← IO.FS.lines path
  let blocks := lines.toList.splitOnP (fun line => line.trimAscii.isEmpty)
  pure ((blocks.filter (fun block => !block.isEmpty)).map Map.parse)

end Day10

open Day10 in
def main (_args : List String) : IO UInt32 := do

  let log ← AoC.mkLogger

  let maps ← readAllMaps "Day10-1.txt"
  let results := maps.map solve1
  let score := results.prod

  AoC.checkAnswer log "Step 1 score " score 40356020224

  pure 0

section Tests
open Day10

#guard (Map.parse ["@.S", "..."]).findShortestPath (0, 0) (2, 0) ==
  some [(0, 0), (1, 0), (2, 0)]

def map1S : List String := [
  "###################",
  "#@#...#@....#@....#",
  "#.#.#.#.###.#.#####",
  "#...#.#.#.#.#.#...#",
  "#.#####.#.#.#.#.#.#",
  "#....S#...#S#...#S#",
  "###################"
]
def map2S : List String := [
  "#########################",
  "#@..#.#@....#@..#.#@....#",
  "#.###.#.#####.#.#.#####.#",
  "#.....#.#...#.#.#.#.#...#",
  "#####.#.#.###.###.#.#.###",
  "#....S#....S#....S#....S#",
  "#########################"
]
def map3S : List String := [
  "#########################",
  "#@..#...#@....#.#@......#",
  "#.#.#.#.#.#####.#.#.#####",
  "#.#...#.#.#.....#.#.....#",
  "#.#######.#.###.#.#####.#",
  "#...#...#.#...#.#.#...#.#",
  "#.#.#.###.###.#.#.###.#.#",
  "#.#....S#.....#S#...#..S#",
  "#########################"
]

def map1 := Map.parse map1S
def map2 := Map.parse map2S
def map3 := Map.parse map3S

#guard map1.robots == [(1, 1), (7, 1), (13, 1)]
#guard map1.shelters == [(5, 5), (11, 5), (17, 5)]

#guard pathToString (map1.findShortestPath (1, 1) (5, 5)).get! == "DDDDRRRR"
#guard pathToString (map1.findShortestPath (7, 1) (11, 5)).get! == "RRRRDDDD"
#guard pathToString (map1.findShortestPath (13, 1) (17, 5)).get! == "DDDDRRUURRDD"
#guard solve1 map1 == 28

#guard map2.robots == [(1, 1), (7, 1), (13, 1), (19, 1)]
#guard map2.shelters == [(5, 5), (11, 5), (17, 5), (23, 5)]
#guard solve1 map2 == 36

#guard map3.robots == [(1, 1), (9, 1), (17, 1)]
#guard map3.shelters == [(7, 7), (15, 7), (23, 7)]
#guard solve1 map3 == 48

end Tests
