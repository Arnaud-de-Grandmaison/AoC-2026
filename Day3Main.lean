-- SPDX-License-Identifier: Apache-2.0

namespace Day3

structure Map where
  private mk ::
  private data : Array Char
  width : Nat
  height : Nat
  private size_eq : data.size = height * width
deriving Repr

namespace Map

private def isValidMapLine (line : String) : Bool :=
  !line.isEmpty && line.all (fun c : Char => c == '#' || c == '.')

abbrev isValidAccess (m : Map) (x y : Nat) : Prop :=
  x < m.width ∧ y < m.height

def get (m : Map) (x y : Nat)
    (h : m.isValidAccess x y := by
      constructor <;> get_elem_tactic) : Char :=
  have index_inbound : y * m.width + x < m.data.size := calc
    y * m.width + x < y * m.width + m.width := Nat.add_lt_add_left h.1 _
    _ = (y + 1) * m.width := by simp [Nat.add_mul]
    _ ≤ m.height * m.width := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h.2)
    _ = m.data.size := m.size_eq.symm
  m.data[y * m.width + x]'index_inbound

def get? (m : Map) (x y : Nat) : Option Char :=
  if h : m.isValidAccess x y then
    some (m.get x y h)
  else
    none

def toString (m : Map) : String :=
  let rows := (List.range m.height).map fun y =>
    let row := m.data.extract (y * m.width) ((y + 1) * m.width)
    "  " ++ String.ofList row.toList
  "\n".intercalate ([s!"Map[{m.width}, {m.height}] = ["] ++ rows ++ ["]"])

instance : ToString Map where
  toString := Map.toString

def fromStringArray (lines : Array String) : Except String Map := do
  let some first := lines[0]? | throw "Empty map"
  if !lines.all isValidMapLine then
    throw "Invalid line in map"
  let width := first.length
  if h : lines.all (fun line => line.length == width) then
    let data := lines.flatMap (fun line => line.toList.toArray)
    have sizes : lines.map (fun line => line.toList.toArray.size) = lines.map (fun _ => width) := by
      apply Array.map_congr_left
      intro line member
      have lineWidth := Array.all_eq_true_iff_forall_mem.mp h line member
      simpa [beq_iff_eq, String.length_toList] using lineWidth
    have size_eq : data.size = lines.size * width := by
      rw [Array.size_flatMap, sizes, Array.map_const', Array.sum_replicate_nat]
    return ⟨data, width, lines.size, size_eq⟩
  else
    throw "Inconsistent line lengths"

end Map

-- Count all squares in the map.
def countSquares (m : Map) : Nat := Id.run do
  let mut count : Nat := 0
  for hx : x in [0:m.width] do
    for hy : y in [0:m.height] do
      if m.get x y == '#' then
        let sideLimit := min (m.width - x) (m.height - y)
        for side in [1:sideLimit] do
          if m.get? x (y + side) == some '#' &&
              m.get? (x + side) y == some '#' &&
              m.get? (x + side) (y + side) == some '#' then
            count := count + 1
  count

-- Each rotated square has a unique topmost corner (x, y).
-- A down-right edge (dx, dy) gives a perpendicular down-left edge (-dy, dx).
def countRotatedSquares (m : Map) : Nat := Id.run do
  let mut count : Nat := 0
  for hx : x in [0:m.width] do
    for hy : y in [0:m.height] do
      if m.get x y == '#' then
        -- Leave at least one row for dx and keep the left corner in bounds.
        for dy in [1:min (x + 1) (m.height - y - 1)] do
          let dxLimit := min (m.width - x) (m.height - y - dy)
          for dx in [1:dxLimit] do
            if m.get? (x + dx) (y + dy) == some '#' &&
                m.get? (x - dy) (y + dx) == some '#' &&
                m.get? (x - dy + dx) (y + dy + dx) == some '#' then
              count := count + 1
  count

def parseFile (path : System.FilePath) : IO Map := do
  let lines ← IO.FS.lines path
  IO.ofExcept (Map.fromStringArray lines)

end Day3

def main (args : List String) : IO UInt32 := do
  let appName := (← IO.appPath).fileStem.getD "aoc"
  let log := fun (message : String) => IO.println s!"{appName}: {message}"
  let verbose := args.contains "--verbose" || args.contains "-v"

  let m <- Day3.parseFile "Day3-1.txt"
  if verbose then
    log s!"map = {m}"

  let numSquaresStep1 := Day3.countSquares m
  log s!"countSquares = {numSquaresStep1}"

  let numSquaresStep1Expected : Nat := 355
  if numSquaresStep1 != numSquaresStep1Expected then
    log s!"numSquaresStep1 = {numSquaresStep1}"
    throw (IO.userError s!"Test failed: got {numSquaresStep1}, expected {numSquaresStep1Expected}")

  let numSquaresStep2 := numSquaresStep1 + Day3.countRotatedSquares m
  log s!"countSquaresR = {numSquaresStep2}"

  let numSquaresStep2Expected : Nat := 1573
  if numSquaresStep2 != numSquaresStep2Expected then
    log s!"numSquaresStep2 = {numSquaresStep2}"
    throw (IO.userError s!"Test failed: got {numSquaresStep2}, expected {numSquaresStep2Expected}")

  pure 0

section Tests
open Day3

#guard Map.isValidMapLine "#...#" = true
#guard Map.isValidMapLine ".#..#" = true
#guard Map.isValidMapLine ".##.." = true
#guard Map.isValidMapLine "abc" = false
#guard Map.isValidMapLine "" = false -- in an empty Map

#guard (Map.fromStringArray #["#..", ".##"]).toOption.map (fun m =>
  (m.width, m.height, m.get? 1 2, m.get? 0 3, m.get? 2 1)) ==
  some (3, 2, none, none, some '#')

private def t1_1 := #[
  "#...#",
  ".....",
  ".....",
  ".....",
  "#...#",
]
private def t1_2 := #[
  ".#..#",
  ".....",
  ".....",
  ".#..#",
  ".....",
]
private def t1_3 := #[
  ".....",
  ".....",
  ".##..",
  ".##..",
  ".....",
]
private def t1_4 := #[
  "#.###",
  ".##.#",
  "##.##",
  ".#.#.",
  ".##.#",
]

private def t2_1 := #[
  "#..#",
  ".##.",
  ".##.",
  "#..#",
]
private def t2_2 := #[
  "#...#",
  ".....",
  "..#.#",
  ".....",
  "#.#.#",
]
private def t2_3 := #[
  "#...#..",
  ".......",
  "..#...#",
  ".......",
  "#...#..",
  ".......",
  "..#...#",
]
private def t2_4 := #[
  ".##..",
  ".##.#",
  ".....",
  "#.##.",
  "..##.",
]

private def t3_1 := #[
  "#.#.#",
  ".....",
  "#.#.#",
  ".....",
  "#.#.#"
]

private def t4_1 := #[
  "#####",
  "#####",
  "#####",
  "#####",
  "#####",
]

private def countOn (count : Map → Nat) (lines : Array String) : Option Nat :=
  (Map.fromStringArray lines).toOption.map count

#guard countOn countSquares t1_1 == some 1
#guard countOn countSquares t1_2 == some 1
#guard countOn countSquares t1_3 == some 1
#guard countOn countSquares t1_4 == some 1

#guard countOn countSquares t2_1 == some 2
#guard countOn countSquares t2_2 == some 2
#guard countOn countSquares t2_3 == some 2
#guard countOn countSquares t2_4 == some 2

#guard countOn countSquares t3_1 == some 5
#guard countOn countSquares t4_1 == some 30

private def tr1_1 := #[
  "#...#",
  ".....",
  ".....",
  ".....",
  "#...#",
]
private def tr1_2 := #[
  ".#...",
  "....#",
  ".....",
  "#....",
  "...#.",
]
private def tr1_3 := #[
  "..#..",
  ".....",
  "#...#",
  ".....",
  "..#..",
]
private def tr1_4 := #[
  "....#..",
  ".......",
  "#......",
  ".......",
  "......#",
  ".......",
  "..#....",
]

private def tr2_1 := #[
  "#..#..#",
  ".......",
  ".......",
  "#..#..#",
  ".......",
  ".......",
  "#..#..#",
]
private def tr2_2 := #[
  "..#....",
  "....#..",
  ".#....#",
  "...#...",
  "#....#.",
  "..#....",
  "....#..",
]

private def tr3_1 := #[
  "#.###",
  ".##.#",
  "##.##",
  ".#.#.",
  ".##.#",
]

private def tr4_1 := #[
  "#######",
  "#######",
  "#######",
  "#######",
  "#######",
  "#######",
  "#######",
]

#guard countOn (fun m => countSquares m + countRotatedSquares m) tr1_1 == some 1
#guard countOn (fun m => countSquares m + countRotatedSquares m) tr1_2 == some 1
#guard countOn (fun m => countSquares m + countRotatedSquares m) tr1_3 == some 1
#guard countOn (fun m => countSquares m + countRotatedSquares m) tr1_4 == some 1

#guard countOn (fun m => countSquares m + countRotatedSquares m) tr2_1 == some 6
#guard countOn (fun m => countSquares m + countRotatedSquares m) tr2_2 == some 6

#guard countOn (fun m => countSquares m + countRotatedSquares m) tr3_1 == some 5

#guard countOn (fun m => countSquares m + countRotatedSquares m) tr4_1 == some 196

end Tests
