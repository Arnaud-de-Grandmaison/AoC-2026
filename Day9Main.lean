-- SPDX-License-Identifier: Apache-2.0

import AoC

namespace Day9

inductive Tile where
| Obstruction
| Damaged
| VTrace
| HTrace
| RBCorner
| LBCorner
| LTCorner
| RTCorner
deriving BEq, Repr, Inhabited

def Tile.toString : Tile → Char
  | .Obstruction => '#'
  | .VTrace => '|'
  | .HTrace => '-'
  | .Damaged => '.'
  | .RBCorner => 'F'
  | .LBCorner => '7'
  | .RTCorner => 'L'
  | .LTCorner => 'J'

def Tile.fromString? : Char → Option Tile
  | '#' => some .Obstruction
  | '|' => some .VTrace
  | '-' => some .HTrace
  | '.' => some .Damaged
  | 'F' => some .RBCorner
  | '7' => some .LBCorner
  | 'L' => some .RTCorner
  | 'J' => some .LTCorner
  | _ => none

def Tile.cost: Tile -> Nat
  | .VTrace => 2
  | .HTrace => 3
  | .RBCorner => 5
  | .LBCorner => 7
  | .RTCorner => 11
  | .LTCorner => 13
  | _ => 0

structure PCB where
  board : Array (Array Tile)
  deriving Repr, BEq, Inhabited

def PCB.toString (pcb : PCB) : String :=
  let rows := pcb.board.toList.map fun row =>
    String.ofList (row.toList.map Tile.toString)
  String.intercalate "\n" rows

instance : ToString PCB where
  toString := PCB.toString

def PCB.empty : PCB :=
  { board := Array.empty }

def PCB.width (pcb : PCB) : Nat :=
  if pcb.board.isEmpty then 0 else pcb.board[0]!.size

def PCB.height (pcb : PCB) : Nat :=
  pcb.board.size

def PCB.get! (pcb : PCB) (i j : Nat) : Tile :=
    pcb.board[j]![i]!

def PCB.getD (pcb : PCB) (i j : Nat) (default: Tile): Tile :=
    (pcb.board[j]?.bind (fun row => row[i]?)).getD default

def PCB.set! (pcb : PCB) (i j : Nat) (tile : Tile) : PCB :=
  let t := pcb.get! i j
  match t with
  | .Damaged =>
    { board := pcb.board.set! j (pcb.board[j]!.set! i tile) }
  | _ => panic! "Cannot set tile at non-damaged position"

def PCB.isDamaged (pcb : PCB) (i j : Nat) : Bool :=
  pcb.get! i j == .Damaged

def PCB.parseLines (lines : List String) : Option (Array (Array Tile)) := do
  let rows ← lines.mapM fun line => do
    let tiles ← line.toList.mapM Tile.fromString?
    pure tiles.toArray
  pure rows.toArray

def PCB.parse (path : System.FilePath) : IO PCB := do
  let lines ← IO.FS.lines path
  let some board := PCB.parseLines lines.toList
    | throw (IO.userError s!"Failed to parse PCB in {path}")
  return { board := board }

def PCB.cost (pcb : PCB) : Nat := Id.run do
  let mut c: Nat := 0
  for _hj: j in [0:pcb.board.size] do
    for _hi: i in [0:pcb.board[0]!.size] do
      c := c + (pcb.get! i j).cost * (j + 1 + i * 1000)
  c

private inductive Direction where
  | up | down | left | right
  deriving BEq

private def Tile.connections : Tile → List Direction
  | .VTrace => [.up, .down]
  | .HTrace => [.left, .right]
  | .RTCorner => [.up, .right]
  | .LTCorner => [.up, .left]
  | .RBCorner => [.down, .right]
  | .LBCorner => [.down, .left]
  | .Obstruction | .Damaged => []

-- Repair a damaged tile when exactly one trace shape fits its neighbours.
def PCB.deduceTile (pcb : PCB) (i j : Nat) : Option Tile := do
  guard (pcb.isDamaged i j)

  let tileAt (x y : Nat) : Tile := pcb.getD x y .Obstruction

  let up := if j > 0 then tileAt i (j - 1) else .Obstruction
  let down := tileAt i (j + 1)
  let left := if i > 0 then tileAt (i - 1) j else .Obstruction
  let right := tileAt (i + 1) j

  let candidates : List Tile := [.VTrace, .HTrace, .RTCorner, .LTCorner, .RBCorner, .LBCorner]
  let matching := candidates.filter fun tile =>
    let fits (side opposite : Direction) (neighbour : Tile) : Bool :=
      neighbour == .Damaged ||
        tile.connections.contains side == neighbour.connections.contains opposite
    fits .up .down up && fits .down .up down &&
      fits .left .right left && fits .right .left right

  match matching with
  | [tile] => some tile
  | _ => none

def PCB.fillDeduced (pcb : PCB) : PCB := Id.run do
  let mut myPcb := pcb
  while true do
    let mut anyChange := false

    for _hj: j in [0:myPcb.board.size] do
      for _hi: i in [0:myPcb.board[j]!.size] do
        if ¬myPcb.isDamaged i j then continue
        match myPcb.deduceTile i j with
        | some tile =>
          myPcb := PCB.set! myPcb i j tile
          anyChange := true
        | none => ()

    if ¬anyChange then break

  myPcb

end Day9

open Day9 in
def main (_args : List String) : IO UInt32 := do

  let log ← AoC.mkLogger

  let pcb ← PCB.parse "Day9-1.txt"

  let deduced := pcb.fillDeduced
  let deducedCost := deduced.cost

  AoC.checkAnswer log "Deduced cost" deducedCost 8116659078

  pure 0

section Tests
open Day9

def tiny : List String := [
  "F-7",
  "|#|",
  "L-J",
]

def tinyParsed :  PCB :=
  { board := (PCB.parseLines tiny).getD (Array.empty) }

#guard tinyParsed.cost == 50104

def test : List String := [
  "...#..",
  "......",
  "F...F.",
  "L..7..",
  "......",
  "...#..",
]

def testExpected : List String := [
  "F-7#F7",
  "L.....",
  "F..JF.",
  "L..7..",
  "F.....",
  "L-J#LJ"
]

def testPCB : PCB :=
  { board := (PCB.parseLines test).getD (Array.empty) }
def testExpectedPCB : PCB :=
  { board := (PCB.parseLines testExpected).getD (Array.empty) }

#guard ({ board := (PCB.parseLines test).getD #[] } : PCB).deduceTile 0 0 == some .RBCorner

def deduced := testPCB.fillDeduced

#guard deduced == testExpectedPCB
#guard deduced.cost == 290521

def larger : List String := [
  "..........",
  ".|.F..|...",
  "..|....-..",
  "...L.F-..J",
  "L...#...-.",
  ".....-...|",
  "..7#L..|..",
  "|.........",
  "..||..-.-.",
  "..........",
]

def largerDeduced : List String := [
  "F7F-.....7",
  "|||F..|L..",
  "..||FJL-..",
  "...LJF-..J",
  "L..7#L..-7",
  "F..JF-.F7|",
  "|F7#L..|||",
  "|||F...JLJ",
  "||||..---7",
  "LJLJL----J",
]

def ldParsed : PCB :=
  { board := (PCB.parseLines largerDeduced).getD (Array.empty) }

#guard ldParsed.cost == 1853455

end Tests
