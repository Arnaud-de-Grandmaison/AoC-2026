-- SPDX-License-Identifier: Apache-2.0

import AoC
import Std.Data.HashMap

namespace Day7

inductive Instruction
| At (name : String) (x y : Int)
| Offset (name : String) (dx dy : Int) (fromName : String)
| Between (name: String) (names: String × String)
deriving Repr, BEq

private def parseSigned (s : String) : Option Int :=
  if s.startsWith "+" then
    (s.drop 1).toNat?.map Int.ofNat
  else if s.startsWith "-" then
    s.toInt?
  else
    none

private def isName (s : String) : Bool :=
  !s.isEmpty && s.toList.all (fun c => c.isAlphanum || c == '_')

def Instruction.parse (s : String) : Option Instruction := do
  let name :: "is" :: body := s.splitOn " " | none
  guard (isName name)
  match body with
  | ["at", coords] =>
    let [x, y] := coords.splitOn "," | none
    return .At name (← x.toInt?) (← y.toInt?)
  | [coords, "from", fromName] =>
    guard (isName fromName)
    let [dx, dy] := coords.splitOn "," | none
    return .Offset name (← parseSigned dx) (← parseSigned dy) fromName
  | ["between", name1, "and", name2] =>
    guard (isName name1 && isName name2)
    return .Between name (name1, name2)
  | _ => none

abbrev Locations := Std.HashMap String (Int × Int)
def Locations.empty : Locations := {}

/-
Place instructions on a 2D grid to determine the locations of named points.
  1. split all the instructions in 2 groups: the .AT group, and the "others" group (.Offset, .Between)
  2. place all .At group instructions, that's the easy thing to do.
  3. the "others" (.Offset, .Between) instructions is now a worklist that we iterate on until its empty.
-/
def place1 (instructions: List Instruction) (init: Locations): Locations := Id.run do
  let (Ats, Others) := instructions.partition (fun i =>
    match i with
    | Instruction.At _ _ _ => true
    | _ => false
  )
  let mut locs := Ats.foldl (fun acc i =>
              match i with
              | Instruction.At name x y => acc.insert name (x, y)
              | _ => acc) init

  let mut WorkList := Others
  while !WorkList.isEmpty do
    let mut newWorkList := []
    -- process the worklist here
    for i in WorkList do
      match i with
      | Instruction.Offset name dx dy fromName =>
        if let some (x, y) := locs.get? fromName then
          locs := locs.insert name (x + dx, y + dy)
        else
          newWorkList := i :: newWorkList
      | Instruction.Between name (name1, name2) =>
        match locs.get? name1, locs.get? name2 with
        | some (x1, y1), some (x2, y2) =>
          locs := locs.insert name ((x1 + x2) / 2, (y1 + y2) / 2)
        | _, _ =>
          newWorkList := i :: newWorkList
      | Instruction.At name _x _y => panic s!"Unexpected .At instruction in worklist: {name}"

    if WorkList.length == newWorkList.length then
      return panic "No progress made in worklist processing"
    else
      WorkList := newWorkList.reverse -- update the worklist with items that couldn't be processed
  locs

/-
Use a different approach to determine the placement of SHOVEL, as there seems to be locations
that are referenced but they can not be located.

Instead of proceeding bottom to top like in place1, Start from the goal SHOVEL, and add the
dependency tree in a worklist. Processing it backwards will enable place1 to complete.
-/
def deps (shovel: String) (instructions: List Instruction) : List Instruction := Id.run do
  let mut workList := [shovel]
  let mut result := []
  while true do
    let name :: rest := workList | break
    workList := rest
    for i in instructions do
      match i with
      | Instruction.At n _x _y =>
        if n == name then
          result := i :: result
      | Instruction.Offset n _dx _dy fromName =>
        if n == name then
          result := i :: result
          workList := fromName :: workList
      | Instruction.Between n (name1, name2) =>
        if n == name then
          result := i :: result
          workList := name1 :: workList
          workList := name2 :: workList
  result.reverse

/-
  deps2 is very similar in spirit to deps, but it should also process backward edges
-/
def deps2 (shovel: String) (instructions: List Instruction) : List Instruction := Id.run do
  let mut workList := [shovel]
  let mut result := []
  while true do
    let name :: rest := workList | break
    workList := rest
    for i in instructions do
      match i with
      | Instruction.At n _x _y =>
        if n == name then
          result := i :: result
      | Instruction.Offset n _dx _dy fromName =>
        if n == name then
          result := i :: result
          workList := fromName :: workList
      | Instruction.Between n (name1, name2) =>
        if n == name then
          result := i :: result
          workList := name1 :: workList
          workList := name2 :: workList
  result.reverse

def parseInstructions (path : System.FilePath) : IO (List Instruction) := do
  let lines ← IO.FS.lines path
  match lines.mapM Instruction.parse with
  | some instructions => pure instructions.toList
  | none => panic "Failed to parse instructions"

end Day7

open Day7 in
def main (_args : List String) : IO UInt32 := do
  let log ← AoC.mkLogger

  let instructions ← parseInstructions "Day7-1.txt"
  let locations := place1 (deps "SHOVEL" instructions) Locations.empty
  let some shovelLocation := locations.get? "SHOVEL"
    | throw (IO.userError "SHOVEL location not found")

  AoC.checkAnswer log "Shovel center" shovelLocation (19621, 15815)

  let locations2 := place1 (deps2 "X" instructions) locations
  let some XLocation := locations2.get? "X"
    | throw (IO.userError "X location not found")
   AoC.checkAnswer log "X location" XLocation (19621, 15815)

  pure 0

section Tests
open Day7

def test : List String := [
  "A is at 10606,13707",
  "B is +17,-161 from A",
  "C is -91,+60 from D",
  "E is at 10379,13888",
  "G is +0,-0 from H",
  "SHOVEL is between F and C",
  "F is at 9960,13817",
  "D is between E and B",
]

def testInstructions : List Instruction  := (test.mapM Instruction.parse).getD []

#guard testInstructions == [
  .At "A" 10606 13707,
  .Offset "B" 17 (-161) "A",
  .Offset "C" (-91) 60 "D",
  .At "E" 10379 13888,
  .Offset "G" 0 0 "H",
  .Between "SHOVEL" ("F", "C"),
  .At "F" 9960 13817,
  .Between "D" ("E", "B")
]

def locations := place1 (deps "SHOVEL" testInstructions) Locations.empty

#guard locations.get? "SHOVEL" == some (10185, 13797)

end Tests
