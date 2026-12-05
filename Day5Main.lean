-- SPDX-License-Identifier: Apache-2.0

import AoC
import Std.Data.HashSet

namespace Day5

inductive Button where
  | Push : Nat → Button
  | Mul : Nat → Button
  | Div : Nat → Button
  | Repl : Nat → Nat → Button
  | Oct : Button
  | Bksp : Button
deriving Repr, BEq

def Button.toString : Button → String
  | .Push n => s!"[{n}]"
  | .Mul n => s!"[*{n}]"
  | .Div n => s!"[/{n}]"
  | .Repl n m => s!"[{n}->{m}]"
  | .Oct => "[oct]"
  | .Bksp => "[bksp]"

instance : ToString Button where
  toString := Button.toString

def Button.fromString (s : String) : Option Button := do
  guard (s.startsWith "[" && s.endsWith "]")
  let body := ((s.drop 1).dropEnd 1).toString
  if body == "oct" then return .Oct
  if body == "bksp" then return .Bksp
  if body.startsWith "*" then
    return .Mul (← (body.drop 1).toString.toNat?)
  if body.startsWith "/" then
    return .Div (← (body.drop 1).toString.toNat?)
  match body.splitOn "->" with
  | [n, m] => return .Repl (← n.toNat?) (← m.toNat?)
  | [n] => return .Push (← n.toNat?)
  | _ => none

abbrev Display := String

def initialDisplay : Display := "0"

private def value (display : Display) : Nat :=
  if display.isEmpty then 0 else display.toNat!

def apply (display : Display) (c : Button) : Display :=
  match c with
  | .Push n => if display = "0" then s!"{n}" else display ++ s!"{n}"
  | .Mul n => (value display * n).repr
  | .Div n => (value display / n).repr
  | .Repl n m' => display.replace n.repr m'.repr
  | .Oct => String.ofList (Nat.toDigits 8 (value display))
  | .Bksp => (display.dropEnd 1).toString

-- A command that would exceed the four-digit display is ignored.
def apply2 (display : Display) (c : Button) : Display :=
  let next := apply display c
  if next.length > 4 then display else next

private def sumReachable (buttons : List Button) (press : Display → Button → Display)
    (maxPresses : Option Nat) : Nat := Id.run do
  let mut frontier := [initialDisplay] -- Our WorkList
  let mut presses : Nat := 0 -- The number of Key pressed so far
  -- Record all seen displays
  let mut seen := (∅ : Std.HashSet Display).insert initialDisplay
  -- Now do a Bread First Search to explore all reachable displays within the press limit.
  while !frontier.isEmpty && maxPresses.all (presses < ·) do
    let mut nextFrontier := []
    for display in frontier do
      for button in buttons do
        let next := press display button
        unless seen.contains next do
          seen := seen.insert next
          nextFrontier := next :: nextFrontier
    frontier := nextFrontier
    presses := presses + 1
  return seen.toList.map value |>.foldl (· + ·) 0

def solve (buttons : List Button) : Nat :=
  sumReachable buttons apply (some 3)

def solve2 (buttons : List Button) : Nat :=
  sumReachable buttons apply2 none

end Day5

open Day5 in
def main (args : List String) : IO UInt32 := do
  let log ← AoC.mkLogger

  let buttons := [
    "[*9]", "[bksp]", "[1->9]", "[9]", "[0->6]", "[*8]", "[2]", "[/3]", "[oct]"
  ]
  let parsedButtons ← buttons.mapM fun label =>
    match Button.fromString label with
    | some button => pure button
    | none => throw (IO.userError s!"Invalid button: {label}")

  if AoC.isVerbose args then
      log s!"buttons = {buttons}"

  let resultStep1 := solve parsedButtons
  AoC.checkAnswer log "Result Step 1" resultStep1 24948

  let resultStep2 := solve2 parsedButtons
  AoC.checkAnswer log "Result Step 2" resultStep2 37933554

  pure 0

section Tests
open Day5

#guard Button.fromString "[9]" == some (.Push 9)
#guard Button.fromString "[oct]" == some (.Oct)
#guard Button.fromString "[bksp]" == some (.Bksp)
#guard Button.fromString "[*9]" == some (.Mul 9)
#guard Button.fromString "[/2]" == some (.Div 2)
#guard Button.fromString "[1->9]" == some (.Repl 1 9)

-- Some round-trip tests for button parsing
#guard ([.Push 12, .Mul 9, .Div 2, .Repl 1 9, .Oct, .Bksp] : List Button).all
  (fun button => Button.fromString (toString button) == some button)
#guard ["[12]", "[*9]", "[/2]", "[1->9]", "[oct]", "[bksp]"].all
  (fun label => (Button.fromString label).map Button.toString == some label)

def test1 : List String := ["[9]", "[*9]", "[/2]", "[1->9]", "[oct]", "[bksp]"]

private def test1Buttons := test1.mapM Button.fromString

def m : Display := initialDisplay

private def evalSummary (init : Display) (cmds : List Button) : String :=
  let final := cmds.foldl apply init
  let buttons := if cmds.isEmpty then "(no buttons pushed)" else String.join (cmds.map Button.toString)
  s!"{final}: {buttons}"

#guard evalSummary m [] == "0: (no buttons pushed)"
#guard evalSummary m [.Push 9] == "9: [9]"
#guard evalSummary m [.Push 9, .Oct, .Bksp] == "1: [9][oct][bksp]"
#guard evalSummary m [.Push 9, .Div 2, .Div 2] == "2: [9][/2][/2]"
#guard evalSummary m [.Push 9, .Div 2] == "4: [9][/2]"
#guard evalSummary m [.Push 9, .Oct, .Div 2] == "5: [9][oct][/2]"
#guard evalSummary m [.Push 9, .Mul 9, .Bksp] == "8: [9][*9][bksp]"
#guard evalSummary m [.Push 9] == "9: [9]"
#guard evalSummary m [.Push 9, .Oct] == "11: [9][oct]"
#guard evalSummary m [.Push 9, .Oct, .Oct] == "13: [9][oct][oct]"
#guard evalSummary m [.Push 9, .Div 2, .Mul 9] == "36: [9][/2][*9]"
#guard evalSummary m [.Push 9, .Mul 9, .Div 2] == "40: [9][*9][/2]"
#guard evalSummary m [.Push 9, .Push 9, .Div 2] == "49: [9][9][/2]"
#guard evalSummary m [.Push 9, .Mul 9] == "81: [9][*9]"
#guard evalSummary m [.Push 9, .Mul 9, .Repl 1 9] == "89: [9][*9][1->9]"
#guard evalSummary m [.Push 9, .Push 9] == "99: [9][9]"
#guard evalSummary m [.Push 9, .Oct, .Push 9] == "119: [9][oct][9]"
#guard evalSummary m [.Push 9, .Mul 9, .Oct] == "121: [9][*9][oct]"
#guard evalSummary m [.Push 9, .Push 9, .Oct] == "143: [9][9][oct]"
#guard evalSummary m [.Push 9, .Mul 9, .Mul 9] == "729: [9][*9][*9]"
#guard evalSummary m [.Push 9, .Mul 9, .Push 9] == "819: [9][*9][9]"
#guard evalSummary m [.Push 9, .Push 9, .Mul 9] == "891: [9][9][*9]"
#guard evalSummary m [.Push 9, .Push 9, .Push 9] == "999: [9][9][9]"

#guard solve [.Push 1, .Push 2] == 1401
#guard solve [.Push 9] == 1107
#guard solve [.Push 9, .Push 9] == 1107
#guard solve [.Bksp, .Oct] == 0

#guard test1Buttons.map solve == some 4268

#guard test1Buttons.map solve2 == some 35332647
#guard apply2 "9999" (.Push 9) == "9999"
#guard solve2 [.Push 9] == 11106

end Tests
