-- SPDX-License-Identifier: Apache-2.0

import AoC

namespace Day11

inductive Condition
| LT (n: Int)
| GT (n: Int)
deriving BEq

def Condition.holds (cond : Condition) (acc : Int) : Bool :=
  match cond with
  | .LT m => decide (acc < m)
  | .GT m => decide (acc > m)

def Condition.toString : Condition → String
  | Condition.LT n => s!"< {n}"
  | Condition.GT n => s!"> {n}"

instance : ToString Condition := ⟨Condition.toString⟩

inductive Operation
| Add (n : Int) (cond : Option Condition)
| Sub (n : Int) (cond : Option Condition)
deriving BEq

def Operation.toString : Operation → String
  | Operation.Add n none => s!"acc = acc + {n}"
  | Operation.Add n (some cond) => s!"acc = acc + {n} if acc {cond}"
  | Operation.Sub n none => s!"acc = {n} - acc"
  | Operation.Sub n (some cond) => s!"acc = {n} - acc if acc {cond}"

instance : ToString Operation := ⟨Operation.toString⟩

def parseOperation (s : String) : Option Operation := do
  let "acc" :: "=" :: lhs :: op :: rhs :: rest := s.splitOn " " | none
  let cond ←
    match rest with
    | [] => some none
    | ["if", "acc", "<", n] => n.toInt?.map (fun n => some (Condition.LT n))
    | ["if", "acc", ">", n] => n.toInt?.map (fun n => some (Condition.GT n))
    | _ => none
  match lhs, op, rhs with
  | "acc", "+", n => return .Add (← n.toInt?) cond
  | n, "-", "acc" => return .Sub (← n.toInt?) cond
  | _, _, _ => none

def parse (path : System.FilePath) : IO (List Operation) := do
  let lines ← IO.FS.lines path
  pure (lines.toList.mapM parseOperation |>.getD (panic! "Invalid operation"))

def Operation.eval (op: Operation) (acc: Int): Int :=
  match op with
  | .Add n none => acc + n
  | .Add n (some cond) => if cond.holds acc then acc + n else acc
  | .Sub n none => n - acc
  | .Sub n (some cond) => if cond.holds acc then n - acc else acc

private def Operation.predecessors (op : Operation) (result : Std.Rcc Int) : List (Std.Rcc Int) :=
  let (updated, cond) : Std.Rcc Int × Option Condition :=
    match op with
    | .Add n cond => ((result.lower - n)...=(result.upper - n), cond)
    | .Sub n cond => ((n - result.upper)...=(n - result.lower), cond)
  -- The first candidate undoes the update and keeps inputs where the guard held.
  -- The second keeps unchanged inputs where the guard failed.
  match cond with
  | none => [updated]
  | some (.LT n) =>
    [updated.lower...=(min updated.upper (n - 1)), (max result.lower n)...=result.upper]
      |>.filter (!·.isEmpty)
  | some (.GT n) =>
    [(max updated.lower (n + 1))...=updated.upper, result.lower...=(min result.upper n)]
      |>.filter (!·.isEmpty)

private def mergeRanges (ranges : List (Std.Rcc Int)) : List (Std.Rcc Int) :=
  let sorted := ranges.mergeSort (fun a b => a.lower ≤ b.lower)
  let merged := sorted.foldl (fun merged range =>
    match merged with
    | prev :: rest =>
      if range.lower ≤ prev.upper + 1 then
        (prev.lower...=(max prev.upper range.upper)) :: rest
      else range :: merged
    | [] => [range]) []
  merged.reverse

/-- Find the sorted, disjoint starting intervals that reach `target`. -/
def findStartingRanges (ops : List Operation) (target : Int := 2026) : List (Std.Rcc Int) :=
  ops.reverse.foldl (fun results op => mergeRanges (results.flatMap op.predecessors))
    [target...=target]

/-- Enumerate starting values in ascending order. Use `findStartingRanges` for large results. -/
def findStartingValues (ops : List Operation) (target : Int := 2026) : List Int :=
  (findStartingRanges ops target).flatMap Std.Rcc.toList

end Day11

open Day11 in
def main (_args : List String) : IO UInt32 := do

  let log ← AoC.mkLogger

  let operations ← parse "Day11-1.txt"
  let finalAcc := operations.foldl (fun acc op => Operation.eval op acc) 2026
  AoC.checkAnswer log "Location ID for 2026 " finalAcc 26325365

  let ranges := findStartingRanges operations 2026
  let count := ranges.foldl (fun total range => total + range.size) 0

  AoC.checkAnswer log "Starting values for 2026" count 151371638198060

  pure 0

section Tests
open Day11

def exampleInput : List String := [
  "acc = acc + 48 if acc < 460",
  "acc = 1538 - acc",
  "acc = 2109 - acc if acc > 1055",
  "acc = acc + 513",
  "acc = acc + -8 if acc > 1554",
  "acc = 3937 - acc",
  "acc = 4773 - acc if acc > 2385",
  "acc = acc + 1 if acc > 2380",
  "acc = 4765 - acc if acc < 2382",
  "acc = acc + -1 if acc < 2384",
  "acc = 4769 - acc if acc < 2385",
  "acc = acc + -359"
]

#guard parseOperation "acc = acc + 513" == some (.Add 513 none)
#guard parseOperation "acc = acc + 48 if acc < 460" == some (.Add 48 (some (.LT 460)))
#guard parseOperation "acc = 3937 - acc" == some (.Sub 3937 none)
#guard parseOperation "acc = 4773 - acc if acc > 2385" == some (.Sub 4773 (some (.GT 2385)))

def exampleCommands : List Operation := exampleInput.mapM parseOperation |>.getD (panic! "Invalid operation")

#guard exampleCommands.foldl (fun acc op => Operation.eval op acc) 2026 == 3545

#guard findStartingValues exampleCommands ==
  [412, 415, 416, 421, 422, 423, 424, 429, 430, 433, 438, 441, 442,
   447, 448, 449, 450, 455, 456, 459, 460, 463, 464, 469, 470, 471, 472,
   477, 478, 481, 486, 489, 490, 495, 496, 497, 498, 503, 504, 507]

end Tests
