-- SPDX-License-Identifier: Apache-2.0

import AoC

namespace Day1

def sortByFrequency (ids: List Nat) : List Nat :=
  let uniqueIDs := ids.foldl (fun acc id => if acc.contains id then acc else id :: acc) []
  let freqs := uniqueIDs.map (fun id => (id, ids.count id))
  freqs.mergeSort (fun a b => a.2 >= b.2) |>.map Prod.fst

def get3MostCommon (ids : List Nat) : Nat :=
  ids.take 3 |>.prod

def get3LeastCommon (ids : List Nat) : Nat :=
  ids.drop (ids.length - 3) |>.prod

def parseFile (path: System.FilePath) : IO (List Nat) := do
  let lines ← IO.FS.lines path
  pure (lines.toList.map String.toNat!)

end Day1

def main (args : List String) : IO UInt32 := do
  let log ← AoC.mkLogger

  let rankedIDs ← Day1.sortByFrequency <$> Day1.parseFile "Day1-1.txt"

  if AoC.isVerbose args then
    log s!"rankedIDs = {rankedIDs}"

  let resultStep1 := Day1.get3MostCommon rankedIDs
  AoC.checkAnswer log "result1" resultStep1 39288496

  let resultStep2 := Day1.get3LeastCommon rankedIDs
  AoC.checkAnswer log "result2" resultStep2 102181716

  pure 0

section Tests
open Day1

def testInput : List Nat := [
  57,
  57,
  55,
  57,
  76,
  78,
  57,
  45,
  43,
  78,
  43,
  76,
  43,
  78,
  57,
  45,
  57,
  76,
  43,
  43,
  76,
]

#guard get3MostCommon (sortByFrequency testInput) == 186276
#guard get3LeastCommon (sortByFrequency testInput) == 193050

end Tests
