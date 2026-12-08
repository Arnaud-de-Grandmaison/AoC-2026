-- SPDX-License-Identifier: Apache-2.0

import AoC

namespace Day8

def generate (seed: String) (start length: Nat): String := Id.run do
  let mut result : List Char:= seed.toList
  let mut l: Nat := result.length
  let mut i: Nat := 0
  while l < start + length do
    result := result ++ ((result.drop i).take (i+1)).reverse
    i := i + 1
    l := l + i
  let password := result.drop (start-1) |>.take length
  return String.ofList password

/--
Recover a password at a 1-based position by tracing each character back to
the seed. Each round appends a reversed slice of characters already generated.
-/
def generate2 (seed : String) (start length : Nat) : String := Id.run do
  let chars := seed.toList.toArray
  if chars.size == 0 then return ""
  -- With a single seed character, each round copies that same character.
  if chars.size == 1 then return String.ofList (List.replicate length chars[0]!)

  let mut password := #[]
  for position in [:length] do
    let mut index := (start - 1) + position
    while index ≥ chars.size do
      -- Measure this index from the start of the appended blocks.
      let offset := index - chars.size
      -- Round i starts at offset i * (i + 1) / 2, the sum of the
      -- preceding block lengths. Invert that formula and round down.
      let i := (Nat.sqrt (8 * offset + 1) - 1) / 2
      let blockStart := i * (i + 1) / 2
      let j := offset - blockStart
      -- Round i copies indices i through 2 * i in reverse order,
      -- so position j in the block came from index 2 * i - j.
      index := 2 * i - j
    password := password.push chars[index]!

  return String.ofList password.toList

end Day8

open Day8 in
def main (_args : List String) : IO UInt32 := do

  let log ← AoC.mkLogger

  let seed: String := "cnksbfmp"
  let start: Nat := 1315
  let length: Nat := 16

  let password := generate seed start length

  AoC.checkAnswer log "Password" password "mfbscpmknbskmfbs"

  let password := generate2 seed (start + 100000000000000) length
  AoC.checkAnswer log "Password2" password "kcpmmksbnkcpbfmb"

  pure 0

section Tests
open Day8

def testSeed: String := "abcde"
def testStart: Nat := 60
def testLength: Nat := 8

#guard generate testSeed testStart testLength == "dceacbed"
#guard generate2 testSeed testStart testLength == "dceacbed"

end Tests
