-- SPDX-License-Identifier: Apache-2.0

namespace Day4

abbrev BarCode := Array (Option Char)

def isValidBarCode (s : String) : Bool :=
  !s.isEmpty && s.all (fun (c : Char) => "roygbv?".contains c)

def BarCodeFromString (s : String) : BarCode :=
  (s.toList.map fun c =>
    if c == '?' then none else some c).toArray

-- Concatenate all the barcodes in the list.
def concatenate (barcodes : List BarCode) : BarCode :=
  barcodes.toArray.flatten

def parseFile (path : System.FilePath) : IO (List BarCode) := do
  let lines ← IO.FS.lines path
  lines.toList.mapM fun line => do
    unless isValidBarCode line do
      throw (IO.userError s!"Invalid barcode: {line}")
    pure (BarCodeFromString line)

/-
   Find the shortest Char sequence whose repetition starts with the given barcode,
   keeping the known letters in place. Use 'r' for unconstrained pattern slots.
-/
def solve (b : BarCode) : String := Id.run do
  for hLen: len in [1:b.size + 1] do
    have hPos : 0 < len := hLen.1
    let mut pattern : Vector (Option Char) len := Vector.replicate len none
    let mut valid := true
    for h: i in [:b.size] do
      if let some c := b[i] then
        let slot := i % len
        have hSlot : slot < len := Nat.mod_lt i hPos
        match pattern[slot] with
        | none => pattern := pattern.set slot (some c)
        | some previous =>
          if c != previous then
            valid := false
            break
    if valid then
      return String.ofList (pattern.toList.map (·.getD 'r'))
  return ""

end Day4

def main (args : List String) : IO UInt32 := do
  let appName := (← IO.appPath).fileStem.getD "aoc"
  let log := fun (message : String) => IO.println s!"{appName}: {message}"
  let verbose := args.contains "--verbose" || args.contains "-v"

  let barcodes <- Day4.parseFile "Day4-1.txt"
  if verbose then
    log s!"barcodes = {barcodes}"

  let numInstructionsStep1 := barcodes.map Day4.solve |>.map String.length |>.sum
  log s!"numInstructionsStep1 = {numInstructionsStep1}"

  let numInstructionsStep1Expected : Nat := 7924
  if numInstructionsStep1 != numInstructionsStep1Expected then
    log s!"numInstructionsStep1 = {numInstructionsStep1}"
    throw (IO.userError s!"Test failed: got {numInstructionsStep1}, expected {numInstructionsStep1Expected}")

  let numInstructionsStep2 := Day4.concatenate barcodes |> Day4.solve |> String.length
  log s!"numInstructionsStep2 = {numInstructionsStep2}"

  let numInstructionsStep2Expected : Nat := 1872
  if numInstructionsStep2 != numInstructionsStep2Expected then
    log s!"numInstructionsStep2 = {numInstructionsStep2}"
    throw (IO.userError s!"Test failed: got {numInstructionsStep2}, expected {numInstructionsStep2Expected}")

  pure 0

section Tests
open Day4

#guard solve (BarCodeFromString "rgbrgbrgbr") == "rgb"
#guard solve (BarCodeFromString "?rv") == "vr"
#guard solve (BarCodeFromString "o??v???y") == "oryvr"
#guard solve (BarCodeFromString "??bg?v??") == "rvbg"
#guard solve (BarCodeFromString "??b?????") == "b"
#guard solve (BarCodeFromString "???") == "r"
#guard solve (BarCodeFromString "rgb") == "rgb"

#guard concatenate [BarCodeFromString "rgbrgbrgbr", BarCodeFromString "o??v???y"] == BarCodeFromString "rgbrgbrgbro??v???y"
#guard concatenate [BarCodeFromString "r", BarCodeFromString "?g?"] == BarCodeFromString "r?g?"

#guard solve (BarCodeFromString "rro???g?g?????r???????g???yy?v?o???vb?g???y??v?or????r?o????????r??v?r") == "rrovbrgogryyrvro"
#guard "rrovbrgogryyrvro".length == "rrovbrgogryybvro".length

end Tests
