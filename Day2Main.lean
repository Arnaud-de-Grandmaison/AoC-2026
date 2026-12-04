-- SPDX-License-Identifier: Apache-2.0

import AoC
import Day2
import Day2Opt

namespace Day2

def parseFile (path: System.FilePath) : IO String := do
  let raw ← IO.FS.readFile path
  let text := raw.replace "\r" "" |>.replace "\n" ""
  if isValid text then
    pure text
  else
    throw (IO.userError s!"Invalid characters in input file")

end Day2

def main (args : List String) : IO UInt32 := do
  let log ← AoC.mkLogger
  let optimized := args.contains "--optimized" || args.contains "-o"

  let distance := if optimized then Day2Opt.dist else Day2.dist
  let rearrange := if optimized then Day2Opt.rearrange else Day2.dist ∘ Day2.rearrange

  let program ← Day2.parseFile "Day2-1.txt"

  if AoC.isVerbose args then
    log s!"program = {program}"

  let distStep1 := distance program
  AoC.checkAnswer log "distance1" distStep1 3914

  let distStep2 := rearrange program
  AoC.checkAnswer log "distance2" distStep2 6451

  pure 0

section Tests

#guard Day2.dist "obbvb"   == 16
#guard Day2.dist "roygbv"  == 11
#guard Day2.dist "vbgyor"  == 30
#guard Day2.dist "vvvvvv"  == 35

#guard Day2.rearrange "rybryb" == "rrbbyy"
#guard Day2.rearrange "vrvbvg" == "rvvvbg"
#guard Day2.dist (Day2.rearrange "rybryb")   == 32
#guard Day2.dist (Day2.rearrange "vrvbvg")  == 33
#guard Day2.dist (Day2.rearrange "groovyyoyo")  == 55
#guard Day2.dist (Day2.rearrange "roygbvroygbvroygbv")  == 103

#guard Day2Opt.dist "obbvb"   == 16
#guard Day2Opt.dist "roygbv"  == 11
#guard Day2Opt.dist "vbgyor"  == 30
#guard Day2Opt.dist "vvvvvv"  == 35

#guard Day2Opt.rearrange "rybryb"   == 32
#guard Day2Opt.rearrange "vrvbvg"  == 33
#guard Day2Opt.rearrange "groovyyoyo"  == 55
#guard Day2Opt.rearrange "roygbvroygbvroygbv"  == 103

end Tests
