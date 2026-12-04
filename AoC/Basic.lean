-- SPDX-License-Identifier: Apache-2.0

namespace AoC

def mkLogger : IO (String → IO Unit) := do
  let appName := (← IO.appPath).fileStem.getD "aoc"
  pure fun message => IO.println s!"{appName}: {message}"

def isVerbose (args : List String) : Bool :=
  args.contains "--verbose" || args.contains "-v"

def checkAnswer (log : String → IO Unit) (label : String) (actual expected : Nat) : IO Unit := do
  log s!"{label} = {actual}"
  if actual != expected then
    throw (IO.userError s!"Test failed: got {actual}, expected {expected}")

end AoC
