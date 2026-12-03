-- SPDX-License-Identifier: Apache-2.0

def waypoints : Array Char := #['r', 'o', 'y', 'g', 'b', 'v']

-- Check that program only contains valid waypoints characters
def isValid (program: String) : Prop :=
  ∀ c ∈ program.toList, c ∈ waypoints

instance : Decidable (isValid program) := by
  unfold isValid
  apply inferInstance

namespace Day2

structure Travel where
  distance : Nat := 0
  cursor : Nat := 0
  deriving Repr

-- Move the cursor in the waypoints array to the character `c`, wrap around waypoints if necessary.
def Travel.moveTo (t: Travel) (c: Char) : Travel :=
  let idx := waypoints.idxOf c
  let dist :=
     if t.cursor < idx then
      idx - t.cursor
     else
      waypoints.size + idx - t.cursor
  { distance := t.distance + dist, cursor := idx }

def dist (program: String) : Nat := Id.run do
  let t := program.foldl Travel.moveTo {}
  t.distance

#guard dist "obbvb"   == 16
#guard dist "roygbv"  == 11
#guard dist "vbgyor"  == 30
#guard dist "vvvvvv"  == 35

def optimumOrder : List Char := ['r', 'v', 'b', 'g', 'y', 'o']

def rearrange (program: String) : String := Id.run do
  let moves := program.toList
  String.ofList (optimumOrder.flatMap fun c => moves.filter (· == c))

#guard rearrange "rybryb" == "rrbbyy"
#guard rearrange "vrvbvg" == "rvvvbg"
#guard dist (rearrange "rybryb")   == 32
#guard dist (rearrange "vrvbvg")  == 33
#guard dist (rearrange "groovyyoyo")  == 55
#guard dist (rearrange "roygbvroygbvroygbv")  == 103

end Day2
