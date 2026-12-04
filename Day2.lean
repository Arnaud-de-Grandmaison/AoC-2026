-- SPDX-License-Identifier: Apache-2.0

namespace Day2

def waypoints : Array Char := #['r', 'o', 'y', 'g', 'b', 'v']

-- Check that program only contains valid waypoints characters
def isValid (program: String) : Prop :=
  ∀ c ∈ program.toList, c ∈ waypoints

instance : Decidable (isValid program) := by
  unfold isValid
  apply inferInstance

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

def optimumOrder : List Char := ['r', 'v', 'b', 'g', 'y', 'o']

def rearrange (program: String) : String := Id.run do
  let moves := program.toList
  String.ofList (optimumOrder.flatMap fun c => moves.filter (· == c))

end Day2
