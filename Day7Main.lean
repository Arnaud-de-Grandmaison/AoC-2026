-- SPDX-License-Identifier: Apache-2.0

import AoC
import Init.Data.Rat.Basic
import Std.Data.HashMap

namespace Day7

/-- Absolute positions, offsets from a named point, and midpoints of two named points. -/
inductive Instruction
| At (name : String) (x y : Int)
| Offset (name : String) (dx dy : Int) (fromName : String)
| Between (name : String) (names : String × String)
deriving Repr, BEq

/-- Offsets require an explicit sign. Lean's `toInt?` handles minus, so strip plus ourselves. -/
private def parseSigned (s : String) : Option Int :=
  if s.startsWith "+" then
    (s.drop 1).toNat?.map Int.ofNat
  else if s.startsWith "-" then
    s.toInt?
  else
    none

/-- A point name is a nonempty token of letters, digits, or underscores. -/
private def isName (s : String) : Bool :=
  !s.isEmpty && s.toList.all (fun c => c.isAlphanum || c == '_')

/-- Parse one puzzle line. The words after `is` determine which relation it describes. -/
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

/-- Exact coordinates are stored once per point ID. Each alias maps a name to that ID. -/
structure Locations where private mk ::
  locations : Std.HashMap Nat (Int × Int) := {}
  aliases : Std.HashMap String Nat := {}

/-- Start with no known coordinates and no registered names. -/
def Locations.empty : Locations := {}

/-- Follow the name's alias to a point ID. A registered point can still lack coordinates. -/
def Locations.get? (locs : Locations) (name : String) : Option (Int × Int) :=
  locs.aliases.get? name >>= locs.locations.get?

/-- Check whether this name has coordinates through its point ID. -/
def Locations.contains (locs : Locations) (name : String) : Bool :=
  (locs.get? name).isSome

/-- Give a new name its own point ID. The name count supplies fresh IDs because linking
changes the values in the alias table while keeping every registered name. -/
private def Locations.register (locs : Locations) (name : String) : Locations :=
  if locs.aliases.contains name then locs
  else { locs with aliases := locs.aliases.insert name locs.aliases.size }

/-- Set the coordinates for a name's point ID. Every alias of that ID sees the update. -/
def Locations.insert (locs : Locations) (name : String) (point : Int × Int) : Locations :=
  let locs := locs.register name
  { locs with locations := locs.locations.insert locs.aliases[name]! point }

/-- Merge point ID `b` into `a`, carrying over any known coordinates. Skip a merge if the
IDs already match or if both points have different known coordinates. -/
private def Locations.link (locs : Locations) (a b : Nat) : Option Locations := do
  guard (a != b)
  let left := locs.locations.get? a
  let right := locs.locations.get? b
  if let (some p, some q) := (left, right) then
    guard (p == q)
  let locations := locs.locations.erase b
  let locations := if let some point := left <|> right then locations.insert a point else locations
  return { locs with locations, aliases := locs.aliases.map fun _ id => if id == b then a else id }

/-- List all names involved in an instruction, including the point it defines. -/
private def Instruction.names : Instruction → List String
  | .At name _ _ => [name]
  | .Offset name _ _ fromName => [name, fromName]
  | .Between name (name1, name2) => [name, name1, name2]

private inductive AliasKey where
  | offset (source : Nat) (dx dy : Int)
  | midpoint (left right : Nat)
  | endpoint (middle other : Nat)
  deriving BEq, Hashable

/-- Describe a point by a relation that determines it. Equal keys give equal coordinates.
For example, the same source and offset determine the same destination. The same midpoint
and one shared endpoint determine the same other endpoint. -/
private def Instruction.aliasKeys (relation : Instruction) (locs : Locations) :
    List (AliasKey × String) :=
  let id := fun name => locs.aliases[name]!
  match relation with
  | .Offset name dx dy source =>
    let a := id name
    let b := id source
    -- Record both directions. A zero offset puts the source and destination at the same point.
    if dx == 0 && dy == 0 then
      [(.offset b 0 0, source), (.offset b 0 0, name)]
    else
      [(.offset b dx dy, name), (.offset a (-dx) (-dy), source)]
  | .Between name (left, right) =>
    let m := id name
    let a := id left
    let b := id right
    if m == a || m == b || a == b then
      -- When two points of a midpoint relation coincide, the third coincides too.
      [name, left, right].map fun point => (.offset m 0 0, point)
    else
      [(.midpoint (min a b) (max a b), name),
        (.endpoint m a, right), (.endpoint m b, left)]
  | .At .. => []

/-- Register the names in the relations and merge any that describe the same point.
Repeat with the merged IDs because one alias can expose another. -/
private def Locations.withAliases (anchors : Locations) (relations : List Instruction) :
    Locations := Id.run do
  let mut locs := relations.foldl (fun locs i => i.names.foldl Locations.register locs) anchors
  while true do
    let mut changed := false
    let mut byKey : Std.HashMap AliasKey String := {}
    for relation in relations do
      for (key, name) in relation.aliasKeys locs do
        if let some other := byKey.get? key then
          if let some linked := locs.link locs.aliases[name]! locs.aliases[other]! then
            locs := linked
            changed := true
        else
          byKey := byKey.insert key name
    if !changed then break
  return locs

/-- A point expressed as `scale * base + (x, y)`. With no base, `(x, y)` is fixed. -/
private structure RelativePoint where
  base : Option Nat
  scale : Rat
  x : Rat
  y : Rat

/-- Follow relative formulas and combine their scales and offsets. The result is either
a fixed coordinate or a formula in terms of one point whose coordinates are still free. -/
private def resolvePoint (points : Std.HashMap Nat RelativePoint) (id : Nat) :
    RelativePoint := Id.run do
  let mut base := id
  let mut scale : Rat := 1
  let mut x : Rat := 0
  let mut y : Rat := 0
  while true do
    let some relation := points.get? base | break
    -- The current scale multiplies the next offset before we follow its base.
    x := x + scale * relation.x
    y := y + scale * relation.y
    let some next := relation.base | return ⟨none, 0, x, y⟩
    scale := scale * relation.scale
    base := next
  return ⟨some base, scale, x, y⟩

/-- Terms on the left equal the given coordinates on the right, with one coefficient per point. -/
private structure Equation where
  terms : List (Nat × Rat)
  rhsX : Rat
  rhsY : Rat

/-- Write an offset as `destination - source = delta` or a midpoint as
`2 * middle - left - right = 0`. The point IDs already account for aliases.
`.At` coordinates are stored separately as anchors. -/
private def Instruction.equation? (i : Instruction) (locs : Locations) : Option Equation :=
  let id := fun name => locs.aliases[name]!
  match i with
  | .Offset name dx dy source =>
    some ⟨[(id name, 1), (id source, -1)], Rat.ofInt dx, Rat.ofInt dy⟩
  | .Between name (left, right) =>
    some ⟨[(id name, 2), (id left, -1), (id right, -1)], 0, 0⟩
  | .At .. => none

/-- Substitute the known formulas, move constant offsets to the right, and add coefficients
for terms that refer to the same free point. A zero coefficient cancels that point. -/
private def Equation.substitute (e : Equation) (points : Std.HashMap Nat RelativePoint) :
    Equation := Id.run do
  let mut x := e.rhsX
  let mut y := e.rhsY
  let mut terms : Std.HashMap Nat Rat := {}
  for (id, coeff) in e.terms do
    let point := resolvePoint points id
    x := x - coeff * point.x
    y := y - coeff * point.y
    if let some base := point.base then
      let total := terms.getD base 0 + coeff * point.scale
      terms := if total == 0 then terms.erase base else terms.insert base total
  return ⟨terms.toList, x, y⟩

/-- Start from the anchors and keep substituting formulas until a pass learns nothing new.
An equation with one free point fixes its position. With two free points, it expresses one
in terms of the other, which can help resolve later equations. -/
private def placeRelatively (relations : List Instruction) (anchors partialLocs : Locations) :
    Locations := Id.run do
  let mut points := anchors.locations.map fun _ (x, y) =>
    (⟨none, 0, Rat.ofInt x, Rat.ofInt y⟩ : RelativePoint)
  let equations := relations.filterMap (·.equation? anchors)
  while true do
    let before := points.size
    for equation in equations do
      let ⟨terms, x, y⟩ := equation.substitute points
      -- Only free bases can be assigned here, so linking two of them cannot create a cycle.
      match terms with
      | [(a, c)] => points := points.insert a ⟨none, 0, x / c, y / c⟩
      | [(a, c), (b, d)] => points := points.insert a ⟨some b, -d / c, x / c, y / c⟩
      | [] =>
        -- With no unknowns, a nonzero right side means the relations disagree.
        if x != 0 || y != 0 then return partialLocs
      -- The puzzle only needs deductions exposed by one or two remaining bases.
      | _ => pure ()
    if points.size == before then break

  let mut locs := partialLocs
  for relation in relations do
    for name in relation.names do
      if locs.contains name then continue
      let point := resolvePoint points anchors.aliases[name]!
      -- Keep fractions during substitution. Only integer coordinates enter Locations.
      if point.base.isNone && point.x.isInt && point.y.isInt then
        locs := locs.insert name (point.x.num, point.y.num)
  return locs

/-- Walk from the target through any instruction mentioning a reached name. Collect
`.At` coordinates as anchors and queue the other instructions for placement. -/
private def collectPlacement (target : String) (instructions : List Instruction) :
    Locations × List Instruction := Id.run do
  let mut remaining := instructions.map fun i => (i, i.names)
  let mut pendingNames := [target]
  let mut anchors := Locations.empty
  let mut collected := []
  while true do
    let name :: rest := pendingNames | break
    pendingNames := rest
    let (incident, unrelated) := remaining.partition fun (_, names) => names.contains name
    -- Each instruction is collected once, even if several of its names are visited.
    remaining := unrelated
    for (i, names) in incident do
      match i with
      | .At n x y => anchors := anchors.insert n (x, y)
      | _ => collected := i :: collected
      for neighbor in names do
        if neighbor != name then
          pendingNames := neighbor :: pendingNames

  return (anchors, collected.reverse)

/-- Apply an instruction with the coordinates already available. An offset can run in
either direction. A midpoint needs both endpoints for this direct pass. -/
private def Instruction.tryPlace (i : Instruction) (locs : Locations) : Option Locations := do
  match i with
  | .At name x y => return locs.insert name (x, y)
  | .Offset name dx dy source =>
    if let some (x, y) := locs.get? source then
      return locs.insert name (x + dx, y + dy)
    let (x, y) ← locs.get? name
    return locs.insert source (x - dx, y - dy)
  | .Between name (left, right) =>
    let (x1, y1) ← locs.get? left
    let (x2, y2) ← locs.get? right
    let x := x1 + x2
    let y := y1 + y2
    -- Integer division would lose the half in a half-integer midpoint. Leave it for substitution.
    guard (x % 2 == 0 && y % 2 == 0)
    return locs.insert name (x / 2, y / 2)

/-- Place the points connected to the target, starting from reachable `.At` anchors.
If direct propagation stalls, substitute exact relative relations. -/
def place (target : String) (instructions : List Instruction) : Locations := Id.run do
  let (anchors, relations) := collectPlacement target instructions
  let anchors := anchors.withAliases relations
  let mut locs := anchors
  let mut workList := relations
  while !workList.isEmpty do
    let mut pending := []
    for relation in workList do
      if let some placed := relation.tryPlace locs then
        locs := placed
      else
        -- A later placement can supply the coordinates this relation still needs.
        pending := relation :: pending

    if workList.length == pending.length then
      -- Solve from the original anchors and keep any positions already placed.
      return placeRelatively relations anchors locs
    workList := pending.reverse
  return locs

/-- Read the input file and fail if any line is invalid. -/
def parseInstructions (path : System.FilePath) : IO (List Instruction) := do
  let lines ← IO.FS.lines path
  let some instructions := lines.mapM Instruction.parse
    | throw (IO.userError s!"Failed to parse instructions in {path}")
  return instructions.toList

end Day7

open Day7 in
/-- Place both puzzle targets independently and check their coordinates. -/
def main (_args : List String) : IO UInt32 := do
  let log ← AoC.mkLogger

  let instructions ← parseInstructions "Day7-1.txt"
  let shovelLocations := place "SHOVEL" instructions
  let some shovelLocation := shovelLocations.get? "SHOVEL"
    | throw (IO.userError "SHOVEL location not found")

  AoC.checkAnswer log "Shovel center" shovelLocation (19621, 15815)

  let xLocations := place "X" instructions
  let some xLocation := xLocations.get? "X"
    | throw (IO.userError "X location not found")
  AoC.checkAnswer log "X location" xLocation (18190, 16368)

  pure 0

section Tests
open Day7

private def sampleLines : List String := [
  "A is at 10606,13707",
  "B is +17,-161 from A",
  "C is -91,+60 from D",
  "E is at 10379,13888",
  "G is +0,-0 from H",
  "SHOVEL is between F and C",
  "F is at 9960,13817",
  "D is between E and B",
]

private def sampleInstructions : List Instruction := (sampleLines.mapM Instruction.parse).getD []

#guard sampleInstructions == [
  .At "A" 10606 13707,
  .Offset "B" 17 (-161) "A",
  .Offset "C" (-91) 60 "D",
  .At "E" 10379 13888,
  .Offset "G" 0 0 "H",
  .Between "SHOVEL" ("F", "C"),
  .At "F" 9960 13817,
  .Between "D" ("E", "B")
]

#guard
  let locs := Locations.empty.withAliases [
    .Offset "X" (-62) (-298) "DFKC", .Offset "RBRW" (-62) (-298) "DFKC",
    .Between "GN" ("RBRW", "GRM"), .Between "GN" ("GRM", "CGCSW")
  ]
  let locs := locs.insert "CGCSW" (3, 5)
  let updated := locs.insert "X" (4, 6)
  locs.get? "X" == some (3, 5) && updated.get? "RBRW" == some (4, 6) &&
    updated.get? "CGCSW" == some (4, 6) && updated.locations.size == 1

#guard
  let locs := place "M" [.At "A" 0 0, .At "B" 1 0, .Between "M" ("A", "B")]
  locs.get? "M" == none

#guard (place "SHOVEL" sampleInstructions).get? "SHOVEL" == some (10185, 13797)

#guard
  let locs := place "A" [.At "M" 10 0, .Between "M" ("A", "B"), .Offset "A" 4 2 "B"]
  locs.get? "A" == some (12, 1) && locs.get? "B" == some (8, -1)

end Tests
