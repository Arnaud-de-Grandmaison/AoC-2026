-- SPDX-License-Identifier: Apache-2.0

import Init.Data.Queue
import Std.Data.HashMap

namespace AoC

/-- An unweighted graph with neighbors stored in insertion order. -/
abbrev Graph (α : Type) [BEq α] [Hashable α] := Std.HashMap α (List α)

namespace Graph

variable {α : Type} [BEq α] [Hashable α]

/-- Distances and predecessors for the vertices reachable from one start vertex. -/
structure ShortestPathTree (α : Type) [BEq α] [Hashable α] where
  private mk ::
  private start : α
  private discovered : Std.HashMap α (Nat × α)

/-- The outgoing neighbors of a vertex, in insertion order. -/
def neighbors (graph : Graph α) (vertex : α) : List α :=
  graph.getD vertex []

/-- Add an outgoing edge from `source` to `dest`. Repeated insertions are retained. -/
def insertDirectedEdge (graph : Graph α) (source dest : α) : Graph α :=
  graph.insert source (graph.neighbors source ++ [dest])

/-- Add an edge in both directions. A self-loop adds one adjacency entry. -/
def insertUndirectedEdge (graph : Graph α) (a b : α) : Graph α :=
  let graph := graph.insertDirectedEdge a b
  if a == b then graph else graph.insertDirectedEdge b a

/-- Record each discovered vertex's distance and predecessor, stopping at `goal` if supplied. -/
private def bfs (graph : Graph α) (start : α) (goal : Option α) :
    Std.HashMap α (Nat × α) := Id.run do
  let mut discovered : Std.HashMap α (Nat × α) := ({} : Std.HashMap _ _).insert start (0, start)
  let mut queue := Std.Queue.empty.enqueue (start, 0)
  while let some ((vertex, distance), rest) := queue.dequeue? do
    queue := rest
    if goal == some vertex then
      break
    for neighbor in graph.neighbors vertex do
      unless discovered.contains neighbor do
        discovered := discovered.insert neighbor (distance + 1, vertex)
        queue := queue.enqueue (neighbor, distance + 1)
  return discovered

private def reconstructPath (discovered : Std.HashMap α (Nat × α)) (start goal : α) :
    Option (List α) := Id.run do
  let mut path := [goal]
  let mut vertex := goal
  while vertex != start do
    let some (_, predecessor) := discovered.get? vertex | return none
    path := predecessor :: path
    vertex := predecessor
  return some path

/-- Find a shortest path including both endpoints. Ties follow neighbor insertion order. -/
def shortestPath (graph : Graph α) (start goal : α) : Option (List α) :=
  reconstructPath (graph.bfs start (some goal)) start goal

/-- Run one breadth-first search for repeated queries from `start`. -/
def shortestPathTree (graph : Graph α) (start : α) : ShortestPathTree α :=
  ⟨start, graph.bfs start none⟩

/-- Reconstruct a shortest path including both endpoints, or return `none` if unreachable. -/
def ShortestPathTree.pathTo (tree : ShortestPathTree α) (goal : α) : Option (List α) :=
  reconstructPath tree.discovered tree.start goal

/-- Return the number of edges to `goal`, or `none` if unreachable. -/
def ShortestPathTree.distanceTo (tree : ShortestPathTree α) (goal : α) : Option Nat :=
  (tree.discovered.get? goal).map Prod.fst

/-- Compute the number of edges from `start` to each reachable vertex. -/
def distancesFrom (graph : Graph α) (start : α) : Std.HashMap α Nat :=
  (graph.bfs start none).fold (fun distances vertex info => distances.insert vertex info.1) {}

section Tests

private def diamond : Graph Nat :=
  ({} : Graph Nat).insertDirectedEdge 0 2 |>.insertDirectedEdge 0 1
    |>.insertDirectedEdge 2 3 |>.insertDirectedEdge 1 3

#guard diamond.neighbors 0 == [2, 1]
#guard diamond.shortestPath 0 3 == some [0, 2, 3]
#guard diamond.shortestPath 3 0 == none
#guard diamond.shortestPath 3 3 == some [3]
#guard
  let distances := diamond.distancesFrom 0
  [0, 1, 2, 3, 4].map distances.get? == [some 0, some 1, some 1, some 2, none]

#guard
  let tree := diamond.shortestPathTree 0
  [0, 1, 2, 3, 4].map tree.pathTo == [some [0], some [0, 1], some [0, 2], some [0, 2, 3], none]

#guard
  let tree := diamond.shortestPathTree 0
  [0, 1, 2, 3, 4].map tree.distanceTo == [some 0, some 1, some 1, some 2, none]

#guard
  let graph := ({} : Graph Nat).insertUndirectedEdge 0 1 |>.insertUndirectedEdge 0 0
  graph.neighbors 0 == [1, 0] && graph.neighbors 1 == [0]

end Tests

end Graph
end AoC
