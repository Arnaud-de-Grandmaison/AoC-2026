-- SPDX-License-Identifier: Apache-2.0

/-
This file contains an optimized implementation of the travel distance calculation for Day2,
and proves its equivalence to the original implementation.

lake build day2
lake env lean -c /tmp/aoc2026-Day2Opt.c Day2Opt.lean
lake env leanc -c /tmp/aoc2026-Day2Opt.c -o /tmp/aoc2026-Day2Opt.o

-/
import Day2

namespace Day2Opt

private def N : Nat := waypoints.size

private def toNat : Char → Nat
  | 'r' => 0
  | 'o' => 1
  | 'y' => 2
  | 'g' => 3
  | 'b' => 4
  | 'v' => 5
  | _   => panic! "Invalid character"

private theorem wp_idx_eq_toNat (c: Char) (hc: c ∈ waypoints):
   waypoints.idxOf c = toNat c ∧ toNat c < 6 := by
  have hcolors : c = 'r' ∨ c = 'o' ∨ c = 'y' ∨ c = 'g' ∨ c = 'b' ∨ c = 'v' := by
    simpa [waypoints] using hc
  rcases hcolors with h | h | h | h | h | h
  all_goals
    subst c
    decide +kernel

-- The distance from a to b is the unique integer in {1,…,6} congruent to b-a modulo 6
private def d (a b: Nat) : Nat := 1 + ((N + b - a - 1) % N)

@[export aoc_day2_dist]
def dist (program: String) : Nat :=
  let p := program.toList.map toNat
  let transitions := (0 :: p).zip p -- create pairs of consecutive elements, starting with 0
  transitions.foldl (fun acc (prev, next) => acc + d prev next) 0

#guard dist "obbvb"   == 16
#guard dist "roygbv"  == 11
#guard dist "vbgyor"  == 30
#guard dist "vvvvvv"  == 35

private theorem d_eq_step (a b : Nat) (ha : a < 6) (hb : b < 6) :
    d a b = (if a < b then b - a else 6 + b - a) := by
  unfold d N
  simp [waypoints]
  split <;> omega

private theorem dist_fold_equiv (cs : List Char)
    (hvalid : ∀ c ∈ cs, c ∈ waypoints)
    (t : Day2.Travel) (hcursor : t.cursor < 6) :
    let p := cs.map toNat
    ((t.cursor :: p).zip p).foldl
        (fun acc (prev, next) => acc + d prev next) t.distance
      = (cs.foldl Day2.Travel.moveTo t).distance := by
  induction cs generalizing t with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨hc, htail⟩ := List.forall_mem_cons.mp hvalid
    obtain ⟨hidx, hlt⟩ := wp_idx_eq_toNat c hc
    let next : Day2.Travel :=
      { distance := t.distance + d t.cursor (toNat c), cursor := toNat c }
    have hstep : t.moveTo c = next := by
      unfold Day2.Travel.moveTo next
      rw [hidx, d_eq_step t.cursor (toNat c) hcursor hlt]
      rfl

    simpa only [List.map_cons, List.zip_cons_cons, List.foldl_cons, hstep] using
      ih htail next hlt

theorem dist_equiv (program: String) (h : isValid program):
  dist program = Day2.dist program := by
  unfold dist Day2.dist
  rw [String.foldl_eq_foldl_toList]
  exact dist_fold_equiv program.toList h {} (by decide)

-- Give the starting waypoint rank N so that the rearranged route has descending ranks.
private def rankOfIndex (idx : Nat) : Nat :=
  if idx = 0 then N else idx

private def rearrangeRank (c : Char) : Nat :=
  rankOfIndex (waypoints.idxOf c)

private def rearrangeStep (summary : Nat × Nat) (c : Char) : Nat × Nat :=
  let idx := waypoints.idxOf c
  if idx < N then
    (summary.1 + 1, min summary.2 (rankOfIndex idx))
  else
    summary

/-- Distance of the rearranged route, computed in one pass over the input. -/
@[export aoc_day2_rearrange]
def rearrange (program : String) : Nat :=
  let (count, minPositive) := program.foldl rearrangeStep (0, N)
  -- N is the sentinel for a route with no positive waypoint.
  N * count - (N - minPositive)

#guard rearrange "rybryb"   == 32
#guard rearrange "vrvbvg"  == 33
#guard rearrange "groovyyoyo"  == 55
#guard rearrange "roygbvroygbvroygbv"  == 103

private theorem rearrange_perm (program : String) (h : isValid program) :
    (Day2.rearrange program).toList.Perm program.toList := by
  change (String.ofList (Day2.optimumOrder.flatMap
    fun c => program.toList.filter (· == c))).toList.Perm program.toList
  rw [String.toList_ofList, List.perm_iff_count]
  intro c
  by_cases hc : c ∈ program.toList
  · have hcolors := h c hc
    simp [waypoints] at hcolors
    rcases hcolors with hc | hc | hc | hc | hc | hc <;> subst c <;>
      simp [Day2.optimumOrder, List.flatMap_cons, List.filter_beq, List.count_replicate]
  · have hgrouped : c ∉ Day2.optimumOrder.flatMap
        (fun x => program.toList.filter (· == x)) := by
      simp only [List.mem_flatMap, List.mem_filter]
      rintro ⟨_, _, hmem, _⟩
      exact hc hmem
    rw [List.count_eq_zero_of_not_mem hc, List.count_eq_zero_of_not_mem hgrouped]

private theorem rearrange_sorted (program : String) :
    (Day2.rearrange program).toList.Pairwise
      (fun a b => rearrangeRank b ≤ rearrangeRank a) := by
  change (String.ofList (Day2.optimumOrder.flatMap
    fun c => program.toList.filter (· == c))).toList.Pairwise _
  rw [String.toList_ofList, List.pairwise_flatMap]
  constructor
  · intro c _
    rw [List.filter_beq, List.pairwise_replicate]
    exact Or.inr (Nat.le_refl _)
  · have horder : Day2.optimumOrder.Pairwise
        (fun a b => rearrangeRank b ≤ rearrangeRank a) := by
      decide +kernel
    apply horder.imp
    intro a b hab x hx y hy
    have hxa : x = a := beq_iff_eq.mp (List.mem_filter.mp hx).2
    have hyb : y = b := beq_iff_eq.mp (List.mem_filter.mp hy).2
    simpa [hxa, hyb] using hab

-- The smallest rank seen determines the cursor and the deficit from N per move.
private def summaryMatches (s : Nat × Nat) (t : Day2.Travel) : Prop :=
  s.2 ≤ N ∧ t.cursor = s.2 % N ∧
    t.distance + (N - s.2) = N * s.1

private theorem rearrangeStep_of_rank_le (s : Nat × Nat) (c : Char)
    (hc : c ∈ waypoints) (hle : rearrangeRank c ≤ s.2) :
    rearrangeStep s c = (s.1 + 1, rearrangeRank c) := by
  have hidx : waypoints.idxOf c < N := Array.idxOf_lt_length_of_mem hc
  simp only [rearrangeStep, hidx, ite_true]
  rw [← rearrangeRank, Nat.min_eq_right hle]

private theorem summaryMatches_step (s : Nat × Nat) (t : Day2.Travel) (c : Char)
    (hmatch : summaryMatches s t) (hc : c ∈ waypoints)
    (hle : rearrangeRank c ≤ s.2) :
    summaryMatches (rearrangeStep s c) (t.moveTo c) := by
  have hidx : waypoints.idxOf c < N := Array.idxOf_lt_length_of_mem hc
  rw [rearrangeStep_of_rank_le s c hc hle]
  obtain ⟨hmin, hcursor, hdist⟩ := hmatch
  have hN : N = 6 := rfl
  have hsize : waypoints.size = 6 := rfl
  simp only [summaryMatches, rearrangeRank, rankOfIndex, Day2.Travel.moveTo,
    hN, hsize] at hidx hmin hdist hcursor hle ⊢
  grind only

private theorem summaryMatches_fold (cs : List Char)
    (hvalid : ∀ c ∈ cs, c ∈ waypoints)
    (hsorted : cs.Pairwise (fun a b => rearrangeRank b ≤ rearrangeRank a))
    (s : Nat × Nat) (t : Day2.Travel) (hmatch : summaryMatches s t)
    (hbound : ∀ c ∈ cs, rearrangeRank c ≤ s.2) :
    summaryMatches (cs.foldl rearrangeStep s) (cs.foldl Day2.Travel.moveTo t) := by
  induction cs generalizing s t with
  | nil => exact hmatch
  | cons c cs ih =>
    have hc := hvalid c (List.Mem.head _)
    have hle := hbound c (List.Mem.head _)
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hsorted
    simp only [List.foldl_cons]
    apply ih (fun x hx => hvalid x (List.Mem.tail c hx)) htail
    · exact summaryMatches_step s t c hmatch hc hle
    · rw [rearrangeStep_of_rank_le s c hc hle]
      exact hhead

theorem rearrange_equiv (program : String) (h : isValid program) :
    rearrange program = Day2.dist (Day2.rearrange program) := by
  let route := (Day2.rearrange program).toList
  have hp : route.Perm program.toList := rearrange_perm program h
  -- The count and minimum are independent of the order of the waypoints.
  have hfold : program.toList.foldl rearrangeStep (0, N) =
      route.foldl rearrangeStep (0, N) := by
    apply hp.symm.foldl_eq'
    intro x hx y hy s
    have hxIdx : waypoints.idxOf x < N := Array.idxOf_lt_length_of_mem (h x hx)
    have hyIdx : waypoints.idxOf y < N := Array.idxOf_lt_length_of_mem (h y hy)
    simp only [rearrangeStep, hxIdx, hyIdx, ite_true, Nat.min_right_comm]
  have hroute : ∀ c ∈ route, c ∈ waypoints := fun c hc => h c (hp.subset hc)
  have hbound : ∀ c ∈ route, rearrangeRank c ≤ N := by
    intro c hc
    have hidx : waypoints.idxOf c < N := Array.idxOf_lt_length_of_mem (hroute c hc)
    unfold rearrangeRank rankOfIndex
    split
    · exact Nat.le_refl _
    · exact Nat.le_of_lt hidx
  obtain ⟨_, _, hdist⟩ :=
    summaryMatches_fold route hroute (rearrange_sorted program)
      (0, N) {} (by simp [summaryMatches]) hbound
  rw [← hfold] at hdist
  unfold rearrange Day2.dist
  rw [String.foldl_eq_foldl_toList, String.foldl_eq_foldl_toList]
  exact (Nat.eq_sub_of_add_eq hdist).symm

end Day2Opt
