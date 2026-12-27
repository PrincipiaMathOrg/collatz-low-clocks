import Mathlib

/- [lean-b] lean-6d7a8fbd20b9 stage1A abstract (land2 split, norm_num proofs; decide stuck on Rat.inv in land1 c69d1e2d) finite algebra.
   Binding dictionary c(s,A)=25A-(549/100)s, s=8..25, A=0..s,
   |c| <= R=1049/40, 38 values (mu0.51 dictionary).
   Abstract only: coverage (lean-647421c29819), Gamma, persistence
   NOT established. Goal m=5 distance triple is FALSE as stated
   (corrected in stage2); survival is #{c > kR/10}, not |c|. -/

namespace BindingSplitMu510Stage1A

def Rr : ℚ := 1049 / 40

def cs : List ℚ :=
  [(-473/25 : ℚ),
    (152/25 : ℚ),
    (-2441/100 : ℚ),
    (59/100 : ℚ),
    (2559/100 : ℚ),
    (-49/10 : ℚ),
    (201/10 : ℚ),
    (-1039/100 : ℚ),
    (1461/100 : ℚ),
    (-397/25 : ℚ),
    (228/25 : ℚ),
    (-2137/100 : ℚ),
    (363/100 : ℚ),
    (-93/50 : ℚ),
    (1157/50 : ℚ),
    (-147/20 : ℚ),
    (353/20 : ℚ),
    (-321/25 : ℚ),
    (304/25 : ℚ),
    (-1833/100 : ℚ),
    (667/100 : ℚ),
    (-1191/50 : ℚ),
    (59/50 : ℚ),
    (1309/50 : ℚ),
    (-431/100 : ℚ),
    (2069/100 : ℚ),
    (-49/5 : ℚ),
    (76/5 : ℚ),
    (-1529/100 : ℚ),
    (971/100 : ℚ),
    (-1039/50 : ℚ),
    (211/50 : ℚ),
    (-127/100 : ℚ),
    (2373/100 : ℚ),
    (-169/25 : ℚ),
    (456/25 : ℚ),
    (-49/4 : ℚ),
    (51/4 : ℚ)]

def triples : List (ℕ × ℕ × ℚ) :=
  [(8, 1, (-473/25 : ℚ)),
    (8, 2, (152/25 : ℚ)),
    (9, 1, (-2441/100 : ℚ)),
    (9, 2, (59/100 : ℚ)),
    (9, 3, (2559/100 : ℚ)),
    (10, 2, (-49/10 : ℚ)),
    (10, 3, (201/10 : ℚ)),
    (11, 2, (-1039/100 : ℚ)),
    (11, 3, (1461/100 : ℚ)),
    (12, 2, (-397/25 : ℚ)),
    (12, 3, (228/25 : ℚ)),
    (13, 2, (-2137/100 : ℚ)),
    (13, 3, (363/100 : ℚ)),
    (14, 3, (-93/50 : ℚ)),
    (14, 4, (1157/50 : ℚ)),
    (15, 3, (-147/20 : ℚ)),
    (15, 4, (353/20 : ℚ)),
    (16, 3, (-321/25 : ℚ)),
    (16, 4, (304/25 : ℚ)),
    (17, 3, (-1833/100 : ℚ)),
    (17, 4, (667/100 : ℚ)),
    (18, 3, (-1191/50 : ℚ)),
    (18, 4, (59/50 : ℚ)),
    (18, 5, (1309/50 : ℚ)),
    (19, 4, (-431/100 : ℚ)),
    (19, 5, (2069/100 : ℚ)),
    (20, 4, (-49/5 : ℚ)),
    (20, 5, (76/5 : ℚ)),
    (21, 4, (-1529/100 : ℚ)),
    (21, 5, (971/100 : ℚ)),
    (22, 4, (-1039/50 : ℚ)),
    (22, 5, (211/50 : ℚ)),
    (23, 5, (-127/100 : ℚ)),
    (23, 6, (2373/100 : ℚ)),
    (24, 5, (-169/25 : ℚ)),
    (24, 6, (456/25 : ℚ)),
    (25, 5, (-49/4 : ℚ)),
    (25, 6, (51/4 : ℚ))]

theorem cs_length : cs.length = 38 := by norm_num [cs]

theorem triples_length : triples.length = 38 := by norm_num [triples]

theorem cs_of_triples : triples.map (fun t => t.2.2) = cs := by
  norm_num [cs, triples]

/-- Dictionary tie: every triple satisfies c = 25A - (549/100)s,
    8 <= s <= 25, A <= s, A <= 6, and |c| <= R. -/
theorem triples_dictionary :
    ∀ t ∈ triples, 8 <= t.1 ∧ t.1 <= 25 ∧ t.2.1 <= t.1 ∧ t.2.1 <= 6 ∧
      t.2.2 = 25 * t.2.1 - (549 / 100) * t.1 ∧ |t.2.2| <= Rr := by
  intro t ht
  simp only [triples, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> norm_num [Rr]

/-- Tenth-R survival counts #{c > kR/10} for k = -10..10. -/
theorem survival_counts :
    (List.range 21).map (fun i =>
      (cs.filter (fun c => c > ((i : ℚ) - 10) * Rr / 10)).length)
      = [38, 36, 35, 33, 31, 30, 28, 26, 24, 22, 20, 18, 16, 14, 12,
         10, 8, 6, 4, 3, 0] := by
  norm_num [cs, Rr, List.range_succ, List.map_cons, List.filter_cons]

/-- s-halves and A-strata: (count, positive count, sum). -/
theorem strata :
    (triples.filter (fun t => t.1 <= 16)).length = 19 ∧
    ((triples.filter (fun t => t.1 <= 16)).filter
      (fun t => 0 < t.2.2)).length = 10 ∧
    ((triples.filter (fun t => t.1 <= 16)).map (fun t => t.2.2)).sum
      = 59 / 4 ∧
    (triples.filter (fun t => 17 <= t.1)).length = 19 ∧
    ((triples.filter (fun t => 17 <= t.1)).filter
      (fun t => 0 < t.2.2)).length = 10 ∧
    ((triples.filter (fun t => 17 <= t.1)).map (fun t => t.2.2)).sum
      = 649 / 25 ∧
    (triples.filter (fun t => t.2.1 <= 3)).length = 18 ∧
    ((triples.filter (fun t => t.2.1 <= 3)).filter
      (fun t => 0 < t.2.2)).length = 7 ∧
    ((triples.filter (fun t => t.2.1 <= 3)).map (fun t => t.2.2)).sum
      = -1607 / 20 ∧
    (triples.filter (fun t => 4 <= t.2.1)).length = 20 ∧
    ((triples.filter (fun t => 4 <= t.2.1)).filter
      (fun t => 0 < t.2.2)).length = 13 ∧
    ((triples.filter (fun t => 4 <= t.2.1)).map (fun t => t.2.2)).sum
      = 6053 / 50 := by
  norm_num [triples, List.filter_cons, List.map_cons, List.sum_cons]

end BindingSplitMu510Stage1A
