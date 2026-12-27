import Mathlib

/- [lean-b] lean-6d7a8fbd20b9 BindingSplitMu510Stage1C abstract (land3 split of stage1B land2 3bc89b0e simp maxRecDepth fail; proof-only set_option maxRecDepth/maxHeartbeats, statements identical) finite algebra.
   Binding dictionary c(s,A)=25A-(549/100)s, s=8..25, A=0..s,
   |c| <= R=1049/40, 38 values (mu0.51 dictionary).
   Abstract only: coverage (lean-647421c29819), Gamma, persistence
   NOT established. Goal m=5 distance triple is FALSE as stated
   (corrected in stage2); survival is #{c > kR/10}, not |c|. -/

namespace BindingSplitMu510Stage1C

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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem pair_threshold_counts :
    ((cs.product cs).filter (fun p => Rr ^ 2 / 4 < p.1 * p.2)).length = 292 ∧
    ((cs.product cs).filter (fun p => Rr ^ 2 / 2 < p.1 * p.2)).length = 117 := by
  norm_num [cs, Rr, List.product, List.filter_cons, List.map_cons,
    List.sum_cons, List.flatMap_cons]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem pair_cond_means :
    (((cs.product cs).filter (fun p => 0 < p.1 * p.2)).map
        (fun p => p.1 * p.2)).sum / 724 = 253430437 / 1448000 ∧
    (((cs.product cs).filter (fun p => p.1 * p.2 < 0)).map
        (fun p => p.1 * p.2)).sum / 720 = -156322393 / 900000 := by
  norm_num [cs, Rr, List.product, List.filter_cons, List.map_cons,
    List.sum_cons, List.flatMap_cons]

end BindingSplitMu510Stage1C
