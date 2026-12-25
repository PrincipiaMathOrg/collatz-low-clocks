import Collatz.Community.Ledger.EPeakDcThresholdsExt316

namespace FourteenMergerRows

/-- Rows `(k, r, a, n, j)` from the part table. -/
def rows : List (Nat × Nat × Nat × Nat × Nat) :=
  [(7, 66, 165207695, 27518828544, 35), (8, 34, 123776583, 429981696, 30),
   (9, 98, 612986260, 859963392, 29), (9, 346, 74226969, 1719926784, 24),
   (10, 4, 201053698, 644972544, 26), (10, 218, 3813935389, 8707129344, 30),
   (10, 482, 10055354, 107495424, 30), (10, 616, 106076252, 967458816, 24),
   (10, 841, 77644340106, 2115832430592, 20), (10, 266, 42824525, 53747712, 29),
   (10, 270, 12790753, 26873856, 25), (10, 397, 68784, 995328, 26),
   (10, 857, 41047338420, 78364164096, 30), (10, 345, 21535078, 57395628, 17)]

theorem rows_length : rows.length = 14 := by decide

/-- Subprogression parameter and centre. -/
def t (k r a n z : Nat) : Nat := r + 2 ^ k * (a + n * z)
def C (k r a n z : Nat) : Nat := 82 + 576 * t k r a n z

theorem C_mod_576 (k r a n z : Nat) : C k r a n z % 576 = 82 := by
  unfold C; omega

theorem t_period (k r a n z : Nat) :
    t k r a n (z + 1) = t k r a n z + 2 ^ k * n := by
  unfold t; ring

theorem C_period (k r a n z : Nat) :
    C k r a n (z + 1) = C k r a n z + 576 * (2 ^ k * n) := by
  unfold C t; ring

/-- Conditional veto interface: Merged/PaidCrossed and the Active definition
are explicit hypotheses (Active is not hosted on the build server). -/
theorem veto_interface {Active Paid : Nat → Prop} {c : Nat}
    (hPaid : Paid c) (hVeto : ∀ x, Paid x → ¬ Active x) : ¬ Active c :=
  hVeto c hPaid

end FourteenMergerRows
