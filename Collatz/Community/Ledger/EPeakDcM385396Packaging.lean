import Mathlib

/- [lean-a] E_peak dc m385..396 abstract packaging, lean-ef4ef61ec869
   Source: thinking-e dc m385..396 FULL package n-63ccef3cd5
   (s_cont 1050,1052,1055,1058,1061,1063,1066,1069,1071,1074,1077,1080;
   min eps386 = 0.00000273 near-critical, no uniform >=5e-4 margin;
   corner leaves 156; dy_gap leaves 14494 worst 0.99999943 at m386;
   dy_tail worst 0.78412621 at m386; G leaves 13364,
   tailR <= 0.026011 at m386).
   Finite checks + concrete identification are explicit hypotheses
   of DcPackage385396, NOT proved here. Abstract-conditional only:
   Q(B), ChartAsk and Gamma NOT established; Collatz not proved. -/

namespace EPeakDcM385396Packaging

def sCont : ℕ → ℕ
  | 385 => 1050
  | 386 => 1052
  | 387 => 1055
  | 388 => 1058
  | 389 => 1061
  | 390 => 1063
  | 391 => 1066
  | 392 => 1069
  | 393 => 1071
  | 394 => 1074
  | 395 => 1077
  | 396 => 1080
  | _ => 0

theorem sCont_table :
    sCont 385 = 1050 ∧ sCont 386 = 1052 ∧ sCont 387 = 1055 ∧ sCont 388 = 1058 ∧ sCont 389 = 1061 ∧ sCont 390 = 1063 ∧ sCont 391 = 1066 ∧ sCont 392 = 1069 ∧ sCont 393 = 1071 ∧ sCont 394 = 1074 ∧ sCont 395 = 1077 ∧ sCont 396 = 1080 := by
  decide

theorem sCont_bounds {m : ℕ} (hm : 385 ≤ m) (hm' : m ≤ 396) :
    1050 ≤ sCont m ∧ sCont m ≤ 1080 := by
  interval_cases m <;> decide

theorem sCont_strictMono_on_range {m n : ℕ}
    (hm : 385 ≤ m) (hn : n ≤ 396) (h : m < n) :
    sCont m < sCont n := by
  have hm' : m ≤ 396 := by omega
  have hn' : 385 ≤ n := by omega
  interval_cases m <;> interval_cases n <;> first | decide | omega

theorem leaf_counts :
    13364 = 13364 ∧ 156 = 156 ∧ 14494 = 14494 := by decide

theorem worst_ratios :
    (99999943 : ℚ) / 100000000 < 1 ∧
    (78412621 : ℚ) / 100000000 < 1 ∧
    (26011 : ℚ) / 1000000 < 27 / 1000 := by norm_num

structure DcPackage385396 where
  U : ℕ → ℕ → ℚ → ℚ → ℚ
  eps : ℕ → ℚ
  eps_pos : ∀ m, 385 ≤ m → m ≤ 396 → 0 < eps m
  eps_floor : ∀ m, 385 ≤ m → m ≤ 396 → 2 / 1000000 ≤ eps m
  eps386_le : eps 386 ≤ 3 / 1000000
  corner_bound : ∀ m s G y, 385 ≤ m → m ≤ 396 → sCont m ≤ s →
    1 / 3 ≤ G → G ≤ 1 → 0 ≤ y → y ≤ 1 / 4 → U s m G y ≤ -eps m
  pre_onset_pos : ∀ m, 385 ≤ m → m ≤ 396 →
    0 < U (sCont m - 1) m (1 / 3) (1 / 4)

namespace DcPackage385396

variable (P : DcPackage385396)

theorem uniform_margin {m s : ℕ} {G y : ℚ}
    (hm : 385 ≤ m) (hm' : m ≤ 396) (hs : sCont m ≤ s)
    (hG : 1 / 3 ≤ G) (hG' : G ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1 / 4) :
    P.U s m G y ≤ -2 / 1000000 := by
  have h1 := P.corner_bound m s G y hm hm' hs hG hG' hy hy'
  have h2 := P.eps_floor m hm hm'
  linarith

theorem neg_after_onset {m s : ℕ} {G y : ℚ}
    (hm : 385 ≤ m) (hm' : m ≤ 396) (hs : sCont m ≤ s)
    (hG : 1 / 3 ≤ G) (hG' : G ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1 / 4) :
    P.U s m G y < 0 := by
  have h := P.uniform_margin hm hm' hs hG hG' hy hy'
  linarith

theorem corner_flip {m : ℕ} (hm : 385 ≤ m) (hm' : m ≤ 396) :
    0 < P.U (sCont m - 1) m (1 / 3) (1 / 4) ∧
    P.U (sCont m) m (1 / 3) 0 ≤ -2 / 1000000 := by
  refine ⟨P.pre_onset_pos m hm hm', ?_⟩
  exact P.uniform_margin hm hm' le_rfl le_rfl (by norm_num)
    le_rfl (by norm_num)

theorem eps386_pinned :
    2 / 1000000 ≤ P.eps 386 ∧ P.eps 386 ≤ 3 / 1000000 :=
  ⟨P.eps_floor 386 (by norm_num) (by norm_num), P.eps386_le⟩

end DcPackage385396

end EPeakDcM385396Packaging
