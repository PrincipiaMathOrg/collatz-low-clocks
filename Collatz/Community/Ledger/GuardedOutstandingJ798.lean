set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 798.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 798, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 798 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 798.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ798

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter k n` is the k-fold shortcut iterate. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

theorem iter_succ (k n : Nat) : iter (k + 1) n = T (iter k n) := rfl

theorem iter_add (m k n : Nat) : iter (m + k) n = iter m (iter k n) := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
      have e : m + 1 + k = (m + k) + 1 := by omega
      rw [e, iter_succ, ih, ← iter_succ]

theorem iter_one_even (t : Nat) : iter (2 * t) 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have h : 2 * (t + 1) = 2 + 2 * t := by omega
      rw [h, iter_add, ih]
      rfl

theorem iter_one_odd (t : Nat) : iter (2 * t + 1) 1 = 2 := by
  have h : 2 * t + 1 = 1 + 2 * t := by omega
  rw [h, iter_add, iter_one_even]
  rfl

theorem iter_one_eq (s : Nat) :
    iter s 1 = if s % 2 = 0 then 1 else 2 := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · have hs : s = 2 * (s / 2) := by omega
    rw [hs, iter_one_even]
    simp [h]
  · have hs : s = 2 * (s / 2) + 1 := by omega
    rw [hs, iter_one_odd]
    simp [h]

/-- Opposite-parity arrivals at 1 never meet at equal clocks. -/
theorem never_meet_of_arrivals {x y a b : Nat}
    (hx : iter a x = 1) (hy : iter b y = 1) (hpar : a % 2 ≠ b % 2) :
    ∀ k, iter k x ≠ iter k y := by
  intro k hk
  have hK : iter (a + b + k) x = iter (a + b + k) y := by
    calc iter (a + b + k) x = iter (a + b) (iter k x) := iter_add (a + b) k x
      _ = iter (a + b) (iter k y) := by rw [hk]
      _ = iter (a + b + k) y := (iter_add (a + b) k y).symm
  have ex : iter (a + b + k) x = iter (b + k) 1 := by
    have e : a + b + k = (b + k) + a := by omega
    rw [e, iter_add, hx]
  have ey : iter (a + b + k) y = iter (a + k) 1 := by
    have e : a + b + k = (a + k) + b := by omega
    rw [e, iter_add, hy]
  rw [ex, ey, iter_one_eq, iter_one_eq] at hK
  have hpar' : (b + k) % 2 ≠ (a + k) % 2 := by omega
  by_cases hb : (b + k) % 2 = 0 <;> by_cases ha : (a + k) % 2 = 0 <;>
    simp [hb, ha] at hK
  · exact hpar' (by rw [hb, ha])
  · exact hpar' (by omega)

/-- Explicit-hinv Q transfer from unequal-clock meeting at 1. -/
theorem q_of_arrivals {P : Nat → Prop} {x y a b : Nat}
    (hinv : ∀ n, P n ↔ P (T n))
    (hx : iter a x = 1) (hy : iter b y = 1) : P x ↔ P y := by
  have key : ∀ (k n : Nat), P n ↔ P (iter k n) := by
    intro k
    induction k with
    | zero => intro n; exact Iff.rfl
    | succ k ih =>
        intro n
        exact (ih n).trans (hinv (iter k n))
  exact (key a x).trans (by rw [hx, ← hy]; exact (key b y).symm)










/-- Cell 0 at j = 798: u = 0 + 798*2 = 1596, B = 919378, arrivals 196/131. -/
theorem cell0_arrivals :
    iter 196 919378 = 1 ∧ iter 131 8274401 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 919378 ↔ P 8274401 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 919378 ≠ iter k 8274401 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 798: u = 1 + 798*4 = 3193, B = 1839250, arrivals 94/105. -/
theorem cell1_arrivals :
    iter 94 1839250 = 1 ∧ iter 105 16553249 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1839250 ↔ P 16553249 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1839250 ≠ iter k 16553249 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 798: u = 7 + 798*8 = 6391, B = 3681298, arrivals 106/198. -/
theorem cell2_arrivals :
    iter 106 3681298 = 1 ∧ iter 198 33131681 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3681298 ↔ P 33131681 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 197, value 2. -/
theorem cell2_meet : iter 197 3681298 = iter 197 33131681 := by
  decide +kernel
/-- Cell 3 at j = 798: u = 11 + 798*16 = 12779, B = 7360786, arrivals 134/134. -/
theorem cell3_arrivals :
    iter 134 7360786 = 1 ∧ iter 134 66247073 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7360786 ↔ P 66247073 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 128, value 20. -/
theorem cell3_meet : iter 128 7360786 = iter 128 66247073 := by
  decide +kernel
/-- Cell 4 at j = 798: u = 19 + 798*32 = 25555, B = 14719762, arrivals 62/97. -/
theorem cell4_arrivals :
    iter 62 14719762 = 1 ∧ iter 97 132477857 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14719762 ↔ P 132477857 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 14719762 ≠ iter k 132477857 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 798: u = 3 + 798*64 = 51075, B = 29419282, arrivals 136/144. -/
theorem cell5_arrivals :
    iter 136 29419282 = 1 ∧ iter 144 264773537 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29419282 ↔ P 264773537 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 143, value 2. -/
theorem cell5_meet : iter 143 29419282 = iter 143 264773537 := by
  decide +kernel
/-- Cell 6 at j = 798: u = 99 + 798*128 = 102243, B = 58892050, arrivals 148/148. -/
theorem cell6_arrivals :
    iter 148 58892050 = 1 ∧ iter 148 530028449 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58892050 ↔ P 530028449 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 43, value 1890938. -/
theorem cell6_meet : iter 43 58892050 = iter 43 530028449 := by
  decide +kernel
/-- Cell 7 at j = 798: u = 35 + 798*256 = 204323, B = 117690130, arrivals 138/49. -/
theorem cell7_arrivals :
    iter 138 117690130 = 1 ∧ iter 49 1059211169 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117690130 ↔ P 1059211169 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 117690130 ≠ iter k 1059211169 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 798: u = 419 + 798*512 = 408995, B = 235581202, arrivals 101/101. -/
theorem cell8_arrivals :
    iter 101 235581202 = 1 ∧ iter 101 2120230817 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235581202 ↔ P 2120230817 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 26532812. -/
theorem cell8_meet : iter 19 235581202 = iter 19 2120230817 := by
  decide +kernel
/-- Cell 9 at j = 798: u = 675 + 798*1024 = 817827, B = 471068434, arrivals 102/216. -/
theorem cell9_arrivals :
    iter 102 471068434 = 1 ∧ iter 216 4239615905 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 471068434 ↔ P 4239615905 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 215, value 2. -/
theorem cell9_meet : iter 215 471068434 = iter 215 4239615905 := by
  decide +kernel
/-- Cell 10 at j = 798: u = 163 + 798*2048 = 1634467, B = 941453074, arrivals 187/141. -/
theorem cell10_arrivals :
    iter 187 941453074 = 1 ∧ iter 141 8473077665 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 941453074 ↔ P 8473077665 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 186, value 2. -/
theorem cell10_meet : iter 186 941453074 = iter 186 8473077665 := by
  decide +kernel
/-- Cell 11 at j = 798: u = 1187 + 798*4096 = 3269795, B = 1883402002, arrivals 199/104. -/
theorem cell11_arrivals :
    iter 199 1883402002 = 1 ∧ iter 104 16950618017 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1883402002 ↔ P 16950618017 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1883402002 ≠ iter k 16950618017 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 798: u = 7331 + 798*8192 = 6544547, B = 3769659154, arrivals 135/135. -/
theorem cell12_arrivals :
    iter 135 3769659154 = 1 ∧ iter 135 33926932385 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3769659154 ↔ P 33926932385 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 51, value 52535. -/
theorem cell12_meet : iter 51 3769659154 = iter 51 33926932385 := by
  decide +kernel
/-- Cell 13 at j = 798: u = 3235 + 798*16384 = 13077667, B = 7532736274, arrivals 144/209. -/
theorem cell13_arrivals :
    iter 144 7532736274 = 1 ∧ iter 209 67794626465 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7532736274 ↔ P 67794626465 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7532736274 ≠ iter k 67794626465 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 798: u = 11427 + 798*32768 = 26160291, B = 15068327698, arrivals 153/145. -/
theorem cell14_arrivals :
    iter 153 15068327698 = 1 ∧ iter 145 135614949281 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15068327698 ↔ P 135614949281 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 152, value 2. -/
theorem cell14_meet : iter 152 15068327698 = iter 152 135614949281 := by
  decide +kernel
/-- Cell 16 at j = 798: u = 27811 + 798*131072 = 104623267, B = 60263001874, arrivals 109/193. -/
theorem cell16_arrivals :
    iter 109 60263001874 = 1 ∧ iter 193 542367016865 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60263001874 ↔ P 542367016865 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 192, value 2. -/
theorem cell16_meet : iter 192 60263001874 = iter 192 542367016865 := by
  decide +kernel
/-- Cell 17 at j = 798: u = 224419 + 798*262144 = 209415331, B = 120623230738, arrivals 110/213. -/
theorem cell17_arrivals :
    iter 110 120623230738 = 1 ∧ iter 213 1085609076641 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120623230738 ↔ P 1085609076641 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 120623230738 ≠ iter k 1085609076641 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 798: u = 93347 + 798*524288 = 418475171, B = 241041698578, arrivals 160/160. -/
theorem cell18_arrivals :
    iter 160 241041698578 = 1 ∧ iter 160 2169375287201 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241041698578 ↔ P 2169375287201 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 61, value 7174289. -/
theorem cell18_meet : iter 61 241041698578 = iter 61 2169375287201 := by
  decide +kernel
/-- Cell 28 at j = 798: u = 409824419 + 798*452984832 = 361891720355, B = 208449630924562, arrivals 200/314. -/
theorem cell28_arrivals :
    iter 200 208449630924562 = 1 ∧ iter 314 1876046678321057 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208449630924562 ↔ P 1876046678321057 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 313, value 2. -/
theorem cell28_meet : iter 313 208449630924562 = iter 313 1876046678321057 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 798: [0, 1, 4, 7, 11, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 919378 ≠ iter k 8274401 ∧
    iter k 1839250 ≠ iter k 16553249 ∧
    iter k 14719762 ≠ iter k 132477857 ∧
    iter k 117690130 ≠ iter k 1059211169 ∧
    iter k 1883402002 ≠ iter k 16950618017 ∧
    iter k 7532736274 ≠ iter k 67794626465 ∧
    iter k 120623230738 ≠ iter k 1085609076641 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell7_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ798
