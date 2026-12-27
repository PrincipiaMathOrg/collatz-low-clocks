set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 859.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 859, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 859 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 859.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ859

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










/-- Cell 0 at j = 859: u = 0 + 859*2 = 1718, B = 989650, arrivals 82/112. -/
theorem cell0_arrivals :
    iter 82 989650 = 1 ∧ iter 112 8906849 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 989650 ↔ P 8906849 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 111, value 2. -/
theorem cell0_meet : iter 111 989650 = iter 111 8906849 := by
  decide +kernel
/-- Cell 1 at j = 859: u = 1 + 859*4 = 3437, B = 1979794, arrivals 121/121. -/
theorem cell1_arrivals :
    iter 121 1979794 = 1 ∧ iter 121 17818145 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1979794 ↔ P 17818145 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 30, value 79373. -/
theorem cell1_meet : iter 30 1979794 = iter 30 17818145 := by
  decide +kernel
/-- Cell 2 at j = 859: u = 7 + 859*8 = 6879, B = 3962386, arrivals 122/130. -/
theorem cell2_arrivals :
    iter 122 3962386 = 1 ∧ iter 130 35661473 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3962386 ↔ P 35661473 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 129, value 2. -/
theorem cell2_meet : iter 129 3962386 = iter 129 35661473 := by
  decide +kernel
/-- Cell 3 at j = 859: u = 11 + 859*16 = 13755, B = 7922962, arrivals 69/131. -/
theorem cell3_arrivals :
    iter 69 7922962 = 1 ∧ iter 131 71306657 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7922962 ↔ P 71306657 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 130, value 2. -/
theorem cell3_meet : iter 130 7922962 = iter 130 71306657 := by
  decide +kernel
/-- Cell 4 at j = 859: u = 19 + 859*32 = 27507, B = 15844114, arrivals 100/151. -/
theorem cell4_arrivals :
    iter 100 15844114 = 1 ∧ iter 151 142597025 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15844114 ↔ P 142597025 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 15844114 ≠ iter k 142597025 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 859: u = 3 + 859*64 = 54979, B = 31667986, arrivals 266/144. -/
theorem cell5_arrivals :
    iter 266 31667986 = 1 ∧ iter 144 285011873 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31667986 ↔ P 285011873 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 265, value 2. -/
theorem cell5_meet : iter 265 31667986 = iter 265 285011873 := by
  decide +kernel
/-- Cell 6 at j = 859: u = 99 + 859*128 = 110051, B = 63389458, arrivals 199/199. -/
theorem cell6_arrivals :
    iter 199 63389458 = 1 ∧ iter 199 570505121 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63389458 ↔ P 570505121 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 34, value 38596115. -/
theorem cell6_meet : iter 34 63389458 = iter 34 570505121 := by
  decide +kernel
/-- Cell 7 at j = 859: u = 35 + 859*256 = 219939, B = 126684946, arrivals 89/127. -/
theorem cell7_arrivals :
    iter 89 126684946 = 1 ∧ iter 127 1140164513 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126684946 ↔ P 1140164513 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 126, value 2. -/
theorem cell7_meet : iter 126 126684946 = iter 126 1140164513 := by
  decide +kernel
/-- Cell 8 at j = 859: u = 419 + 859*512 = 440227, B = 253570834, arrivals 90/136. -/
theorem cell8_arrivals :
    iter 90 253570834 = 1 ∧ iter 136 2282137505 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253570834 ↔ P 2282137505 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 135, value 2. -/
theorem cell8_meet : iter 135 253570834 = iter 135 2282137505 := by
  decide +kernel
/-- Cell 9 at j = 859: u = 675 + 859*1024 = 880291, B = 507047698, arrivals 202/202. -/
theorem cell9_arrivals :
    iter 202 507047698 = 1 ∧ iter 202 4563429281 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 507047698 ↔ P 4563429281 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 81, value 619550. -/
theorem cell9_meet : iter 81 507047698 = iter 81 4563429281 := by
  decide +kernel
/-- Cell 10 at j = 859: u = 163 + 859*2048 = 1759395, B = 1013411602, arrivals 122/233. -/
theorem cell10_arrivals :
    iter 122 1013411602 = 1 ∧ iter 233 9120704417 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1013411602 ↔ P 9120704417 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1013411602 ≠ iter k 9120704417 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 859: u = 1187 + 859*4096 = 3519651, B = 2027319058, arrivals 120/215. -/
theorem cell11_arrivals :
    iter 120 2027319058 = 1 ∧ iter 215 18245871521 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2027319058 ↔ P 18245871521 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2027319058 ≠ iter k 18245871521 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 859: u = 7331 + 859*8192 = 7044259, B = 4057493266, arrivals 140/197. -/
theorem cell12_arrivals :
    iter 140 4057493266 = 1 ∧ iter 197 36517439393 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4057493266 ↔ P 36517439393 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4057493266 ≠ iter k 36517439393 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 859: u = 3235 + 859*16384 = 14077091, B = 8108404498, arrivals 179/217. -/
theorem cell13_arrivals :
    iter 179 8108404498 = 1 ∧ iter 217 72975640481 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8108404498 ↔ P 72975640481 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 216, value 2. -/
theorem cell13_meet : iter 216 8108404498 = iter 216 72975640481 := by
  decide +kernel
/-- Cell 14 at j = 859: u = 11427 + 859*32768 = 28159139, B = 16219664146, arrivals 142/142. -/
theorem cell14_arrivals :
    iter 142 16219664146 = 1 ∧ iter 142 145976977313 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16219664146 ↔ P 145976977313 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 46, value 21699560. -/
theorem cell14_meet : iter 46 16219664146 = iter 46 145976977313 := by
  decide +kernel
/-- Cell 16 at j = 859: u = 27811 + 859*131072 = 112618659, B = 64868347666, arrivals 128/128. -/
theorem cell16_arrivals :
    iter 128 64868347666 = 1 ∧ iter 128 583815128993 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64868347666 ↔ P 583815128993 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 128424539. -/
theorem cell16_meet : iter 28 64868347666 = iter 28 583815128993 := by
  decide +kernel
/-- Cell 17 at j = 859: u = 224419 + 859*262144 = 225406115, B = 129833922322, arrivals 137/145. -/
theorem cell17_arrivals :
    iter 137 129833922322 = 1 ∧ iter 145 1168505300897 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129833922322 ↔ P 1168505300897 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 144, value 2. -/
theorem cell17_meet : iter 144 129833922322 = iter 144 1168505300897 := by
  decide +kernel
/-- Cell 18 at j = 859: u = 93347 + 859*524288 = 450456739, B = 259463081746, arrivals 222/268. -/
theorem cell18_arrivals :
    iter 222 259463081746 = 1 ∧ iter 268 2335167735713 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259463081746 ↔ P 2335167735713 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 267, value 2. -/
theorem cell18_meet : iter 267 259463081746 = iter 267 2335167735713 := by
  decide +kernel
/-- Cell 28 at j = 859: u = 409824419 + 859*452984832 = 389523795107, B = 224365705981714, arrivals 189/189. -/
theorem cell28_arrivals :
    iter 189 224365705981714 = 1 ∧ iter 189 2019291353835425 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224365705981714 ↔ P 2019291353835425 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 48, value 8338021940. -/
theorem cell28_meet : iter 48 224365705981714 = iter 48 2019291353835425 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 859: [4, 10, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15844114 ≠ iter k 142597025 ∧
    iter k 1013411602 ≠ iter k 9120704417 ∧
    iter k 2027319058 ≠ iter k 18245871521 ∧
    iter k 4057493266 ≠ iter k 36517439393 :=
  ⟨cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ859
