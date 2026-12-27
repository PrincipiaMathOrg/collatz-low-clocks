set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1133.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1133, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1133 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1133.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1133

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










/-- Cell 0 at j = 1133: u = 0 + 1133*2 = 2266, B = 1305298, arrivals 122/103. -/
theorem cell0_arrivals :
    iter 122 1305298 = 1 ∧ iter 103 11747681 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1305298 ↔ P 11747681 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1305298 ≠ iter k 11747681 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1133: u = 1 + 1133*4 = 4533, B = 2611090, arrivals 104/131. -/
theorem cell1_arrivals :
    iter 104 2611090 = 1 ∧ iter 131 23499809 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2611090 ↔ P 23499809 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2611090 ≠ iter k 23499809 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1133: u = 7 + 1133*8 = 9071, B = 5224978, arrivals 105/162. -/
theorem cell2_arrivals :
    iter 105 5224978 = 1 ∧ iter 162 47024801 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5224978 ↔ P 47024801 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5224978 ≠ iter k 47024801 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1133: u = 11 + 1133*16 = 18139, B = 10448146, arrivals 152/106. -/
theorem cell3_arrivals :
    iter 152 10448146 = 1 ∧ iter 106 94033313 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10448146 ↔ P 94033313 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 151, value 2. -/
theorem cell3_meet : iter 151 10448146 = iter 151 94033313 := by
  decide +kernel
/-- Cell 4 at j = 1133: u = 19 + 1133*32 = 36275, B = 20894482, arrivals 69/107. -/
theorem cell4_arrivals :
    iter 69 20894482 = 1 ∧ iter 107 188050337 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20894482 ↔ P 188050337 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 106, value 2. -/
theorem cell4_meet : iter 106 20894482 = iter 106 188050337 := by
  decide +kernel
/-- Cell 5 at j = 1133: u = 3 + 1133*64 = 72515, B = 41768722, arrivals 108/211. -/
theorem cell5_arrivals :
    iter 108 41768722 = 1 ∧ iter 211 375918497 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41768722 ↔ P 375918497 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 41768722 ≠ iter k 375918497 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1133: u = 99 + 1133*128 = 145123, B = 83590930, arrivals 193/185. -/
theorem cell6_arrivals :
    iter 193 83590930 = 1 ∧ iter 185 752318369 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83590930 ↔ P 752318369 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 192, value 2. -/
theorem cell6_meet : iter 192 83590930 = iter 192 752318369 := by
  decide +kernel
/-- Cell 7 at j = 1133: u = 35 + 1133*256 = 290083, B = 167087890, arrivals 137/137. -/
theorem cell7_arrivals :
    iter 137 167087890 = 1 ∧ iter 137 1503791009 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167087890 ↔ P 1503791009 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 95, value 1010. -/
theorem cell7_meet : iter 95 167087890 = iter 95 1503791009 := by
  decide +kernel
/-- Cell 8 at j = 1133: u = 419 + 1133*512 = 580515, B = 334376722, arrivals 130/141. -/
theorem cell8_arrivals :
    iter 130 334376722 = 1 ∧ iter 141 3009390497 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 334376722 ↔ P 3009390497 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 334376722 ≠ iter k 3009390497 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1133: u = 675 + 1133*1024 = 1160867, B = 668659474, arrivals 142/131. -/
theorem cell9_arrivals :
    iter 142 668659474 = 1 ∧ iter 131 6017935265 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 668659474 ↔ P 6017935265 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 668659474 ≠ iter k 6017935265 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1133: u = 163 + 1133*2048 = 2320547, B = 1336635154, arrivals 113/113. -/
theorem cell10_arrivals :
    iter 113 1336635154 = 1 ∧ iter 113 12029716385 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1336635154 ↔ P 12029716385 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 90, value 1064. -/
theorem cell10_meet : iter 90 1336635154 = iter 90 12029716385 := by
  decide +kernel
/-- Cell 11 at j = 1133: u = 1187 + 1133*4096 = 4641955, B = 2673766162, arrivals 160/160. -/
theorem cell11_arrivals :
    iter 160 2673766162 = 1 ∧ iter 160 24063895457 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2673766162 ↔ P 24063895457 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 88, value 2067407. -/
theorem cell11_meet : iter 88 2673766162 = iter 88 24063895457 := by
  decide +kernel
/-- Cell 12 at j = 1133: u = 7331 + 1133*8192 = 9288867, B = 5350387474, arrivals 191/172. -/
theorem cell12_arrivals :
    iter 191 5350387474 = 1 ∧ iter 172 48153487265 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5350387474 ↔ P 48153487265 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5350387474 ≠ iter k 48153487265 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1133: u = 3235 + 1133*16384 = 18566307, B = 10694192914, arrivals 116/165. -/
theorem cell13_arrivals :
    iter 116 10694192914 = 1 ∧ iter 165 96247736225 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10694192914 ↔ P 96247736225 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 10694192914 ≠ iter k 96247736225 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1133: u = 11427 + 1133*32768 = 37137571, B = 21391240978, arrivals 155/144. -/
theorem cell14_arrivals :
    iter 155 21391240978 = 1 ∧ iter 144 192521168801 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21391240978 ↔ P 192521168801 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 21391240978 ≠ iter k 192521168801 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1133: u = 27811 + 1133*131072 = 148532387, B = 85554654994, arrivals 119/146. -/
theorem cell16_arrivals :
    iter 119 85554654994 = 1 ∧ iter 146 769991894945 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85554654994 ↔ P 769991894945 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 85554654994 ≠ iter k 769991894945 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1133: u = 224419 + 1133*262144 = 297233571, B = 171206536978, arrivals 139/147. -/
theorem cell17_arrivals :
    iter 139 171206536978 = 1 ∧ iter 147 1540858832801 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171206536978 ↔ P 1540858832801 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 146, value 2. -/
theorem cell17_meet : iter 146 171206536978 = iter 146 1540858832801 := by
  decide +kernel
/-- Cell 18 at j = 1133: u = 93347 + 1133*524288 = 594111651, B = 342208311058, arrivals 232/170. -/
theorem cell18_arrivals :
    iter 232 342208311058 = 1 ∧ iter 170 3079874799521 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 342208311058 ↔ P 3079874799521 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 231, value 2. -/
theorem cell18_meet : iter 231 342208311058 = iter 231 3079874799521 := by
  decide +kernel
/-- Cell 28 at j = 1133: u = 409824419 + 1133*452984832 = 513641639075, B = 295857584107282, arrivals 156/237. -/
theorem cell28_arrivals :
    iter 156 295857584107282 = 1 ∧ iter 237 2662718256965537 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295857584107282 ↔ P 2662718256965537 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 295857584107282 ≠ iter k 2662718256965537 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 1133: [0, 1, 2, 5, 8, 9, 12, 13, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1305298 ≠ iter k 11747681 ∧
    iter k 2611090 ≠ iter k 23499809 ∧
    iter k 5224978 ≠ iter k 47024801 ∧
    iter k 41768722 ≠ iter k 375918497 ∧
    iter k 334376722 ≠ iter k 3009390497 ∧
    iter k 668659474 ≠ iter k 6017935265 ∧
    iter k 5350387474 ≠ iter k 48153487265 ∧
    iter k 10694192914 ≠ iter k 96247736225 ∧
    iter k 21391240978 ≠ iter k 192521168801 ∧
    iter k 85554654994 ≠ iter k 769991894945 ∧
    iter k 295857584107282 ≠ iter k 2662718256965537 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1133
