set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 805.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 805, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 805 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 805.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ805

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










/-- Cell 0 at j = 805: u = 0 + 805*2 = 1610, B = 927442, arrivals 131/131. -/
theorem cell0_arrivals :
    iter 131 927442 = 1 ∧ iter 131 8346977 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 927442 ↔ P 8346977 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 62, value 125. -/
theorem cell0_meet : iter 62 927442 = iter 62 8346977 := by
  decide +kernel
/-- Cell 1 at j = 805: u = 1 + 805*4 = 3221, B = 1855378, arrivals 113/132. -/
theorem cell1_arrivals :
    iter 113 1855378 = 1 ∧ iter 132 16698401 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1855378 ↔ P 16698401 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1855378 ≠ iter k 16698401 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 805: u = 7 + 805*8 = 6447, B = 3713554, arrivals 95/125. -/
theorem cell2_arrivals :
    iter 95 3713554 = 1 ∧ iter 125 33421985 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3713554 ↔ P 33421985 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 124, value 2. -/
theorem cell2_meet : iter 124 3713554 = iter 124 33421985 := by
  decide +kernel
/-- Cell 3 at j = 805: u = 11 + 805*16 = 12891, B = 7425298, arrivals 61/134. -/
theorem cell3_arrivals :
    iter 61 7425298 = 1 ∧ iter 134 66827681 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7425298 ↔ P 66827681 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7425298 ≠ iter k 66827681 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 805: u = 19 + 805*32 = 25779, B = 14848786, arrivals 200/97. -/
theorem cell4_arrivals :
    iter 200 14848786 = 1 ∧ iter 97 133639073 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14848786 ↔ P 133639073 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 14848786 ≠ iter k 133639073 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 805: u = 3 + 805*64 = 51523, B = 29677330, arrivals 117/79. -/
theorem cell5_arrivals :
    iter 117 29677330 = 1 ∧ iter 79 267095969 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29677330 ↔ P 267095969 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 116, value 2. -/
theorem cell5_meet : iter 116 29677330 = iter 116 267095969 := by
  decide +kernel
/-- Cell 6 at j = 805: u = 99 + 805*128 = 103139, B = 59408146, arrivals 156/156. -/
theorem cell6_arrivals :
    iter 156 59408146 = 1 ∧ iter 156 534673313 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59408146 ↔ P 534673313 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 73, value 8498. -/
theorem cell6_meet : iter 73 59408146 = iter 73 534673313 := by
  decide +kernel
/-- Cell 7 at j = 805: u = 35 + 805*256 = 206115, B = 118722322, arrivals 100/138. -/
theorem cell7_arrivals :
    iter 100 118722322 = 1 ∧ iter 138 1068500897 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118722322 ↔ P 1068500897 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 137, value 2. -/
theorem cell7_meet : iter 137 118722322 = iter 137 1068500897 := by
  decide +kernel
/-- Cell 8 at j = 805: u = 419 + 805*512 = 412579, B = 237645586, arrivals 128/128. -/
theorem cell8_arrivals :
    iter 128 237645586 = 1 ∧ iter 128 2138810273 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237645586 ↔ P 2138810273 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 7527746. -/
theorem cell8_meet : iter 24 237645586 = iter 24 2138810273 := by
  decide +kernel
/-- Cell 9 at j = 805: u = 675 + 805*1024 = 824995, B = 475197202, arrivals 132/129. -/
theorem cell9_arrivals :
    iter 132 475197202 = 1 ∧ iter 129 4276774817 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 475197202 ↔ P 4276774817 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 475197202 ≠ iter k 4276774817 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 805: u = 163 + 805*2048 = 1648803, B = 949710610, arrivals 103/141. -/
theorem cell10_arrivals :
    iter 103 949710610 = 1 ∧ iter 141 8547395489 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 949710610 ↔ P 8547395489 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 140, value 2. -/
theorem cell10_meet : iter 140 949710610 = iter 140 8547395489 := by
  decide +kernel
/-- Cell 11 at j = 805: u = 1187 + 805*4096 = 3298467, B = 1899917074, arrivals 150/188. -/
theorem cell11_arrivals :
    iter 150 1899917074 = 1 ∧ iter 188 17099253665 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1899917074 ↔ P 17099253665 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 187, value 2. -/
theorem cell11_meet : iter 187 1899917074 = iter 187 17099253665 := by
  decide +kernel
/-- Cell 12 at j = 805: u = 7331 + 805*8192 = 6601891, B = 3802689298, arrivals 105/200. -/
theorem cell12_arrivals :
    iter 105 3802689298 = 1 ∧ iter 200 34224203681 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3802689298 ↔ P 34224203681 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3802689298 ≠ iter k 34224203681 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 805: u = 3235 + 805*16384 = 13192355, B = 7598796562, arrivals 152/125. -/
theorem cell13_arrivals :
    iter 152 7598796562 = 1 ∧ iter 125 68389169057 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7598796562 ↔ P 68389169057 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7598796562 ≠ iter k 68389169057 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 805: u = 11427 + 805*32768 = 26389667, B = 15200448274, arrivals 202/210. -/
theorem cell14_arrivals :
    iter 202 15200448274 = 1 ∧ iter 210 136804034465 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15200448274 ↔ P 136804034465 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 209, value 2. -/
theorem cell14_meet : iter 209 15200448274 = iter 209 136804034465 := by
  decide +kernel
/-- Cell 16 at j = 805: u = 27811 + 805*131072 = 105540771, B = 60791484178, arrivals 166/155. -/
theorem cell16_arrivals :
    iter 166 60791484178 = 1 ∧ iter 155 547123357601 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60791484178 ↔ P 547123357601 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 60791484178 ≠ iter k 547123357601 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 805: u = 224419 + 805*262144 = 211250339, B = 121680195346, arrivals 156/156. -/
theorem cell17_arrivals :
    iter 156 121680195346 = 1 ∧ iter 156 1095121758113 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121680195346 ↔ P 1095121758113 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 132, value 692. -/
theorem cell17_meet : iter 132 121680195346 = iter 132 1095121758113 := by
  decide +kernel
/-- Cell 18 at j = 805: u = 93347 + 805*524288 = 422145187, B = 243155627794, arrivals 111/130. -/
theorem cell18_arrivals :
    iter 111 243155627794 = 1 ∧ iter 130 2188400650145 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243155627794 ↔ P 2188400650145 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 243155627794 ≠ iter k 2188400650145 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 805: u = 409824419 + 805*452984832 = 365062614179, B = 210276065767186, arrivals 165/181. -/
theorem cell28_arrivals :
    iter 165 210276065767186 = 1 ∧ iter 181 1892484591904673 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210276065767186 ↔ P 1892484591904673 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 180, value 2. -/
theorem cell28_meet : iter 180 210276065767186 = iter 180 1892484591904673 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 805: [1, 3, 4, 9, 12, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1855378 ≠ iter k 16698401 ∧
    iter k 7425298 ≠ iter k 66827681 ∧
    iter k 14848786 ≠ iter k 133639073 ∧
    iter k 475197202 ≠ iter k 4276774817 ∧
    iter k 3802689298 ≠ iter k 34224203681 ∧
    iter k 7598796562 ≠ iter k 68389169057 ∧
    iter k 60791484178 ≠ iter k 547123357601 ∧
    iter k 243155627794 ≠ iter k 2188400650145 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ805
