set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 226.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 226, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 226 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 226.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ226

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










/-- Cell 0 at j = 226: u = 0 + 226*2 = 452, B = 260434, arrivals 99/118. -/
theorem cell0_arrivals :
    iter 99 260434 = 1 ∧ iter 118 2343905 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260434 ↔ P 2343905 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 260434 ≠ iter k 2343905 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 226: u = 1 + 226*4 = 905, B = 521362, arrivals 146/108. -/
theorem cell1_arrivals :
    iter 146 521362 = 1 ∧ iter 108 4692257 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 521362 ↔ P 4692257 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 145, value 2. -/
theorem cell1_meet : iter 145 521362 = iter 145 4692257 := by
  decide +kernel
/-- Cell 2 at j = 226: u = 7 + 226*8 = 1815, B = 1045522, arrivals 109/128. -/
theorem cell2_arrivals :
    iter 109 1045522 = 1 ∧ iter 128 9409697 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1045522 ↔ P 9409697 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1045522 ≠ iter k 9409697 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 226: u = 11 + 226*16 = 3627, B = 2089234, arrivals 194/91. -/
theorem cell3_arrivals :
    iter 194 2089234 = 1 ∧ iter 91 18803105 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2089234 ↔ P 18803105 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2089234 ≠ iter k 18803105 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 226: u = 19 + 226*32 = 7251, B = 4176658, arrivals 57/149. -/
theorem cell4_arrivals :
    iter 57 4176658 = 1 ∧ iter 149 37589921 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4176658 ↔ P 37589921 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 148, value 2. -/
theorem cell4_meet : iter 148 4176658 = iter 148 37589921 := by
  decide +kernel
/-- Cell 5 at j = 226: u = 3 + 226*64 = 14467, B = 8333074, arrivals 112/177. -/
theorem cell5_arrivals :
    iter 112 8333074 = 1 ∧ iter 177 74997665 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8333074 ↔ P 74997665 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 8333074 ≠ iter k 74997665 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 226: u = 99 + 226*128 = 29027, B = 16719634, arrivals 94/94. -/
theorem cell6_arrivals :
    iter 94 16719634 = 1 ∧ iter 94 150476705 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16719634 ↔ P 150476705 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 36, value 282782. -/
theorem cell6_meet : iter 36 16719634 = iter 36 150476705 := by
  decide +kernel
/-- Cell 7 at j = 226: u = 35 + 226*256 = 57891, B = 33345298, arrivals 109/133. -/
theorem cell7_arrivals :
    iter 109 33345298 = 1 ∧ iter 133 300107681 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33345298 ↔ P 300107681 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 132, value 2. -/
theorem cell7_meet : iter 132 33345298 = iter 132 300107681 := by
  decide +kernel
/-- Cell 8 at j = 226: u = 419 + 226*512 = 116131, B = 66891538, arrivals 199/218. -/
theorem cell8_arrivals :
    iter 199 66891538 = 1 ∧ iter 218 602023841 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66891538 ↔ P 602023841 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 66891538 ≠ iter k 602023841 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 226: u = 675 + 226*1024 = 232099, B = 133689106, arrivals 127/146. -/
theorem cell9_arrivals :
    iter 127 133689106 = 1 ∧ iter 146 1203201953 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133689106 ↔ P 1203201953 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 133689106 ≠ iter k 1203201953 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 226: u = 163 + 226*2048 = 463011, B = 266694418, arrivals 109/201. -/
theorem cell10_arrivals :
    iter 109 266694418 = 1 ∧ iter 201 2400249761 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266694418 ↔ P 2400249761 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 200, value 2. -/
theorem cell10_meet : iter 200 266694418 = iter 200 2400249761 := by
  decide +kernel
/-- Cell 11 at j = 226: u = 1187 + 226*4096 = 926883, B = 533884690, arrivals 183/113. -/
theorem cell11_arrivals :
    iter 183 533884690 = 1 ∧ iter 113 4804962209 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 533884690 ↔ P 4804962209 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 182, value 2. -/
theorem cell11_meet : iter 182 533884690 = iter 182 4804962209 := by
  decide +kernel
/-- Cell 12 at j = 226: u = 7331 + 226*8192 = 1858723, B = 1070624530, arrivals 184/138. -/
theorem cell12_arrivals :
    iter 184 1070624530 = 1 ∧ iter 138 9635620769 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1070624530 ↔ P 9635620769 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 183, value 2. -/
theorem cell12_meet : iter 183 1070624530 = iter 183 9635620769 := by
  decide +kernel
/-- Cell 13 at j = 226: u = 3235 + 226*16384 = 3706019, B = 2134667026, arrivals 139/147. -/
theorem cell13_arrivals :
    iter 139 2134667026 = 1 ∧ iter 147 19212003233 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2134667026 ↔ P 19212003233 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 146, value 2. -/
theorem cell13_meet : iter 146 2134667026 = iter 146 19212003233 := by
  decide +kernel
/-- Cell 14 at j = 226: u = 11427 + 226*32768 = 7416995, B = 4272189202, arrivals 178/102. -/
theorem cell14_arrivals :
    iter 178 4272189202 = 1 ∧ iter 102 38449702817 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4272189202 ↔ P 38449702817 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 177, value 2. -/
theorem cell14_meet : iter 177 4272189202 = iter 177 38449702817 := by
  decide +kernel
/-- Cell 16 at j = 226: u = 27811 + 226*131072 = 29650083, B = 17078447890, arrivals 118/118. -/
theorem cell16_arrivals :
    iter 118 17078447890 = 1 ∧ iter 118 153706031009 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17078447890 ↔ P 153706031009 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 38037863. -/
theorem cell16_meet : iter 31 17078447890 = iter 31 153706031009 := by
  decide +kernel
/-- Cell 17 at j = 226: u = 224419 + 226*262144 = 59468963, B = 34254122770, arrivals 216/189. -/
theorem cell17_arrivals :
    iter 216 34254122770 = 1 ∧ iter 189 308287104929 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34254122770 ↔ P 308287104929 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 34254122770 ≠ iter k 308287104929 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 226: u = 93347 + 226*524288 = 118582435, B = 68303482642, arrivals 174/247. -/
theorem cell18_arrivals :
    iter 174 68303482642 = 1 ∧ iter 247 614731343777 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68303482642 ↔ P 614731343777 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 68303482642 ≠ iter k 614731343777 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 226: u = 409824419 + 226*452984832 = 102784396451, B = 59203812355858, arrivals 157/344. -/
theorem cell28_arrivals :
    iter 157 59203812355858 = 1 ∧ iter 344 532834311202721 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59203812355858 ↔ P 532834311202721 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 59203812355858 ≠ iter k 532834311202721 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 226: [0, 2, 3, 5, 8, 9, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 260434 ≠ iter k 2343905 ∧
    iter k 1045522 ≠ iter k 9409697 ∧
    iter k 2089234 ≠ iter k 18803105 ∧
    iter k 8333074 ≠ iter k 74997665 ∧
    iter k 66891538 ≠ iter k 602023841 ∧
    iter k 133689106 ≠ iter k 1203201953 ∧
    iter k 34254122770 ≠ iter k 308287104929 ∧
    iter k 68303482642 ≠ iter k 614731343777 ∧
    iter k 59203812355858 ≠ iter k 532834311202721 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ226
