set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2888.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2888, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2888 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2888.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2888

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










/-- Cell 0 at j = 2888: u = 0 + 2888*2 = 5776, B = 3327058, arrivals 93/136. -/
theorem cell0_arrivals :
    iter 93 3327058 = 1 ∧ iter 136 29943521 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3327058 ↔ P 29943521 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3327058 ≠ iter k 29943521 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2888: u = 1 + 2888*4 = 11553, B = 6654610, arrivals 137/137. -/
theorem cell1_arrivals :
    iter 137 6654610 = 1 ∧ iter 137 59891489 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6654610 ↔ P 59891489 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 43, value 2639. -/
theorem cell1_meet : iter 43 6654610 = iter 43 59891489 := by
  decide +kernel
/-- Cell 2 at j = 2888: u = 7 + 2888*8 = 23111, B = 13312018, arrivals 119/165. -/
theorem cell2_arrivals :
    iter 119 13312018 = 1 ∧ iter 165 119808161 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13312018 ↔ P 119808161 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 164, value 2. -/
theorem cell2_meet : iter 164 13312018 = iter 164 119808161 := by
  decide +kernel
/-- Cell 3 at j = 2888: u = 11 + 2888*16 = 46219, B = 26622226, arrivals 112/185. -/
theorem cell3_arrivals :
    iter 112 26622226 = 1 ∧ iter 185 239600033 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26622226 ↔ P 239600033 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26622226 ≠ iter k 239600033 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2888: u = 19 + 2888*32 = 92435, B = 53242642, arrivals 140/167. -/
theorem cell4_arrivals :
    iter 140 53242642 = 1 ∧ iter 167 479183777 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53242642 ↔ P 479183777 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 53242642 ≠ iter k 479183777 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2888: u = 3 + 2888*64 = 184835, B = 106465042, arrivals 168/168. -/
theorem cell5_arrivals :
    iter 168 106465042 = 1 ∧ iter 168 958185377 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106465042 ↔ P 958185377 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 40, value 1012871. -/
theorem cell5_meet : iter 40 106465042 = iter 40 958185377 := by
  decide +kernel
/-- Cell 6 at j = 2888: u = 99 + 2888*128 = 369763, B = 212983570, arrivals 115/115. -/
theorem cell6_arrivals :
    iter 115 212983570 = 1 ∧ iter 115 1916852129 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212983570 ↔ P 1916852129 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 70, value 335. -/
theorem cell6_meet : iter 70 212983570 = iter 70 1916852129 := by
  decide +kernel
/-- Cell 7 at j = 2888: u = 35 + 2888*256 = 739363, B = 425873170, arrivals 143/143. -/
theorem cell7_arrivals :
    iter 143 425873170 = 1 ∧ iter 143 3832858529 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 425873170 ↔ P 3832858529 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 42635405. -/
theorem cell7_meet : iter 16 425873170 = iter 16 3832858529 := by
  decide +kernel
/-- Cell 8 at j = 2888: u = 419 + 2888*512 = 1479075, B = 851947282, arrivals 117/117. -/
theorem cell8_arrivals :
    iter 117 851947282 = 1 ∧ iter 117 7667525537 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 851947282 ↔ P 7667525537 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 63968195. -/
theorem cell8_meet : iter 18 851947282 = iter 18 7667525537 := by
  decide +kernel
/-- Cell 9 at j = 2888: u = 675 + 2888*1024 = 2957987, B = 1703800594, arrivals 191/118. -/
theorem cell9_arrivals :
    iter 191 1703800594 = 1 ∧ iter 118 15334205345 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1703800594 ↔ P 15334205345 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1703800594 ≠ iter k 15334205345 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2888: u = 163 + 2888*2048 = 5914787, B = 3406917394, arrivals 103/135. -/
theorem cell10_arrivals :
    iter 103 3406917394 = 1 ∧ iter 135 30662256545 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3406917394 ↔ P 30662256545 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 134, value 2. -/
theorem cell10_meet : iter 134 3406917394 = iter 134 30662256545 := by
  decide +kernel
/-- Cell 11 at j = 2888: u = 1187 + 2888*4096 = 11830435, B = 6814330642, arrivals 166/166. -/
theorem cell11_arrivals :
    iter 166 6814330642 = 1 ∧ iter 166 61328975777 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6814330642 ↔ P 61328975777 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 87, value 14456. -/
theorem cell11_meet : iter 87 6814330642 = iter 87 61328975777 := by
  decide +kernel
/-- Cell 12 at j = 2888: u = 7331 + 2888*8192 = 23665827, B = 13631516434, arrivals 167/194. -/
theorem cell12_arrivals :
    iter 167 13631516434 = 1 ∧ iter 194 122683647905 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13631516434 ↔ P 122683647905 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13631516434 ≠ iter k 122683647905 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2888: u = 3235 + 2888*16384 = 47320227, B = 27256450834, arrivals 168/176. -/
theorem cell13_arrivals :
    iter 168 27256450834 = 1 ∧ iter 176 245308057505 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27256450834 ↔ P 245308057505 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 175, value 2. -/
theorem cell13_meet : iter 175 27256450834 = iter 175 245308057505 := by
  decide +kernel
/-- Cell 14 at j = 2888: u = 11427 + 2888*32768 = 94645411, B = 54515756818, arrivals 191/191. -/
theorem cell14_arrivals :
    iter 191 54515756818 = 1 ∧ iter 191 490641811361 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54515756818 ↔ P 490641811361 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 29, value 161893154. -/
theorem cell14_meet : iter 29 54515756818 = iter 29 490641811361 := by
  decide +kernel
/-- Cell 16 at j = 2888: u = 27811 + 2888*131072 = 378563747, B = 218052718354, arrivals 125/125. -/
theorem cell16_arrivals :
    iter 125 218052718354 = 1 ∧ iter 125 1962474465185 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218052718354 ↔ P 1962474465185 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 80, value 27074. -/
theorem cell16_meet : iter 80 218052718354 = iter 80 1962474465185 := by
  decide +kernel
/-- Cell 17 at j = 2888: u = 224419 + 2888*262144 = 757296291, B = 436202663698, arrivals 199/218. -/
theorem cell17_arrivals :
    iter 199 436202663698 = 1 ∧ iter 218 3925823973281 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 436202663698 ↔ P 3925823973281 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 436202663698 ≠ iter k 3925823973281 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2888: u = 93347 + 2888*524288 = 1514237091, B = 872200564498, arrivals 111/111. -/
theorem cell18_arrivals :
    iter 111 872200564498 = 1 ∧ iter 111 7849805080481 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 872200564498 ↔ P 7849805080481 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 37, value 91059518. -/
theorem cell18_meet : iter 37 872200564498 = iter 37 7849805080481 := by
  decide +kernel
/-- Cell 28 at j = 2888: u = 409824419 + 2888*452984832 = 1308630019235, B = 753770891079442, arrivals 186/186. -/
theorem cell28_arrivals :
    iter 186 753770891079442 = 1 ∧ iter 186 6783938019714977 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 753770891079442 ↔ P 6783938019714977 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 236085654224. -/
theorem cell28_meet : iter 37 753770891079442 = iter 37 6783938019714977 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2888: [0, 3, 4, 9, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3327058 ≠ iter k 29943521 ∧
    iter k 26622226 ≠ iter k 239600033 ∧
    iter k 53242642 ≠ iter k 479183777 ∧
    iter k 1703800594 ≠ iter k 15334205345 ∧
    iter k 13631516434 ≠ iter k 122683647905 ∧
    iter k 436202663698 ≠ iter k 3925823973281 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2888
