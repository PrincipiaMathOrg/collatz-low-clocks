set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1860.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1860, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1860 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1860.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1860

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










/-- Cell 0 at j = 1860: u = 0 + 1860*2 = 3720, B = 2142802, arrivals 67/67. -/
theorem cell0_arrivals :
    iter 67 2142802 = 1 ∧ iter 67 19285217 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2142802 ↔ P 19285217 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 34, value 48323. -/
theorem cell0_meet : iter 34 2142802 = iter 34 19285217 := by
  decide +kernel
/-- Cell 1 at j = 1860: u = 1 + 1860*4 = 7441, B = 4286098, arrivals 100/100. -/
theorem cell1_arrivals :
    iter 100 4286098 = 1 ∧ iter 100 38574881 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4286098 ↔ P 38574881 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 30, value 6365. -/
theorem cell1_meet : iter 30 4286098 = iter 30 38574881 := by
  decide +kernel
/-- Cell 2 at j = 1860: u = 7 + 1860*8 = 14887, B = 8574994, arrivals 69/101. -/
theorem cell2_arrivals :
    iter 69 8574994 = 1 ∧ iter 101 77174945 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8574994 ↔ P 77174945 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 100, value 2. -/
theorem cell2_meet : iter 100 8574994 = iter 100 77174945 := by
  decide +kernel
/-- Cell 3 at j = 1860: u = 11 + 1860*16 = 29771, B = 17148178, arrivals 151/151. -/
theorem cell3_arrivals :
    iter 151 17148178 = 1 ∧ iter 151 154333601 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17148178 ↔ P 154333601 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 63, value 31007. -/
theorem cell3_meet : iter 63 17148178 = iter 63 154333601 := by
  decide +kernel
/-- Cell 4 at j = 1860: u = 19 + 1860*32 = 59539, B = 34294546, arrivals 179/152. -/
theorem cell4_arrivals :
    iter 179 34294546 = 1 ∧ iter 152 308650913 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34294546 ↔ P 308650913 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 34294546 ≠ iter k 308650913 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1860: u = 3 + 1860*64 = 119043, B = 68568850, arrivals 199/72. -/
theorem cell5_arrivals :
    iter 199 68568850 = 1 ∧ iter 72 617119649 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68568850 ↔ P 617119649 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 68568850 ≠ iter k 617119649 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1860: u = 99 + 1860*128 = 238179, B = 137191186, arrivals 89/89. -/
theorem cell6_arrivals :
    iter 89 137191186 = 1 ∧ iter 89 1234720673 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137191186 ↔ P 1234720673 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 6518576. -/
theorem cell6_meet : iter 25 137191186 = iter 25 1234720673 := by
  decide +kernel
/-- Cell 7 at j = 1860: u = 35 + 1860*256 = 476195, B = 274288402, arrivals 106/106. -/
theorem cell7_arrivals :
    iter 106 274288402 = 1 ∧ iter 106 2468595617 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274288402 ↔ P 2468595617 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 27459812. -/
theorem cell7_meet : iter 16 274288402 = iter 16 2468595617 := by
  decide +kernel
/-- Cell 8 at j = 1860: u = 419 + 1860*512 = 952739, B = 548777746, arrivals 107/145. -/
theorem cell8_arrivals :
    iter 107 548777746 = 1 ∧ iter 145 4938999713 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 548777746 ↔ P 4938999713 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 144, value 2. -/
theorem cell8_meet : iter 144 548777746 = iter 144 4938999713 := by
  decide +kernel
/-- Cell 9 at j = 1860: u = 675 + 1860*1024 = 1905315, B = 1097461522, arrivals 130/184. -/
theorem cell9_arrivals :
    iter 130 1097461522 = 1 ∧ iter 184 9877153697 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1097461522 ↔ P 9877153697 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 183, value 2. -/
theorem cell9_meet : iter 183 1097461522 = iter 183 9877153697 := by
  decide +kernel
/-- Cell 10 at j = 1860: u = 163 + 1860*2048 = 3809443, B = 2194239250, arrivals 109/204. -/
theorem cell10_arrivals :
    iter 109 2194239250 = 1 ∧ iter 204 19748153249 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2194239250 ↔ P 19748153249 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2194239250 ≠ iter k 19748153249 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1860: u = 1187 + 1860*4096 = 7619747, B = 4388974354, arrivals 110/110. -/
theorem cell11_arrivals :
    iter 110 4388974354 = 1 ∧ iter 110 39500769185 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4388974354 ↔ P 39500769185 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 104270024. -/
theorem cell11_meet : iter 26 4388974354 = iter 26 39500769185 := by
  decide +kernel
/-- Cell 12 at j = 1860: u = 7331 + 1860*8192 = 15244451, B = 8780803858, arrivals 79/168. -/
theorem cell12_arrivals :
    iter 79 8780803858 = 1 ∧ iter 168 79027234721 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8780803858 ↔ P 79027234721 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8780803858 ≠ iter k 79027234721 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1860: u = 3235 + 1860*16384 = 30477475, B = 17555025682, arrivals 150/169. -/
theorem cell13_arrivals :
    iter 150 17555025682 = 1 ∧ iter 169 157995231137 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17555025682 ↔ P 157995231137 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17555025682 ≠ iter k 157995231137 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1860: u = 11427 + 1860*32768 = 60959907, B = 35112906514, arrivals 189/151. -/
theorem cell14_arrivals :
    iter 189 35112906514 = 1 ∧ iter 151 316016158625 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35112906514 ↔ P 316016158625 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 188, value 2. -/
theorem cell14_meet : iter 188 35112906514 = iter 188 316016158625 := by
  decide +kernel
/-- Cell 16 at j = 1860: u = 27811 + 1860*131072 = 243821731, B = 140441317138, arrivals 183/183. -/
theorem cell16_arrivals :
    iter 183 140441317138 = 1 ∧ iter 183 1263971854241 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140441317138 ↔ P 1263971854241 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 128, value 12755. -/
theorem cell16_meet : iter 128 140441317138 = iter 128 1263971854241 := by
  decide +kernel
/-- Cell 17 at j = 1860: u = 224419 + 1860*262144 = 487812259, B = 280979861266, arrivals 154/238. -/
theorem cell17_arrivals :
    iter 154 280979861266 = 1 ∧ iter 238 2528818751393 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280979861266 ↔ P 2528818751393 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 237, value 2. -/
theorem cell17_meet : iter 237 280979861266 = iter 237 2528818751393 := by
  decide +kernel
/-- Cell 18 at j = 1860: u = 93347 + 1860*524288 = 975269027, B = 561754959634, arrivals 117/117. -/
theorem cell18_arrivals :
    iter 117 561754959634 = 1 ∧ iter 117 5055794636705 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 561754959634 ↔ P 5055794636705 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 95, value 173. -/
theorem cell18_meet : iter 95 561754959634 = iter 95 5055794636705 := by
  decide +kernel
/-- Cell 28 at j = 1860: u = 409824419 + 1860*452984832 = 842961611939, B = 485545888476946, arrivals 271/217. -/
theorem cell28_arrivals :
    iter 271 485545888476946 = 1 ∧ iter 217 4369912996292513 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 485545888476946 ↔ P 4369912996292513 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 270, value 2. -/
theorem cell28_meet : iter 270 485545888476946 = iter 270 4369912996292513 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1860: [4, 5, 10, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 34294546 ≠ iter k 308650913 ∧
    iter k 68568850 ≠ iter k 617119649 ∧
    iter k 2194239250 ≠ iter k 19748153249 ∧
    iter k 8780803858 ≠ iter k 79027234721 ∧
    iter k 17555025682 ≠ iter k 157995231137 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1860
