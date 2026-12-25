set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1868.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1868, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1868 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1868.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1868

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










/-- Cell 0 at j = 1868: u = 0 + 1868*2 = 3736, B = 2152018, arrivals 80/278. -/
theorem cell0_arrivals :
    iter 80 2152018 = 1 ∧ iter 278 19368161 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2152018 ↔ P 19368161 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 277, value 2. -/
theorem cell0_meet : iter 277 2152018 = iter 277 19368161 := by
  decide +kernel
/-- Cell 1 at j = 1868: u = 1 + 1868*4 = 7473, B = 4304530, arrivals 157/81. -/
theorem cell1_arrivals :
    iter 157 4304530 = 1 ∧ iter 81 38740769 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4304530 ↔ P 38740769 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 156, value 2. -/
theorem cell1_meet : iter 156 4304530 = iter 156 38740769 := by
  decide +kernel
/-- Cell 2 at j = 1868: u = 7 + 1868*8 = 14951, B = 8611858, arrivals 139/166. -/
theorem cell2_arrivals :
    iter 139 8611858 = 1 ∧ iter 166 77506721 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8611858 ↔ P 77506721 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8611858 ≠ iter k 77506721 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1868: u = 11 + 1868*16 = 29899, B = 17221906, arrivals 197/86. -/
theorem cell3_arrivals :
    iter 197 17221906 = 1 ∧ iter 86 154997153 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17221906 ↔ P 154997153 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17221906 ≠ iter k 154997153 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1868: u = 19 + 1868*32 = 59795, B = 34442002, arrivals 114/122. -/
theorem cell4_arrivals :
    iter 114 34442002 = 1 ∧ iter 122 309978017 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34442002 ↔ P 309978017 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 121, value 2. -/
theorem cell4_meet : iter 121 34442002 = iter 121 309978017 := by
  decide +kernel
/-- Cell 5 at j = 1868: u = 3 + 1868*64 = 119555, B = 68863762, arrivals 123/123. -/
theorem cell5_arrivals :
    iter 123 68863762 = 1 ∧ iter 123 619773857 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68863762 ↔ P 619773857 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 96, value 209. -/
theorem cell5_meet : iter 96 68863762 = iter 96 619773857 := by
  decide +kernel
/-- Cell 6 at j = 1868: u = 99 + 1868*128 = 239203, B = 137781010, arrivals 265/162. -/
theorem cell6_arrivals :
    iter 265 137781010 = 1 ∧ iter 162 1240029089 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137781010 ↔ P 1240029089 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 137781010 ≠ iter k 1240029089 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1868: u = 35 + 1868*256 = 478243, B = 275468050, arrivals 182/182. -/
theorem cell7_arrivals :
    iter 182 275468050 = 1 ∧ iter 182 2479212449 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275468050 ↔ P 2479212449 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 27577910. -/
theorem cell7_meet : iter 16 275468050 = iter 16 2479212449 := by
  decide +kernel
/-- Cell 8 at j = 1868: u = 419 + 1868*512 = 956835, B = 551137042, arrivals 91/164. -/
theorem cell8_arrivals :
    iter 91 551137042 = 1 ∧ iter 164 4960233377 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 551137042 ↔ P 4960233377 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 551137042 ≠ iter k 4960233377 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1868: u = 675 + 1868*1024 = 1913507, B = 1102180114, arrivals 92/65. -/
theorem cell9_arrivals :
    iter 92 1102180114 = 1 ∧ iter 65 9919621025 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1102180114 ↔ P 9919621025 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1102180114 ≠ iter k 9919621025 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1868: u = 163 + 1868*2048 = 3825827, B = 2203676434, arrivals 66/288. -/
theorem cell10_arrivals :
    iter 66 2203676434 = 1 ∧ iter 288 19833087905 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2203676434 ↔ P 19833087905 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 287, value 2. -/
theorem cell10_meet : iter 287 2203676434 = iter 287 19833087905 := by
  decide +kernel
/-- Cell 11 at j = 1868: u = 1187 + 1868*4096 = 7652515, B = 4407848722, arrivals 94/67. -/
theorem cell11_arrivals :
    iter 94 4407848722 = 1 ∧ iter 67 39670638497 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4407848722 ↔ P 39670638497 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4407848722 ≠ iter k 39670638497 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1868: u = 7331 + 1868*8192 = 15309987, B = 8818552594, arrivals 206/233. -/
theorem cell12_arrivals :
    iter 206 8818552594 = 1 ∧ iter 233 79366973345 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8818552594 ↔ P 79366973345 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8818552594 ≠ iter k 79366973345 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1868: u = 3235 + 1868*16384 = 30608547, B = 17630523154, arrivals 291/234. -/
theorem cell13_arrivals :
    iter 291 17630523154 = 1 ∧ iter 234 158674708385 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17630523154 ↔ P 158674708385 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17630523154 ≠ iter k 158674708385 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1868: u = 11427 + 1868*32768 = 61222051, B = 35263901458, arrivals 235/254. -/
theorem cell14_arrivals :
    iter 235 35263901458 = 1 ∧ iter 254 317375113121 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35263901458 ↔ P 317375113121 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 35263901458 ≠ iter k 317375113121 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1868: u = 27811 + 1868*131072 = 244870307, B = 141045296914, arrivals 237/237. -/
theorem cell16_arrivals :
    iter 237 141045296914 = 1 ∧ iter 237 1269407672225 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141045296914 ↔ P 1269407672225 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 53, value 39803519. -/
theorem cell16_meet : iter 53 141045296914 = iter 53 1269407672225 := by
  decide +kernel
/-- Cell 17 at j = 1868: u = 224419 + 1868*262144 = 489909411, B = 282187820818, arrivals 211/238. -/
theorem cell17_arrivals :
    iter 211 282187820818 = 1 ∧ iter 238 2539690387361 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282187820818 ↔ P 2539690387361 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 282187820818 ≠ iter k 2539690387361 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1868: u = 93347 + 1868*524288 = 979463331, B = 564170878738, arrivals 166/239. -/
theorem cell18_arrivals :
    iter 166 564170878738 = 1 ∧ iter 239 5077537908641 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 564170878738 ↔ P 5077537908641 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 564170878738 ≠ iter k 5077537908641 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1868: u = 409824419 + 1868*452984832 = 846585490595, B = 487633242582802, arrivals 301/282. -/
theorem cell28_arrivals :
    iter 301 487633242582802 = 1 ∧ iter 282 4388699183245217 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 487633242582802 ↔ P 4388699183245217 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 487633242582802 ≠ iter k 4388699183245217 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 12 opposite-parity cells at j = 1868: [2, 3, 6, 8, 9, 11, 12, 13, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8611858 ≠ iter k 77506721 ∧
    iter k 17221906 ≠ iter k 154997153 ∧
    iter k 137781010 ≠ iter k 1240029089 ∧
    iter k 551137042 ≠ iter k 4960233377 ∧
    iter k 1102180114 ≠ iter k 9919621025 ∧
    iter k 4407848722 ≠ iter k 39670638497 ∧
    iter k 8818552594 ≠ iter k 79366973345 ∧
    iter k 17630523154 ≠ iter k 158674708385 ∧
    iter k 35263901458 ≠ iter k 317375113121 ∧
    iter k 282187820818 ≠ iter k 2539690387361 ∧
    iter k 564170878738 ≠ iter k 5077537908641 ∧
    iter k 487633242582802 ≠ iter k 4388699183245217 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1868
