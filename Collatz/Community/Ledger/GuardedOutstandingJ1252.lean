set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1252.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1252, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1252 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1252.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1252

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










/-- Cell 0 at j = 1252: u = 0 + 1252*2 = 2504, B = 1442386, arrivals 119/100. -/
theorem cell0_arrivals :
    iter 119 1442386 = 1 ∧ iter 100 12981473 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1442386 ↔ P 12981473 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1442386 ≠ iter k 12981473 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1252: u = 1 + 1252*4 = 5009, B = 2885266, arrivals 82/269. -/
theorem cell1_arrivals :
    iter 82 2885266 = 1 ∧ iter 269 25967393 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2885266 ↔ P 25967393 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2885266 ≠ iter k 25967393 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1252: u = 7 + 1252*8 = 10023, B = 5773330, arrivals 140/121. -/
theorem cell2_arrivals :
    iter 140 5773330 = 1 ∧ iter 121 51959969 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5773330 ↔ P 51959969 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5773330 ≠ iter k 51959969 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1252: u = 11 + 1252*16 = 20043, B = 11544850, arrivals 160/122. -/
theorem cell3_arrivals :
    iter 160 11544850 = 1 ∧ iter 122 103903649 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11544850 ↔ P 103903649 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 159, value 2. -/
theorem cell3_meet : iter 159 11544850 = iter 159 103903649 := by
  decide +kernel
/-- Cell 4 at j = 1252: u = 19 + 1252*32 = 40083, B = 23087890, arrivals 88/88. -/
theorem cell4_arrivals :
    iter 88 23087890 = 1 ∧ iter 88 207791009 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23087890 ↔ P 207791009 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 19, value 866774. -/
theorem cell4_meet : iter 19 23087890 = iter 19 207791009 := by
  decide +kernel
/-- Cell 5 at j = 1252: u = 3 + 1252*64 = 80131, B = 46155538, arrivals 154/105. -/
theorem cell5_arrivals :
    iter 154 46155538 = 1 ∧ iter 105 415399841 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46155538 ↔ P 415399841 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 46155538 ≠ iter k 415399841 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1252: u = 99 + 1252*128 = 160355, B = 92364562, arrivals 255/144. -/
theorem cell6_arrivals :
    iter 255 92364562 = 1 ∧ iter 144 831281057 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92364562 ↔ P 831281057 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 92364562 ≠ iter k 831281057 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1252: u = 35 + 1252*256 = 320547, B = 184635154, arrivals 72/72. -/
theorem cell7_arrivals :
    iter 72 184635154 = 1 ∧ iter 72 1661716385 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184635154 ↔ P 1661716385 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 18484364. -/
theorem cell7_meet : iter 16 184635154 = iter 16 1661716385 := by
  decide +kernel
/-- Cell 8 at j = 1252: u = 419 + 1252*512 = 641443, B = 369471250, arrivals 157/157. -/
theorem cell8_arrivals :
    iter 157 369471250 = 1 ∧ iter 157 3325241249 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 369471250 ↔ P 3325241249 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 30, value 14812247. -/
theorem cell8_meet : iter 30 369471250 = iter 30 3325241249 := by
  decide +kernel
/-- Cell 9 at j = 1252: u = 675 + 1252*1024 = 1282723, B = 738848530, arrivals 128/128. -/
theorem cell9_arrivals :
    iter 128 738848530 = 1 ∧ iter 128 6649636769 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 738848530 ↔ P 6649636769 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 94, value 8930. -/
theorem cell9_meet : iter 94 738848530 = iter 94 6649636769 := by
  decide +kernel
/-- Cell 10 at j = 1252: u = 163 + 1252*2048 = 2564259, B = 1477013266, arrivals 167/167. -/
theorem cell10_arrivals :
    iter 167 1477013266 = 1 ∧ iter 167 13293119393 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1477013266 ↔ P 13293119393 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 84, value 929. -/
theorem cell10_meet : iter 84 1477013266 = iter 84 13293119393 := by
  decide +kernel
/-- Cell 11 at j = 1252: u = 1187 + 1252*4096 = 5129379, B = 2954522386, arrivals 149/130. -/
theorem cell11_arrivals :
    iter 149 2954522386 = 1 ∧ iter 130 26590701473 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2954522386 ↔ P 26590701473 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2954522386 ≠ iter k 26590701473 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1252: u = 7331 + 1252*8192 = 10263715, B = 5911899922, arrivals 169/131. -/
theorem cell12_arrivals :
    iter 169 5911899922 = 1 ∧ iter 131 53207099297 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5911899922 ↔ P 53207099297 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 168, value 2. -/
theorem cell12_meet : iter 168 5911899922 = iter 168 53207099297 := by
  decide +kernel
/-- Cell 13 at j = 1252: u = 3235 + 1252*16384 = 20516003, B = 11817217810, arrivals 170/132. -/
theorem cell13_arrivals :
    iter 170 11817217810 = 1 ∧ iter 132 106354960289 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11817217810 ↔ P 106354960289 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 169, value 2. -/
theorem cell13_meet : iter 169 11817217810 = iter 169 106354960289 := by
  decide +kernel
/-- Cell 14 at j = 1252: u = 11427 + 1252*32768 = 41036963, B = 23637290770, arrivals 152/171. -/
theorem cell14_arrivals :
    iter 152 23637290770 = 1 ∧ iter 171 212735616929 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23637290770 ↔ P 212735616929 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 23637290770 ≠ iter k 212735616929 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1252: u = 27811 + 1252*131072 = 164129955, B = 94538854162, arrivals 173/149. -/
theorem cell16_arrivals :
    iter 173 94538854162 = 1 ∧ iter 149 850849687457 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94538854162 ↔ P 850849687457 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 172, value 2. -/
theorem cell16_meet : iter 172 94538854162 = iter 172 850849687457 := by
  decide +kernel
/-- Cell 17 at j = 1252: u = 224419 + 1252*262144 = 328428707, B = 189174935314, arrivals 239/136. -/
theorem cell17_arrivals :
    iter 239 189174935314 = 1 ∧ iter 136 1702574417825 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189174935314 ↔ P 1702574417825 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 189174935314 ≠ iter k 1702574417825 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1252: u = 93347 + 1252*524288 = 656501923, B = 378145107730, arrivals 151/167. -/
theorem cell18_arrivals :
    iter 151 378145107730 = 1 ∧ iter 167 3403305969569 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 378145107730 ↔ P 3403305969569 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 166, value 2. -/
theorem cell18_meet : iter 166 378145107730 = iter 166 3403305969569 := by
  decide +kernel
/-- Cell 28 at j = 1252: u = 409824419 + 1252*452984832 = 567546834083, B = 326906976431890, arrivals 329/245. -/
theorem cell28_arrivals :
    iter 329 326906976431890 = 1 ∧ iter 245 2942162787887009 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 326906976431890 ↔ P 2942162787887009 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 328, value 2. -/
theorem cell28_meet : iter 328 326906976431890 = iter 328 2942162787887009 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1252: [0, 1, 2, 5, 6, 11, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1442386 ≠ iter k 12981473 ∧
    iter k 2885266 ≠ iter k 25967393 ∧
    iter k 5773330 ≠ iter k 51959969 ∧
    iter k 46155538 ≠ iter k 415399841 ∧
    iter k 92364562 ≠ iter k 831281057 ∧
    iter k 2954522386 ≠ iter k 26590701473 ∧
    iter k 23637290770 ≠ iter k 212735616929 ∧
    iter k 189174935314 ≠ iter k 1702574417825 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1252
