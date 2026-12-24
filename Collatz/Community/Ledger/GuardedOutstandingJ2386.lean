set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2386.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2386, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2386 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2386.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2386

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










/-- Cell 0 at j = 2386: u = 0 + 2386*2 = 4772, B = 2748754, arrivals 142/74. -/
theorem cell0_arrivals :
    iter 142 2748754 = 1 ∧ iter 74 24738785 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2748754 ↔ P 24738785 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 141, value 2. -/
theorem cell0_meet : iter 141 2748754 = iter 141 24738785 := by
  decide +kernel
/-- Cell 1 at j = 2386: u = 1 + 2386*4 = 9545, B = 5498002, arrivals 151/132. -/
theorem cell1_arrivals :
    iter 151 5498002 = 1 ∧ iter 132 49482017 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5498002 ↔ P 49482017 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5498002 ≠ iter k 49482017 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2386: u = 7 + 2386*8 = 19095, B = 10998802, arrivals 125/171. -/
theorem cell2_arrivals :
    iter 125 10998802 = 1 ∧ iter 171 98989217 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10998802 ↔ P 98989217 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 170, value 2. -/
theorem cell2_meet : iter 170 10998802 = iter 170 98989217 := by
  decide +kernel
/-- Cell 3 at j = 2386: u = 11 + 2386*16 = 38187, B = 21995794, arrivals 77/115. -/
theorem cell3_arrivals :
    iter 77 21995794 = 1 ∧ iter 115 197962145 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21995794 ↔ P 197962145 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 114, value 2. -/
theorem cell3_meet : iter 114 21995794 = iter 114 197962145 := by
  decide +kernel
/-- Cell 4 at j = 2386: u = 19 + 2386*32 = 76371, B = 43989778, arrivals 116/238. -/
theorem cell4_arrivals :
    iter 116 43989778 = 1 ∧ iter 238 395908001 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43989778 ↔ P 395908001 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 237, value 2. -/
theorem cell4_meet : iter 237 43989778 = iter 237 395908001 := by
  decide +kernel
/-- Cell 5 at j = 2386: u = 3 + 2386*64 = 152707, B = 87959314, arrivals 144/147. -/
theorem cell5_arrivals :
    iter 144 87959314 = 1 ∧ iter 147 791633825 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87959314 ↔ P 791633825 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 87959314 ≠ iter k 791633825 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2386: u = 99 + 2386*128 = 305507, B = 175972114, arrivals 175/80. -/
theorem cell6_arrivals :
    iter 175 175972114 = 1 ∧ iter 80 1583749025 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175972114 ↔ P 1583749025 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 175972114 ≠ iter k 1583749025 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2386: u = 35 + 2386*256 = 610851, B = 351850258, arrivals 130/119. -/
theorem cell7_arrivals :
    iter 130 351850258 = 1 ∧ iter 119 3166652321 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 351850258 ↔ P 3166652321 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 351850258 ≠ iter k 3166652321 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2386: u = 419 + 2386*512 = 1222051, B = 703901458, arrivals 223/223. -/
theorem cell8_arrivals :
    iter 223 703901458 = 1 ∧ iter 223 6335113121 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 703901458 ↔ P 6335113121 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 118917497. -/
theorem cell8_meet : iter 20 703901458 = iter 20 6335113121 := by
  decide +kernel
/-- Cell 9 at j = 2386: u = 675 + 2386*1024 = 2443939, B = 1407708946, arrivals 205/205. -/
theorem cell9_arrivals :
    iter 205 1407708946 = 1 ∧ iter 205 12669380513 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1407708946 ↔ P 12669380513 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 100329941. -/
theorem cell9_meet : iter 26 1407708946 = iter 26 12669380513 := by
  decide +kernel
/-- Cell 10 at j = 2386: u = 163 + 2386*2048 = 4886691, B = 2814734098, arrivals 122/179. -/
theorem cell10_arrivals :
    iter 122 2814734098 = 1 ∧ iter 179 25332606881 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2814734098 ↔ P 25332606881 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2814734098 ≠ iter k 25332606881 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2386: u = 1187 + 2386*4096 = 9774243, B = 5629964050, arrivals 142/142. -/
theorem cell11_arrivals :
    iter 142 5629964050 = 1 ∧ iter 142 50669676449 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5629964050 ↔ P 50669676449 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 108, value 245144. -/
theorem cell11_meet : iter 108 5629964050 = iter 108 50669676449 := by
  decide +kernel
/-- Cell 12 at j = 2386: u = 7331 + 2386*8192 = 19553443, B = 11262783250, arrivals 151/246. -/
theorem cell12_arrivals :
    iter 151 11262783250 = 1 ∧ iter 246 101365049249 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11262783250 ↔ P 101365049249 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11262783250 ≠ iter k 101365049249 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2386: u = 3235 + 2386*16384 = 39095459, B = 22518984466, arrivals 228/155. -/
theorem cell13_arrivals :
    iter 228 22518984466 = 1 ∧ iter 155 202670860193 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22518984466 ↔ P 202670860193 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22518984466 ≠ iter k 202670860193 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2386: u = 11427 + 2386*32768 = 78195875, B = 45040824082, arrivals 156/110. -/
theorem cell14_arrivals :
    iter 156 45040824082 = 1 ∧ iter 110 405367416737 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45040824082 ↔ P 405367416737 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 155, value 2. -/
theorem cell14_meet : iter 155 45040824082 = iter 155 405367416737 := by
  decide +kernel
/-- Cell 16 at j = 2386: u = 27811 + 2386*131072 = 312765603, B = 180152987410, arrivals 139/139. -/
theorem cell16_arrivals :
    iter 139 180152987410 = 1 ∧ iter 139 1621376886689 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180152987410 ↔ P 1621376886689 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 60, value 10724033. -/
theorem cell16_meet : iter 60 180152987410 = iter 60 1621376886689 := by
  decide +kernel
/-- Cell 17 at j = 2386: u = 224419 + 2386*262144 = 625700003, B = 360403201810, arrivals 129/240. -/
theorem cell17_arrivals :
    iter 129 360403201810 = 1 ∧ iter 240 3243628816289 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 360403201810 ↔ P 3243628816289 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 360403201810 ≠ iter k 3243628816289 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2386: u = 93347 + 2386*524288 = 1251044515, B = 720601640722, arrivals 206/157. -/
theorem cell18_arrivals :
    iter 206 720601640722 = 1 ∧ iter 157 6485414766497 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 720601640722 ↔ P 6485414766497 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 720601640722 ≠ iter k 6485414766497 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2386: u = 409824419 + 2386*452984832 = 1081231633571, B = 622789420936978, arrivals 238/238. -/
theorem cell28_arrivals :
    iter 238 622789420936978 = 1 ∧ iter 238 5605104788432801 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 622789420936978 ↔ P 5605104788432801 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 92, value 41285315. -/
theorem cell28_meet : iter 92 622789420936978 = iter 92 5605104788432801 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2386: [1, 5, 6, 7, 10, 12, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5498002 ≠ iter k 49482017 ∧
    iter k 87959314 ≠ iter k 791633825 ∧
    iter k 175972114 ≠ iter k 1583749025 ∧
    iter k 351850258 ≠ iter k 3166652321 ∧
    iter k 2814734098 ≠ iter k 25332606881 ∧
    iter k 11262783250 ≠ iter k 101365049249 ∧
    iter k 22518984466 ≠ iter k 202670860193 ∧
    iter k 360403201810 ≠ iter k 3243628816289 ∧
    iter k 720601640722 ≠ iter k 6485414766497 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2386
