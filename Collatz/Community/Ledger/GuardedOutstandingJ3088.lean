set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3088.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3088, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3088 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3088.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3088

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










/-- Cell 0 at j = 3088: u = 0 + 3088*2 = 6176, B = 3557458, arrivals 106/136. -/
theorem cell0_arrivals :
    iter 106 3557458 = 1 ∧ iter 136 32017121 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3557458 ↔ P 32017121 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 135, value 2. -/
theorem cell0_meet : iter 135 3557458 = iter 135 32017121 := by
  decide +kernel
/-- Cell 1 at j = 3088: u = 1 + 3088*4 = 12353, B = 7115410, arrivals 107/107. -/
theorem cell1_arrivals :
    iter 107 7115410 = 1 ∧ iter 107 64038689 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7115410 ↔ P 64038689 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 22, value 300521. -/
theorem cell1_meet : iter 22 7115410 = iter 22 64038689 := by
  decide +kernel
/-- Cell 2 at j = 3088: u = 7 + 3088*8 = 24711, B = 14233618, arrivals 173/200. -/
theorem cell2_arrivals :
    iter 173 14233618 = 1 ∧ iter 200 128102561 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14233618 ↔ P 128102561 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14233618 ≠ iter k 128102561 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3088: u = 11 + 3088*16 = 49419, B = 28465426, arrivals 185/71. -/
theorem cell3_arrivals :
    iter 185 28465426 = 1 ∧ iter 71 256188833 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28465426 ↔ P 256188833 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 184, value 2. -/
theorem cell3_meet : iter 184 28465426 = iter 184 256188833 := by
  decide +kernel
/-- Cell 4 at j = 3088: u = 19 + 3088*32 = 98835, B = 56929042, arrivals 72/118. -/
theorem cell4_arrivals :
    iter 72 56929042 = 1 ∧ iter 118 512361377 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56929042 ↔ P 512361377 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 117, value 2. -/
theorem cell4_meet : iter 117 56929042 = iter 117 512361377 := by
  decide +kernel
/-- Cell 5 at j = 3088: u = 3 + 3088*64 = 197635, B = 113837842, arrivals 73/141. -/
theorem cell5_arrivals :
    iter 73 113837842 = 1 ∧ iter 141 1024540577 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113837842 ↔ P 1024540577 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 140, value 2. -/
theorem cell5_meet : iter 140 113837842 = iter 140 1024540577 := by
  decide +kernel
/-- Cell 6 at j = 3088: u = 99 + 3088*128 = 395363, B = 227729170, arrivals 120/196. -/
theorem cell6_arrivals :
    iter 120 227729170 = 1 ∧ iter 196 2049562529 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227729170 ↔ P 2049562529 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 195, value 2. -/
theorem cell6_meet : iter 195 227729170 = iter 195 2049562529 := by
  decide +kernel
/-- Cell 7 at j = 3088: u = 35 + 3088*256 = 790563, B = 455364370, arrivals 143/143. -/
theorem cell7_arrivals :
    iter 143 455364370 = 1 ∧ iter 143 4098279329 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 455364370 ↔ P 4098279329 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 45587855. -/
theorem cell7_meet : iter 16 455364370 = iter 16 4098279329 := by
  decide +kernel
/-- Cell 8 at j = 3088: u = 419 + 3088*512 = 1581475, B = 910929682, arrivals 179/179. -/
theorem cell8_arrivals :
    iter 179 910929682 = 1 ∧ iter 179 8198367137 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 910929682 ↔ P 8198367137 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 68396870. -/
theorem cell8_meet : iter 18 910929682 = iter 18 8198367137 := by
  decide +kernel
/-- Cell 9 at j = 3088: u = 675 + 3088*1024 = 3162787, B = 1821765394, arrivals 207/207. -/
theorem cell9_arrivals :
    iter 207 1821765394 = 1 ∧ iter 207 16395888545 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1821765394 ↔ P 16395888545 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 47, value 10967663. -/
theorem cell9_meet : iter 47 1821765394 = iter 47 16395888545 := by
  decide +kernel
/-- Cell 10 at j = 3088: u = 163 + 3088*2048 = 6324387, B = 3642846994, arrivals 208/219. -/
theorem cell10_arrivals :
    iter 208 3642846994 = 1 ∧ iter 219 32785622945 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3642846994 ↔ P 32785622945 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3642846994 ≠ iter k 32785622945 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3088: u = 1187 + 3088*4096 = 12649635, B = 7286189842, arrivals 125/109. -/
theorem cell11_arrivals :
    iter 125 7286189842 = 1 ∧ iter 109 65575708577 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7286189842 ↔ P 65575708577 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 124, value 2. -/
theorem cell11_meet : iter 124 7286189842 = iter 124 65575708577 := by
  decide +kernel
/-- Cell 12 at j = 3088: u = 7331 + 3088*8192 = 25304227, B = 14575234834, arrivals 183/183. -/
theorem cell12_arrivals :
    iter 183 14575234834 = 1 ∧ iter 183 131177113505 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14575234834 ↔ P 131177113505 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 68, value 30503. -/
theorem cell12_meet : iter 68 14575234834 = iter 68 131177113505 := by
  decide +kernel
/-- Cell 13 at j = 3088: u = 3235 + 3088*16384 = 50597027, B = 29143887634, arrivals 184/149. -/
theorem cell13_arrivals :
    iter 184 29143887634 = 1 ∧ iter 149 262294988705 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29143887634 ↔ P 262294988705 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29143887634 ≠ iter k 262294988705 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3088: u = 11427 + 3088*32768 = 101199011, B = 58290630418, arrivals 166/120. -/
theorem cell14_arrivals :
    iter 166 58290630418 = 1 ∧ iter 120 524615673761 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58290630418 ↔ P 524615673761 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 165, value 2. -/
theorem cell14_meet : iter 165 58290630418 = iter 165 524615673761 := by
  decide +kernel
/-- Cell 16 at j = 3088: u = 27811 + 3088*131072 = 404778147, B = 233152212754, arrivals 130/206. -/
theorem cell16_arrivals :
    iter 130 233152212754 = 1 ∧ iter 206 2098369914785 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233152212754 ↔ P 2098369914785 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 205, value 2. -/
theorem cell16_meet : iter 205 233152212754 = iter 205 2098369914785 := by
  decide +kernel
/-- Cell 17 at j = 3088: u = 224419 + 3088*262144 = 809725091, B = 466401652498, arrivals 134/183. -/
theorem cell17_arrivals :
    iter 134 466401652498 = 1 ∧ iter 183 4197614872481 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 466401652498 ↔ P 4197614872481 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 466401652498 ≠ iter k 4197614872481 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3088: u = 93347 + 3088*524288 = 1619094691, B = 932598542098, arrivals 116/116. -/
theorem cell18_arrivals :
    iter 116 932598542098 = 1 ∧ iter 116 8393386878881 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 932598542098 ↔ P 8393386878881 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 60, value 228458. -/
theorem cell18_meet : iter 60 932598542098 = iter 60 8393386878881 := by
  decide +kernel
/-- Cell 28 at j = 3088: u = 409824419 + 3088*452984832 = 1399226985635, B = 805954743725842, arrivals 159/159. -/
theorem cell28_arrivals :
    iter 159 805954743725842 = 1 ∧ iter 159 7253592693532577 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 805954743725842 ↔ P 7253592693532577 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 638963326388. -/
theorem cell28_meet : iter 42 805954743725842 = iter 42 7253592693532577 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3088: [2, 10, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14233618 ≠ iter k 128102561 ∧
    iter k 3642846994 ≠ iter k 32785622945 ∧
    iter k 29143887634 ≠ iter k 262294988705 ∧
    iter k 466401652498 ≠ iter k 4197614872481 :=
  ⟨cell2_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3088
