set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2338.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2338, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2338 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2338.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2338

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










/-- Cell 0 at j = 2338: u = 0 + 2338*2 = 4676, B = 2693458, arrivals 93/93. -/
theorem cell0_arrivals :
    iter 93 2693458 = 1 ∧ iter 93 24241121 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2693458 ↔ P 24241121 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 42, value 57656. -/
theorem cell0_meet : iter 42 2693458 = iter 42 24241121 := by
  decide +kernel
/-- Cell 1 at j = 2338: u = 1 + 2338*4 = 9353, B = 5387410, arrivals 151/151. -/
theorem cell1_arrivals :
    iter 151 5387410 = 1 ∧ iter 151 48486689 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5387410 ↔ P 48486689 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 41, value 8543. -/
theorem cell1_meet : iter 41 5387410 = iter 41 48486689 := by
  decide +kernel
/-- Cell 2 at j = 2338: u = 7 + 2338*8 = 18711, B = 10777618, arrivals 63/95. -/
theorem cell2_arrivals :
    iter 63 10777618 = 1 ∧ iter 95 96998561 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10777618 ↔ P 96998561 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 94, value 2. -/
theorem cell2_meet : iter 94 10777618 = iter 94 96998561 := by
  decide +kernel
/-- Cell 3 at j = 2338: u = 11 + 2338*16 = 37419, B = 21553426, arrivals 172/96. -/
theorem cell3_arrivals :
    iter 172 21553426 = 1 ∧ iter 96 193980833 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21553426 ↔ P 193980833 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 171, value 2. -/
theorem cell3_meet : iter 171 21553426 = iter 171 193980833 := by
  decide +kernel
/-- Cell 4 at j = 2338: u = 19 + 2338*32 = 74835, B = 43105042, arrivals 173/100. -/
theorem cell4_arrivals :
    iter 173 43105042 = 1 ∧ iter 100 387945377 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43105042 ↔ P 387945377 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 43105042 ≠ iter k 387945377 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2338: u = 3 + 2338*64 = 149635, B = 86189842, arrivals 98/98. -/
theorem cell5_arrivals :
    iter 98 86189842 = 1 ∧ iter 98 775708577 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86189842 ↔ P 775708577 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 7280480. -/
theorem cell5_meet : iter 21 86189842 = iter 21 775708577 := by
  decide +kernel
/-- Cell 6 at j = 2338: u = 99 + 2338*128 = 299363, B = 172433170, arrivals 99/221. -/
theorem cell6_arrivals :
    iter 99 172433170 = 1 ∧ iter 221 1551898529 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172433170 ↔ P 1551898529 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 220, value 2. -/
theorem cell6_meet : iter 220 172433170 = iter 220 1551898529 := by
  decide +kernel
/-- Cell 7 at j = 2338: u = 35 + 2338*256 = 598563, B = 344772370, arrivals 100/100. -/
theorem cell7_arrivals :
    iter 100 344772370 = 1 ∧ iter 100 3102951329 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 344772370 ↔ P 3102951329 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 60, value 6842. -/
theorem cell7_meet : iter 60 344772370 = iter 60 3102951329 := by
  decide +kernel
/-- Cell 8 at j = 2338: u = 419 + 2338*512 = 1197475, B = 689745682, arrivals 131/101. -/
theorem cell8_arrivals :
    iter 131 689745682 = 1 ∧ iter 101 6207711137 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 689745682 ↔ P 6207711137 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 130, value 2. -/
theorem cell8_meet : iter 130 689745682 = iter 130 6207711137 := by
  decide +kernel
/-- Cell 9 at j = 2338: u = 675 + 2338*1024 = 2394787, B = 1379397394, arrivals 178/178. -/
theorem cell9_arrivals :
    iter 178 1379397394 = 1 ∧ iter 178 12414576545 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1379397394 ↔ P 12414576545 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 91, value 14816. -/
theorem cell9_meet : iter 91 1379397394 = iter 91 12414576545 := by
  decide +kernel
/-- Cell 10 at j = 2338: u = 163 + 2338*2048 = 4788387, B = 2758110994, arrivals 160/106. -/
theorem cell10_arrivals :
    iter 160 2758110994 = 1 ∧ iter 106 24822998945 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2758110994 ↔ P 24822998945 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 159, value 2. -/
theorem cell10_meet : iter 159 2758110994 = iter 159 24822998945 := by
  decide +kernel
/-- Cell 11 at j = 2338: u = 1187 + 2338*4096 = 9577635, B = 5516717842, arrivals 104/104. -/
theorem cell11_arrivals :
    iter 104 5516717842 = 1 ∧ iter 104 49650460577 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5516717842 ↔ P 49650460577 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 57, value 291908. -/
theorem cell11_meet : iter 57 5516717842 = iter 57 49650460577 := by
  decide +kernel
/-- Cell 12 at j = 2338: u = 7331 + 2338*8192 = 19160227, B = 11036290834, arrivals 157/157. -/
theorem cell12_arrivals :
    iter 157 11036290834 = 1 ∧ iter 157 99326617505 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11036290834 ↔ P 99326617505 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 44, value 19686611. -/
theorem cell12_meet : iter 44 11036290834 = iter 44 99326617505 := by
  decide +kernel
/-- Cell 13 at j = 2338: u = 3235 + 2338*16384 = 38309027, B = 22065999634, arrivals 136/136. -/
theorem cell13_arrivals :
    iter 136 22065999634 = 1 ∧ iter 136 198593996705 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22065999634 ↔ P 198593996705 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 91, value 236972. -/
theorem cell13_meet : iter 91 22065999634 = iter 91 198593996705 := by
  decide +kernel
/-- Cell 14 at j = 2338: u = 11427 + 2338*32768 = 76623011, B = 44134854418, arrivals 229/229. -/
theorem cell14_arrivals :
    iter 229 44134854418 = 1 ∧ iter 229 397213689761 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44134854418 ↔ P 397213689761 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 101, value 337427. -/
theorem cell14_meet : iter 101 44134854418 = iter 101 397213689761 := by
  decide +kernel
/-- Cell 16 at j = 2338: u = 27811 + 2338*131072 = 306474147, B = 176529108754, arrivals 185/185. -/
theorem cell16_arrivals :
    iter 185 176529108754 = 1 ∧ iter 185 1588761978785 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176529108754 ↔ P 1588761978785 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 589759967. -/
theorem cell16_meet : iter 32 176529108754 = iter 32 1588761978785 := by
  decide +kernel
/-- Cell 17 at j = 2338: u = 224419 + 2338*262144 = 613117091, B = 353155444498, arrivals 159/246. -/
theorem cell17_arrivals :
    iter 159 353155444498 = 1 ∧ iter 246 3178399000481 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 353155444498 ↔ P 3178399000481 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 353155444498 ≠ iter k 3178399000481 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2338: u = 93347 + 2338*524288 = 1225878691, B = 706106126098, arrivals 195/225. -/
theorem cell18_arrivals :
    iter 195 706106126098 = 1 ∧ iter 225 6354955134881 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 706106126098 ↔ P 6354955134881 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 224, value 2. -/
theorem cell18_meet : iter 224 706106126098 = iter 224 6354955134881 := by
  decide +kernel
/-- Cell 28 at j = 2338: u = 409824419 + 2338*452984832 = 1059488361635, B = 610265296301842, arrivals 230/230. -/
theorem cell28_arrivals :
    iter 230 610265296301842 = 1 ∧ iter 230 5492387666716577 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 610265296301842 ↔ P 5492387666716577 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 45, value 60477518549. -/
theorem cell28_meet : iter 45 610265296301842 = iter 45 5492387666716577 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 2338: [4, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 43105042 ≠ iter k 387945377 ∧
    iter k 353155444498 ≠ iter k 3178399000481 :=
  ⟨cell4_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2338
