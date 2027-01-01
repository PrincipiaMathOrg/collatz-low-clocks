set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3168.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3168, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3168 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3168.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3168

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










/-- Cell 0 at j = 3168: u = 0 + 3168*2 = 6336, B = 3649618, arrivals 152/209. -/
theorem cell0_arrivals :
    iter 152 3649618 = 1 ∧ iter 209 32846561 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3649618 ↔ P 32846561 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3649618 ≠ iter k 32846561 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3168: u = 1 + 3168*4 = 12673, B = 7299730, arrivals 80/115. -/
theorem cell1_arrivals :
    iter 80 7299730 = 1 ∧ iter 115 65697569 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7299730 ↔ P 65697569 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7299730 ≠ iter k 65697569 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3168: u = 7 + 3168*8 = 25351, B = 14602258, arrivals 130/146. -/
theorem cell2_arrivals :
    iter 130 14602258 = 1 ∧ iter 146 131420321 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14602258 ↔ P 131420321 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 145, value 2. -/
theorem cell2_meet : iter 145 14602258 = iter 145 131420321 := by
  decide +kernel
/-- Cell 3 at j = 3168: u = 11 + 3168*16 = 50699, B = 29202706, arrivals 98/174. -/
theorem cell3_arrivals :
    iter 98 29202706 = 1 ∧ iter 174 262824353 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29202706 ↔ P 262824353 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 173, value 2. -/
theorem cell3_meet : iter 173 29202706 = iter 173 262824353 := by
  decide +kernel
/-- Cell 4 at j = 3168: u = 19 + 3168*32 = 101395, B = 58403602, arrivals 83/118. -/
theorem cell4_arrivals :
    iter 83 58403602 = 1 ∧ iter 118 525632417 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58403602 ↔ P 525632417 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 58403602 ≠ iter k 525632417 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3168: u = 3 + 3168*64 = 202755, B = 116786962, arrivals 157/157. -/
theorem cell5_arrivals :
    iter 157 116786962 = 1 ∧ iter 157 1051082657 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116786962 ↔ P 1051082657 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 19730054. -/
theorem cell5_meet : iter 20 116786962 = iter 20 1051082657 := by
  decide +kernel
/-- Cell 6 at j = 3168: u = 99 + 3168*128 = 405603, B = 233627410, arrivals 158/134. -/
theorem cell6_arrivals :
    iter 158 233627410 = 1 ∧ iter 134 2102646689 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233627410 ↔ P 2102646689 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 157, value 2. -/
theorem cell6_meet : iter 157 233627410 = iter 157 2102646689 := by
  decide +kernel
/-- Cell 7 at j = 3168: u = 35 + 3168*256 = 811043, B = 467160850, arrivals 159/159. -/
theorem cell7_arrivals :
    iter 159 467160850 = 1 ∧ iter 159 4204447649 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 467160850 ↔ P 4204447649 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 46768835. -/
theorem cell7_meet : iter 16 467160850 = iter 16 4204447649 := by
  decide +kernel
/-- Cell 8 at j = 3168: u = 419 + 3168*512 = 1622435, B = 934522642, arrivals 122/122. -/
theorem cell8_arrivals :
    iter 122 934522642 = 1 ∧ iter 122 8410703777 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 934522642 ↔ P 8410703777 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 70168340. -/
theorem cell8_meet : iter 18 934522642 = iter 18 8410703777 := by
  decide +kernel
/-- Cell 9 at j = 3168: u = 675 + 3168*1024 = 3244707, B = 1868951314, arrivals 88/88. -/
theorem cell9_arrivals :
    iter 88 1868951314 = 1 ∧ iter 88 16820561825 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1868951314 ↔ P 16820561825 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 42, value 493904. -/
theorem cell9_meet : iter 42 1868951314 = iter 42 16820561825 := by
  decide +kernel
/-- Cell 10 at j = 3168: u = 163 + 3168*2048 = 6488227, B = 3737218834, arrivals 138/219. -/
theorem cell10_arrivals :
    iter 138 3737218834 = 1 ∧ iter 219 33634969505 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3737218834 ↔ P 33634969505 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3737218834 ≠ iter k 33634969505 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3168: u = 1187 + 3168*4096 = 12977315, B = 7474933522, arrivals 125/125. -/
theorem cell11_arrivals :
    iter 125 7474933522 = 1 ∧ iter 125 67274401697 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7474933522 ↔ P 67274401697 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 38, value 3511793. -/
theorem cell11_meet : iter 38 7474933522 = iter 38 67274401697 := by
  decide +kernel
/-- Cell 12 at j = 3168: u = 7331 + 3168*8192 = 25959587, B = 14952722194, arrivals 140/156. -/
theorem cell12_arrivals :
    iter 140 14952722194 = 1 ∧ iter 156 134574499745 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14952722194 ↔ P 134574499745 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 155, value 2. -/
theorem cell12_meet : iter 155 14952722194 = iter 155 134574499745 := by
  decide +kernel
/-- Cell 13 at j = 3168: u = 3235 + 3168*16384 = 51907747, B = 29898862354, arrivals 165/141. -/
theorem cell13_arrivals :
    iter 165 29898862354 = 1 ∧ iter 141 269089761185 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29898862354 ↔ P 269089761185 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 164, value 2. -/
theorem cell13_meet : iter 164 29898862354 = iter 164 269089761185 := by
  decide +kernel
/-- Cell 14 at j = 3168: u = 11427 + 3168*32768 = 103820451, B = 59800579858, arrivals 158/158. -/
theorem cell14_arrivals :
    iter 158 59800579858 = 1 ∧ iter 158 538205218721 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59800579858 ↔ P 538205218721 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 50, value 135007607. -/
theorem cell14_meet : iter 50 59800579858 = iter 50 538205218721 := by
  decide +kernel
/-- Cell 16 at j = 3168: u = 27811 + 3168*131072 = 415263907, B = 239192010514, arrivals 233/168. -/
theorem cell16_arrivals :
    iter 233 239192010514 = 1 ∧ iter 168 2152728094625 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239192010514 ↔ P 2152728094625 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 239192010514 ≠ iter k 2152728094625 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3168: u = 224419 + 3168*262144 = 830696611, B = 478481248018, arrivals 145/215. -/
theorem cell17_arrivals :
    iter 145 478481248018 = 1 ∧ iter 215 4306331232161 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 478481248018 ↔ P 4306331232161 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 214, value 2. -/
theorem cell17_meet : iter 214 478481248018 = iter 214 4306331232161 := by
  decide +kernel
/-- Cell 18 at j = 3168: u = 93347 + 3168*524288 = 1661037731, B = 956757733138, arrivals 235/235. -/
theorem cell18_arrivals :
    iter 235 956757733138 = 1 ∧ iter 235 8610819598241 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 956757733138 ↔ P 8610819598241 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 45, value 284445146. -/
theorem cell18_meet : iter 45 956757733138 = iter 45 8610819598241 := by
  decide +kernel
/-- Cell 28 at j = 3168: u = 409824419 + 3168*452984832 = 1435465772195, B = 826828284784402, arrivals 324/205. -/
theorem cell28_arrivals :
    iter 324 826828284784402 = 1 ∧ iter 205 7441454563059617 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 826828284784402 ↔ P 7441454563059617 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 826828284784402 ≠ iter k 7441454563059617 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3168: [0, 1, 4, 10, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3649618 ≠ iter k 32846561 ∧
    iter k 7299730 ≠ iter k 65697569 ∧
    iter k 58403602 ≠ iter k 525632417 ∧
    iter k 3737218834 ≠ iter k 33634969505 ∧
    iter k 239192010514 ≠ iter k 2152728094625 ∧
    iter k 826828284784402 ≠ iter k 7441454563059617 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell10_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3168
