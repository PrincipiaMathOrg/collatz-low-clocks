set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1195.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1195, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1195 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1195.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1195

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










/-- Cell 0 at j = 1195: u = 0 + 1195*2 = 2390, B = 1376722, arrivals 92/122. -/
theorem cell0_arrivals :
    iter 92 1376722 = 1 ∧ iter 122 12390497 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1376722 ↔ P 12390497 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 121, value 2. -/
theorem cell0_meet : iter 121 1376722 = iter 121 12390497 := by
  decide +kernel
/-- Cell 1 at j = 1195: u = 1 + 1195*4 = 4781, B = 2753938, arrivals 58/74. -/
theorem cell1_arrivals :
    iter 58 2753938 = 1 ∧ iter 74 24785441 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2753938 ↔ P 24785441 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 73, value 2. -/
theorem cell1_meet : iter 73 2753938 = iter 73 24785441 := by
  decide +kernel
/-- Cell 2 at j = 1195: u = 7 + 1195*8 = 9567, B = 5510674, arrivals 140/140. -/
theorem cell2_arrivals :
    iter 140 5510674 = 1 ∧ iter 140 49596065 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5510674 ↔ P 49596065 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 23, value 1047350. -/
theorem cell2_meet : iter 23 5510674 = iter 23 49596065 := by
  decide +kernel
/-- Cell 3 at j = 1195: u = 11 + 1195*16 = 19131, B = 11019538, arrivals 133/133. -/
theorem cell3_arrivals :
    iter 133 11019538 = 1 ∧ iter 133 99175841 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11019538 ↔ P 99175841 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 42, value 26210. -/
theorem cell3_meet : iter 42 11019538 = iter 42 99175841 := by
  decide +kernel
/-- Cell 4 at j = 1195: u = 19 + 1195*32 = 38259, B = 22037266, arrivals 134/164. -/
theorem cell4_arrivals :
    iter 134 22037266 = 1 ∧ iter 164 198335393 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22037266 ↔ P 198335393 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 163, value 2. -/
theorem cell4_meet : iter 163 22037266 = iter 163 198335393 := by
  decide +kernel
/-- Cell 5 at j = 1195: u = 3 + 1195*64 = 76483, B = 44054290, arrivals 97/227. -/
theorem cell5_arrivals :
    iter 97 44054290 = 1 ∧ iter 227 396488609 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44054290 ↔ P 396488609 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 226, value 2. -/
theorem cell5_meet : iter 226 44054290 = iter 226 396488609 := by
  decide +kernel
/-- Cell 6 at j = 1195: u = 99 + 1195*128 = 153059, B = 88162066, arrivals 117/136. -/
theorem cell6_arrivals :
    iter 117 88162066 = 1 ∧ iter 136 793458593 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88162066 ↔ P 793458593 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 88162066 ≠ iter k 793458593 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1195: u = 35 + 1195*256 = 305955, B = 176230162, arrivals 194/194. -/
theorem cell7_arrivals :
    iter 194 176230162 = 1 ∧ iter 194 1586071457 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176230162 ↔ P 1586071457 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 89317262. -/
theorem cell7_meet : iter 20 176230162 = iter 20 1586071457 := by
  decide +kernel
/-- Cell 8 at j = 1195: u = 419 + 1195*512 = 612259, B = 352661266, arrivals 81/122. -/
theorem cell8_arrivals :
    iter 81 352661266 = 1 ∧ iter 122 3173951393 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 352661266 ↔ P 3173951393 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 352661266 ≠ iter k 3173951393 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1195: u = 675 + 1195*1024 = 1224355, B = 705228562, arrivals 185/120. -/
theorem cell9_arrivals :
    iter 185 705228562 = 1 ∧ iter 120 6347057057 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 705228562 ↔ P 6347057057 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 705228562 ≠ iter k 6347057057 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1195: u = 163 + 1195*2048 = 2447523, B = 1409773330, arrivals 102/121. -/
theorem cell10_arrivals :
    iter 102 1409773330 = 1 ∧ iter 121 12687959969 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1409773330 ↔ P 12687959969 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1409773330 ≠ iter k 12687959969 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1195: u = 1187 + 1195*4096 = 4895907, B = 2820042514, arrivals 103/122. -/
theorem cell11_arrivals :
    iter 103 2820042514 = 1 ∧ iter 122 25380382625 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2820042514 ↔ P 25380382625 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2820042514 ≠ iter k 25380382625 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1195: u = 7331 + 1195*8192 = 9796771, B = 5642940178, arrivals 123/142. -/
theorem cell12_arrivals :
    iter 123 5642940178 = 1 ∧ iter 142 50786461601 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5642940178 ↔ P 50786461601 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5642940178 ≠ iter k 50786461601 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1195: u = 3235 + 1195*16384 = 19582115, B = 11279298322, arrivals 162/227. -/
theorem cell13_arrivals :
    iter 162 11279298322 = 1 ∧ iter 227 101513684897 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11279298322 ↔ P 101513684897 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 11279298322 ≠ iter k 101513684897 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1195: u = 11427 + 1195*32768 = 39169187, B = 22561451794, arrivals 125/125. -/
theorem cell14_arrivals :
    iter 125 22561451794 = 1 ∧ iter 125 203053066145 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22561451794 ↔ P 203053066145 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 63, value 167879. -/
theorem cell14_meet : iter 63 22561451794 = iter 63 203053066145 := by
  decide +kernel
/-- Cell 16 at j = 1195: u = 27811 + 1195*131072 = 156658851, B = 90235498258, arrivals 184/184. -/
theorem cell16_arrivals :
    iter 184 90235498258 = 1 ∧ iter 184 812119484321 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90235498258 ↔ P 812119484321 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 84786932. -/
theorem cell16_meet : iter 37 90235498258 = iter 37 812119484321 := by
  decide +kernel
/-- Cell 17 at j = 1195: u = 224419 + 1195*262144 = 313486499, B = 180568223506, arrivals 131/158. -/
theorem cell17_arrivals :
    iter 131 180568223506 = 1 ∧ iter 158 1625114011553 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180568223506 ↔ P 1625114011553 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 180568223506 ≠ iter k 1625114011553 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1195: u = 93347 + 1195*524288 = 626617507, B = 360931684114, arrivals 140/205. -/
theorem cell18_arrivals :
    iter 140 360931684114 = 1 ∧ iter 205 3248385157025 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 360931684114 ↔ P 3248385157025 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 360931684114 ≠ iter k 3248385157025 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1195: u = 409824419 + 1195*452984832 = 541726698659, B = 312034578427666, arrivals 237/199. -/
theorem cell28_arrivals :
    iter 237 312034578427666 = 1 ∧ iter 199 2808311205848993 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312034578427666 ↔ P 2808311205848993 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 236, value 2. -/
theorem cell28_meet : iter 236 312034578427666 = iter 236 2808311205848993 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1195: [6, 8, 9, 10, 11, 12, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 88162066 ≠ iter k 793458593 ∧
    iter k 352661266 ≠ iter k 3173951393 ∧
    iter k 705228562 ≠ iter k 6347057057 ∧
    iter k 1409773330 ≠ iter k 12687959969 ∧
    iter k 2820042514 ≠ iter k 25380382625 ∧
    iter k 5642940178 ≠ iter k 50786461601 ∧
    iter k 11279298322 ≠ iter k 101513684897 ∧
    iter k 180568223506 ≠ iter k 1625114011553 ∧
    iter k 360931684114 ≠ iter k 3248385157025 :=
  ⟨cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1195
