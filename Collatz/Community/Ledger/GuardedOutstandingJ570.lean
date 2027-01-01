set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 570.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 570, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 570 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 570.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ570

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










/-- Cell 0 at j = 570: u = 0 + 570*2 = 1140, B = 656722, arrivals 121/167. -/
theorem cell0_arrivals :
    iter 121 656722 = 1 ∧ iter 167 5910497 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 656722 ↔ P 5910497 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 166, value 2. -/
theorem cell0_meet : iter 166 656722 = iter 166 5910497 := by
  decide +kernel
/-- Cell 1 at j = 570: u = 1 + 570*4 = 2281, B = 1313938, arrivals 76/141. -/
theorem cell1_arrivals :
    iter 76 1313938 = 1 ∧ iter 141 11825441 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1313938 ↔ P 11825441 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1313938 ≠ iter k 11825441 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 570: u = 7 + 570*8 = 4567, B = 2630674, arrivals 58/188. -/
theorem cell2_arrivals :
    iter 58 2630674 = 1 ∧ iter 188 23676065 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2630674 ↔ P 23676065 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 187, value 2. -/
theorem cell2_meet : iter 187 2630674 = iter 187 23676065 := by
  decide +kernel
/-- Cell 3 at j = 570: u = 11 + 570*16 = 9131, B = 5259538, arrivals 116/116. -/
theorem cell3_arrivals :
    iter 116 5259538 = 1 ∧ iter 116 47335841 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5259538 ↔ P 47335841 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 25, value 249905. -/
theorem cell3_meet : iter 25 5259538 = iter 25 47335841 := by
  decide +kernel
/-- Cell 4 at j = 570: u = 19 + 570*32 = 18259, B = 10517266, arrivals 125/117. -/
theorem cell4_arrivals :
    iter 125 10517266 = 1 ∧ iter 117 94655393 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10517266 ↔ P 94655393 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 124, value 2. -/
theorem cell4_meet : iter 124 10517266 = iter 124 94655393 := by
  decide +kernel
/-- Cell 5 at j = 570: u = 3 + 570*64 = 36483, B = 21014290, arrivals 134/102. -/
theorem cell5_arrivals :
    iter 134 21014290 = 1 ∧ iter 102 189128609 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21014290 ↔ P 189128609 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 133, value 2. -/
theorem cell5_meet : iter 133 21014290 = iter 133 189128609 := by
  decide +kernel
/-- Cell 6 at j = 570: u = 99 + 570*128 = 73059, B = 42082066, arrivals 192/119. -/
theorem cell6_arrivals :
    iter 192 42082066 = 1 ∧ iter 119 378738593 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42082066 ↔ P 378738593 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 42082066 ≠ iter k 378738593 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 570: u = 35 + 570*256 = 145955, B = 84070162, arrivals 147/82. -/
theorem cell7_arrivals :
    iter 147 84070162 = 1 ∧ iter 82 756631457 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84070162 ↔ P 756631457 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 84070162 ≠ iter k 756631457 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 570: u = 419 + 570*512 = 292259, B = 168341266, arrivals 121/121. -/
theorem cell8_arrivals :
    iter 121 168341266 = 1 ∧ iter 121 1515071393 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168341266 ↔ P 1515071393 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 34, value 3796238. -/
theorem cell8_meet : iter 34 168341266 = iter 34 1515071393 := by
  decide +kernel
/-- Cell 9 at j = 570: u = 675 + 570*1024 = 584355, B = 336588562, arrivals 241/176. -/
theorem cell9_arrivals :
    iter 241 336588562 = 1 ∧ iter 176 3029297057 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 336588562 ↔ P 3029297057 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 336588562 ≠ iter k 3029297057 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 570: u = 163 + 570*2048 = 1167523, B = 672493330, arrivals 107/158. -/
theorem cell10_arrivals :
    iter 107 672493330 = 1 ∧ iter 158 6052439969 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 672493330 ↔ P 6052439969 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 672493330 ≠ iter k 6052439969 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 570: u = 1187 + 570*4096 = 2335907, B = 1345482514, arrivals 86/170. -/
theorem cell11_arrivals :
    iter 86 1345482514 = 1 ∧ iter 170 12109342625 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1345482514 ↔ P 12109342625 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 169, value 2. -/
theorem cell11_meet : iter 169 1345482514 = iter 169 12109342625 := by
  decide +kernel
/-- Cell 12 at j = 570: u = 7331 + 570*8192 = 4676771, B = 2693820178, arrivals 125/125. -/
theorem cell12_arrivals :
    iter 125 2693820178 = 1 ∧ iter 125 24244381601 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2693820178 ↔ P 24244381601 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 38, value 1265582. -/
theorem cell12_meet : iter 38 2693820178 = iter 38 24244381601 := by
  decide +kernel
/-- Cell 13 at j = 570: u = 3235 + 570*16384 = 9342115, B = 5381058322, arrivals 110/110. -/
theorem cell13_arrivals :
    iter 110 5381058322 = 1 ∧ iter 110 48429524897 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5381058322 ↔ P 48429524897 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 52, value 9111332. -/
theorem cell13_meet : iter 52 5381058322 = iter 52 48429524897 := by
  decide +kernel
/-- Cell 14 at j = 570: u = 11427 + 570*32768 = 18689187, B = 10764971794, arrivals 154/154. -/
theorem cell14_arrivals :
    iter 154 10764971794 = 1 ∧ iter 154 96884746145 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10764971794 ↔ P 96884746145 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 82, value 3008. -/
theorem cell14_meet : iter 82 10764971794 = iter 82 96884746145 := by
  decide +kernel
/-- Cell 16 at j = 570: u = 27811 + 570*131072 = 74738851, B = 43049578258, arrivals 156/156. -/
theorem cell16_arrivals :
    iter 156 43049578258 = 1 ∧ iter 156 387446204321 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43049578258 ↔ P 387446204321 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 150, value 20. -/
theorem cell16_meet : iter 150 43049578258 = iter 150 387446204321 := by
  decide +kernel
/-- Cell 17 at j = 570: u = 224419 + 570*262144 = 149646499, B = 86196383506, arrivals 203/203. -/
theorem cell17_arrivals :
    iter 203 86196383506 = 1 ∧ iter 203 775767451553 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86196383506 ↔ P 775767451553 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 65, value 1443107. -/
theorem cell17_meet : iter 65 86196383506 = iter 65 775767451553 := by
  decide +kernel
/-- Cell 18 at j = 570: u = 93347 + 570*524288 = 298937507, B = 172188004114, arrivals 188/115. -/
theorem cell18_arrivals :
    iter 188 172188004114 = 1 ∧ iter 115 1549692037025 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172188004114 ↔ P 1549692037025 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 172188004114 ≠ iter k 1549692037025 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 570: u = 409824419 + 570*452984832 = 258611178659, B = 148960038907666, arrivals 209/209. -/
theorem cell28_arrivals :
    iter 209 148960038907666 = 1 ∧ iter 209 1340640350168993 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148960038907666 ↔ P 1340640350168993 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 203, value 20. -/
theorem cell28_meet : iter 203 148960038907666 = iter 203 1340640350168993 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 570: [1, 6, 7, 9, 10, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1313938 ≠ iter k 11825441 ∧
    iter k 42082066 ≠ iter k 378738593 ∧
    iter k 84070162 ≠ iter k 756631457 ∧
    iter k 336588562 ≠ iter k 3029297057 ∧
    iter k 672493330 ≠ iter k 6052439969 ∧
    iter k 172188004114 ≠ iter k 1549692037025 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ570
