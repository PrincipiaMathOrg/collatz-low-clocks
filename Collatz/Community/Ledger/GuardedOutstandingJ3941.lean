set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3941.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3941, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3941 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3941.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3941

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










/-- Cell 0 at j = 3941: u = 0 + 3941*2 = 7882, B = 4540114, arrivals 62/127. -/
theorem cell0_arrivals :
    iter 62 4540114 = 1 ∧ iter 127 40861025 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4540114 ↔ P 40861025 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4540114 ≠ iter k 40861025 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3941: u = 1 + 3941*4 = 15765, B = 9080722, arrivals 82/90. -/
theorem cell1_arrivals :
    iter 82 9080722 = 1 ∧ iter 90 81726497 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9080722 ↔ P 81726497 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 89, value 2. -/
theorem cell1_meet : iter 89 9080722 = iter 89 81726497 := by
  decide +kernel
/-- Cell 2 at j = 3941: u = 7 + 3941*8 = 31535, B = 18164242, arrivals 167/143. -/
theorem cell2_arrivals :
    iter 167 18164242 = 1 ∧ iter 143 163478177 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18164242 ↔ P 163478177 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 166, value 2. -/
theorem cell2_meet : iter 166 18164242 = iter 166 163478177 := by
  decide +kernel
/-- Cell 3 at j = 3941: u = 11 + 3941*16 = 63067, B = 36326674, arrivals 130/130. -/
theorem cell3_arrivals :
    iter 130 36326674 = 1 ∧ iter 130 326940065 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36326674 ↔ P 326940065 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 19, value 4091366. -/
theorem cell3_meet : iter 19 36326674 = iter 19 326940065 := by
  decide +kernel
/-- Cell 4 at j = 3941: u = 19 + 3941*32 = 126131, B = 72651538, arrivals 150/169. -/
theorem cell4_arrivals :
    iter 150 72651538 = 1 ∧ iter 169 653863841 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72651538 ↔ P 653863841 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 72651538 ≠ iter k 653863841 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3941: u = 3 + 3941*64 = 252227, B = 145282834, arrivals 170/151. -/
theorem cell5_arrivals :
    iter 170 145282834 = 1 ∧ iter 151 1307545505 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145282834 ↔ P 1307545505 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 145282834 ≠ iter k 1307545505 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3941: u = 99 + 3941*128 = 504547, B = 290619154, arrivals 179/179. -/
theorem cell6_arrivals :
    iter 179 290619154 = 1 ∧ iter 179 2615572385 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290619154 ↔ P 2615572385 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 62138846. -/
theorem cell6_meet : iter 26 290619154 = iter 26 2615572385 := by
  decide +kernel
/-- Cell 7 at j = 3941: u = 35 + 3941*256 = 1008931, B = 581144338, arrivals 153/164. -/
theorem cell7_arrivals :
    iter 153 581144338 = 1 ∧ iter 164 5230299041 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 581144338 ↔ P 5230299041 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 581144338 ≠ iter k 5230299041 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3941: u = 419 + 3941*512 = 2018211, B = 1162489618, arrivals 97/127. -/
theorem cell8_arrivals :
    iter 97 1162489618 = 1 ∧ iter 127 10462406561 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1162489618 ↔ P 10462406561 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 126, value 2. -/
theorem cell8_meet : iter 126 1162489618 = iter 126 10462406561 := by
  decide +kernel
/-- Cell 9 at j = 3941: u = 675 + 3941*1024 = 4036259, B = 2324885266, arrivals 136/128. -/
theorem cell9_arrivals :
    iter 136 2324885266 = 1 ∧ iter 128 20923967393 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2324885266 ↔ P 20923967393 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 135, value 2. -/
theorem cell9_meet : iter 135 2324885266 = iter 135 20923967393 := by
  decide +kernel
/-- Cell 10 at j = 3941: u = 163 + 3941*2048 = 8071331, B = 4649086738, arrivals 102/240. -/
theorem cell10_arrivals :
    iter 102 4649086738 = 1 ∧ iter 240 41841780641 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4649086738 ↔ P 41841780641 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 239, value 2. -/
theorem cell10_meet : iter 239 4649086738 = iter 239 41841780641 := by
  decide +kernel
/-- Cell 11 at j = 3941: u = 1187 + 3941*4096 = 16143523, B = 9298669330, arrivals 100/100. -/
theorem cell11_arrivals :
    iter 100 9298669330 = 1 ∧ iter 100 83688023969 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9298669330 ↔ P 83688023969 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 56, value 328016. -/
theorem cell11_meet : iter 56 9298669330 = iter 56 83688023969 := by
  decide +kernel
/-- Cell 12 at j = 3941: u = 7331 + 3941*8192 = 32292003, B = 18600193810, arrivals 177/169. -/
theorem cell12_arrivals :
    iter 177 18600193810 = 1 ∧ iter 169 167401744289 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18600193810 ↔ P 167401744289 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 176, value 2. -/
theorem cell12_meet : iter 176 18600193810 = iter 176 167401744289 := by
  decide +kernel
/-- Cell 13 at j = 3941: u = 3235 + 3941*16384 = 64572579, B = 37193805586, arrivals 170/170. -/
theorem cell13_arrivals :
    iter 170 37193805586 = 1 ∧ iter 170 334744250273 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37193805586 ↔ P 334744250273 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 94, value 149789. -/
theorem cell13_meet : iter 94 37193805586 = iter 94 334744250273 := by
  decide +kernel
/-- Cell 14 at j = 3941: u = 11427 + 3941*32768 = 129150115, B = 74390466322, arrivals 133/133. -/
theorem cell14_arrivals :
    iter 133 74390466322 = 1 ∧ iter 133 669514196897 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74390466322 ↔ P 669514196897 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 33, value 1118378360. -/
theorem cell14_meet : iter 33 74390466322 = iter 33 669514196897 := by
  decide +kernel
/-- Cell 16 at j = 3941: u = 27811 + 3941*131072 = 516582563, B = 297551556370, arrivals 108/108. -/
theorem cell16_arrivals :
    iter 108 297551556370 = 1 ∧ iter 108 2677964007329 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297551556370 ↔ P 2677964007329 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 95, value 92. -/
theorem cell16_meet : iter 95 297551556370 = iter 95 2677964007329 := by
  decide +kernel
/-- Cell 17 at j = 3941: u = 224419 + 3941*262144 = 1033333923, B = 595200339730, arrivals 106/239. -/
theorem cell17_arrivals :
    iter 106 595200339730 = 1 ∧ iter 239 5356803057569 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 595200339730 ↔ P 5356803057569 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 595200339730 ≠ iter k 5356803057569 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3941: u = 93347 + 3941*524288 = 2066312355, B = 1190195916562, arrivals 110/137. -/
theorem cell18_arrivals :
    iter 110 1190195916562 = 1 ∧ iter 137 10711763249057 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1190195916562 ↔ P 10711763249057 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1190195916562 ≠ iter k 10711763249057 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3941: u = 409824419 + 3941*452984832 = 1785623047331, B = 1028518875262738, arrivals 142/245. -/
theorem cell28_arrivals :
    iter 142 1028518875262738 = 1 ∧ iter 245 9256669877364641 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1028518875262738 ↔ P 9256669877364641 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1028518875262738 ≠ iter k 9256669877364641 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3941: [0, 4, 5, 7, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4540114 ≠ iter k 40861025 ∧
    iter k 72651538 ≠ iter k 653863841 ∧
    iter k 145282834 ≠ iter k 1307545505 ∧
    iter k 581144338 ≠ iter k 5230299041 ∧
    iter k 595200339730 ≠ iter k 5356803057569 ∧
    iter k 1190195916562 ≠ iter k 10711763249057 ∧
    iter k 1028518875262738 ≠ iter k 9256669877364641 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3941
