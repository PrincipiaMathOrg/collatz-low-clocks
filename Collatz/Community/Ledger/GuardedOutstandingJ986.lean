set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 986.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 986, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 986 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 986.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ986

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










/-- Cell 0 at j = 986: u = 0 + 986*2 = 1972, B = 1135954, arrivals 90/117. -/
theorem cell0_arrivals :
    iter 90 1135954 = 1 ∧ iter 117 10223585 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1135954 ↔ P 10223585 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1135954 ≠ iter k 10223585 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 986: u = 1 + 986*4 = 3945, B = 2272402, arrivals 88/88. -/
theorem cell1_arrivals :
    iter 88 2272402 = 1 ∧ iter 88 20451617 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2272402 ↔ P 20451617 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 65, value 344. -/
theorem cell1_meet : iter 65 2272402 = iter 65 20451617 := by
  decide +kernel
/-- Cell 2 at j = 986: u = 7 + 986*8 = 7895, B = 4547602, arrivals 81/146. -/
theorem cell2_arrivals :
    iter 81 4547602 = 1 ∧ iter 146 40928417 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4547602 ↔ P 40928417 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4547602 ≠ iter k 40928417 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 986: u = 11 + 986*16 = 15787, B = 9093394, arrivals 226/120. -/
theorem cell3_arrivals :
    iter 226 9093394 = 1 ∧ iter 120 81840545 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9093394 ↔ P 81840545 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 225, value 2. -/
theorem cell3_meet : iter 225 9093394 = iter 225 81840545 := by
  decide +kernel
/-- Cell 4 at j = 986: u = 19 + 986*32 = 31571, B = 18184978, arrivals 121/94. -/
theorem cell4_arrivals :
    iter 121 18184978 = 1 ∧ iter 94 163664801 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18184978 ↔ P 163664801 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 18184978 ≠ iter k 163664801 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 986: u = 3 + 986*64 = 63107, B = 36349714, arrivals 130/130. -/
theorem cell5_arrivals :
    iter 130 36349714 = 1 ∧ iter 130 327147425 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36349714 ↔ P 327147425 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 42, value 259364. -/
theorem cell5_meet : iter 42 36349714 = iter 42 327147425 := by
  decide +kernel
/-- Cell 6 at j = 986: u = 99 + 986*128 = 126307, B = 72752914, arrivals 85/85. -/
theorem cell6_arrivals :
    iter 85 72752914 = 1 ∧ iter 85 654776225 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72752914 ↔ P 654776225 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 3456821. -/
theorem cell6_meet : iter 25 72752914 = iter 25 654776225 := by
  decide +kernel
/-- Cell 7 at j = 986: u = 35 + 986*256 = 252451, B = 145411858, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 145411858 = 1 ∧ iter 151 1308706721 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145411858 ↔ P 1308706721 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 26, value 3454589. -/
theorem cell7_meet : iter 26 145411858 = iter 26 1308706721 := by
  decide +kernel
/-- Cell 8 at j = 986: u = 419 + 986*512 = 505251, B = 291024658, arrivals 163/190. -/
theorem cell8_arrivals :
    iter 163 291024658 = 1 ∧ iter 190 2619221921 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291024658 ↔ P 2619221921 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 291024658 ≠ iter k 2619221921 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 986: u = 675 + 986*1024 = 1010339, B = 581955346, arrivals 180/218. -/
theorem cell9_arrivals :
    iter 180 581955346 = 1 ∧ iter 218 5237598113 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 581955346 ↔ P 5237598113 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 217, value 2. -/
theorem cell9_meet : iter 217 581955346 = iter 217 5237598113 := by
  decide +kernel
/-- Cell 10 at j = 986: u = 163 + 986*2048 = 2019491, B = 1163226898, arrivals 127/135. -/
theorem cell10_arrivals :
    iter 127 1163226898 = 1 ∧ iter 135 10469042081 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1163226898 ↔ P 10469042081 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 134, value 2. -/
theorem cell10_meet : iter 134 1163226898 = iter 134 10469042081 := by
  decide +kernel
/-- Cell 11 at j = 986: u = 1187 + 986*4096 = 4039843, B = 2326949650, arrivals 98/98. -/
theorem cell11_arrivals :
    iter 98 2326949650 = 1 ∧ iter 98 20942546849 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2326949650 ↔ P 20942546849 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 39, value 4919501. -/
theorem cell11_meet : iter 39 2326949650 = iter 39 20942546849 := by
  decide +kernel
/-- Cell 12 at j = 986: u = 7331 + 986*8192 = 8084643, B = 4656754450, arrivals 175/151. -/
theorem cell12_arrivals :
    iter 175 4656754450 = 1 ∧ iter 151 41910790049 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4656754450 ↔ P 41910790049 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 174, value 2. -/
theorem cell12_meet : iter 174 4656754450 = iter 174 41910790049 := by
  decide +kernel
/-- Cell 13 at j = 986: u = 3235 + 986*16384 = 16157859, B = 9306926866, arrivals 92/157. -/
theorem cell13_arrivals :
    iter 92 9306926866 = 1 ∧ iter 157 83762341793 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9306926866 ↔ P 83762341793 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9306926866 ≠ iter k 83762341793 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 986: u = 11427 + 986*32768 = 32320675, B = 18616708882, arrivals 177/177. -/
theorem cell14_arrivals :
    iter 177 18616708882 = 1 ∧ iter 177 167550379937 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18616708882 ↔ P 167550379937 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 74, value 49310. -/
theorem cell14_meet : iter 74 18616708882 = iter 74 167550379937 := by
  decide +kernel
/-- Cell 16 at j = 986: u = 27811 + 986*131072 = 129264803, B = 74456526610, arrivals 106/141. -/
theorem cell16_arrivals :
    iter 106 74456526610 = 1 ∧ iter 141 670108739489 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74456526610 ↔ P 670108739489 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 74456526610 ≠ iter k 670108739489 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 986: u = 224419 + 986*262144 = 258698403, B = 149010280210, arrivals 226/107. -/
theorem cell17_arrivals :
    iter 226 149010280210 = 1 ∧ iter 107 1341092521889 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149010280210 ↔ P 1341092521889 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 149010280210 ≠ iter k 1341092521889 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 986: u = 93347 + 986*524288 = 517041315, B = 297815797522, arrivals 162/227. -/
theorem cell18_arrivals :
    iter 162 297815797522 = 1 ∧ iter 227 2680342177697 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297815797522 ↔ P 2680342177697 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 297815797522 ≠ iter k 2680342177697 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 986: u = 409824419 + 986*452984832 = 447052868771, B = 257502452412178, arrivals 162/224. -/
theorem cell28_arrivals :
    iter 162 257502452412178 = 1 ∧ iter 224 2317522071709601 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257502452412178 ↔ P 2317522071709601 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 223, value 2. -/
theorem cell28_meet : iter 223 257502452412178 = iter 223 2317522071709601 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 986: [0, 2, 4, 8, 13, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1135954 ≠ iter k 10223585 ∧
    iter k 4547602 ≠ iter k 40928417 ∧
    iter k 18184978 ≠ iter k 163664801 ∧
    iter k 291024658 ≠ iter k 2619221921 ∧
    iter k 9306926866 ≠ iter k 83762341793 ∧
    iter k 74456526610 ≠ iter k 670108739489 ∧
    iter k 149010280210 ≠ iter k 1341092521889 ∧
    iter k 297815797522 ≠ iter k 2680342177697 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell8_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ986
