set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1453.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1453, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1453 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1453.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1453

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










/-- Cell 0 at j = 1453: u = 0 + 1453*2 = 2906, B = 1673938, arrivals 116/78. -/
theorem cell0_arrivals :
    iter 116 1673938 = 1 ∧ iter 78 15065441 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1673938 ↔ P 15065441 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 115, value 2. -/
theorem cell0_meet : iter 115 1673938 = iter 115 15065441 := by
  decide +kernel
/-- Cell 1 at j = 1453: u = 1 + 1453*4 = 5813, B = 3348370, arrivals 79/182. -/
theorem cell1_arrivals :
    iter 79 3348370 = 1 ∧ iter 182 30135329 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3348370 ↔ P 30135329 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3348370 ≠ iter k 30135329 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1453: u = 7 + 1453*8 = 11631, B = 6699538, arrivals 118/126. -/
theorem cell2_arrivals :
    iter 118 6699538 = 1 ∧ iter 126 60295841 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6699538 ↔ P 60295841 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 125, value 2. -/
theorem cell2_meet : iter 125 6699538 = iter 125 60295841 := by
  decide +kernel
/-- Cell 3 at j = 1453: u = 11 + 1453*16 = 23259, B = 13397266, arrivals 111/111. -/
theorem cell3_arrivals :
    iter 111 13397266 = 1 ∧ iter 111 120575393 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13397266 ↔ P 120575393 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 55, value 229682. -/
theorem cell3_meet : iter 55 13397266 = iter 55 120575393 := by
  decide +kernel
/-- Cell 4 at j = 1453: u = 19 + 1453*32 = 46515, B = 26792722, arrivals 82/82. -/
theorem cell4_arrivals :
    iter 82 26792722 = 1 ∧ iter 82 241134497 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26792722 ↔ P 241134497 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 51, value 10082. -/
theorem cell4_meet : iter 51 26792722 = iter 51 241134497 := by
  decide +kernel
/-- Cell 5 at j = 1453: u = 3 + 1453*64 = 92995, B = 53565202, arrivals 132/67. -/
theorem cell5_arrivals :
    iter 132 53565202 = 1 ∧ iter 67 482086817 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53565202 ↔ P 482086817 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 53565202 ≠ iter k 482086817 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1453: u = 99 + 1453*128 = 186083, B = 107183890, arrivals 133/111. -/
theorem cell6_arrivals :
    iter 133 107183890 = 1 ∧ iter 111 964655009 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107183890 ↔ P 964655009 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 132, value 2. -/
theorem cell6_meet : iter 132 107183890 = iter 132 964655009 := by
  decide +kernel
/-- Cell 7 at j = 1453: u = 35 + 1453*256 = 372003, B = 214273810, arrivals 112/123. -/
theorem cell7_arrivals :
    iter 112 214273810 = 1 ∧ iter 123 1928464289 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214273810 ↔ P 1928464289 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 214273810 ≠ iter k 1928464289 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1453: u = 419 + 1453*512 = 744355, B = 428748562, arrivals 86/170. -/
theorem cell8_arrivals :
    iter 86 428748562 = 1 ∧ iter 170 3858737057 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 428748562 ↔ P 3858737057 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 169, value 2. -/
theorem cell8_meet : iter 169 428748562 = iter 169 3858737057 := by
  decide +kernel
/-- Cell 9 at j = 1453: u = 675 + 1453*1024 = 1488547, B = 857403154, arrivals 136/136. -/
theorem cell9_arrivals :
    iter 136 857403154 = 1 ∧ iter 136 7716628385 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 857403154 ↔ P 7716628385 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 57, value 11024417. -/
theorem cell9_meet : iter 57 857403154 = iter 57 7716628385 := by
  decide +kernel
/-- Cell 10 at j = 1453: u = 163 + 1453*2048 = 2975907, B = 1714122514, arrivals 210/134. -/
theorem cell10_arrivals :
    iter 210 1714122514 = 1 ∧ iter 134 15427102625 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1714122514 ↔ P 15427102625 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 209, value 2. -/
theorem cell10_meet : iter 209 1714122514 = iter 209 15427102625 := by
  decide +kernel
/-- Cell 11 at j = 1453: u = 1187 + 1453*4096 = 5952675, B = 3428740882, arrivals 173/192. -/
theorem cell11_arrivals :
    iter 173 3428740882 = 1 ∧ iter 192 30858667937 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3428740882 ↔ P 30858667937 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3428740882 ≠ iter k 30858667937 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1453: u = 7331 + 1453*8192 = 11910307, B = 6860336914, arrivals 136/174. -/
theorem cell12_arrivals :
    iter 136 6860336914 = 1 ∧ iter 174 61743032225 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6860336914 ↔ P 61743032225 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 173, value 2. -/
theorem cell12_meet : iter 173 6860336914 = iter 173 61743032225 := by
  decide +kernel
/-- Cell 13 at j = 1453: u = 3235 + 1453*16384 = 23809187, B = 13714091794, arrivals 251/148. -/
theorem cell13_arrivals :
    iter 251 13714091794 = 1 ∧ iter 148 123426826145 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13714091794 ↔ P 123426826145 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 13714091794 ≠ iter k 123426826145 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1453: u = 11427 + 1453*32768 = 47623331, B = 27431038738, arrivals 195/130. -/
theorem cell14_arrivals :
    iter 195 27431038738 = 1 ∧ iter 130 246879348641 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27431038738 ↔ P 246879348641 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 27431038738 ≠ iter k 246879348641 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1453: u = 27811 + 1453*131072 = 190475427, B = 109713846034, arrivals 108/132. -/
theorem cell16_arrivals :
    iter 108 109713846034 = 1 ∧ iter 132 987424614305 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109713846034 ↔ P 987424614305 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 131, value 2. -/
theorem cell16_meet : iter 131 109713846034 = iter 131 987424614305 := by
  decide +kernel
/-- Cell 17 at j = 1453: u = 224419 + 1453*262144 = 381119651, B = 219524919058, arrivals 122/141. -/
theorem cell17_arrivals :
    iter 122 219524919058 = 1 ∧ iter 141 1975724271521 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219524919058 ↔ P 1975724271521 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 219524919058 ≠ iter k 1975724271521 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1453: u = 93347 + 1453*524288 = 761883811, B = 438845075218, arrivals 180/180. -/
theorem cell18_arrivals :
    iter 180 438845075218 = 1 ∧ iter 180 3949605676961 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 438845075218 ↔ P 3949605676961 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 162, value 101. -/
theorem cell18_meet : iter 162 438845075218 = iter 162 3949605676961 := by
  decide +kernel
/-- Cell 28 at j = 1453: u = 409824419 + 1453*452984832 = 658596785315, B = 379351748341522, arrivals 269/269. -/
theorem cell28_arrivals :
    iter 269 379351748341522 = 1 ∧ iter 269 3414165735073697 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 379351748341522 ↔ P 3414165735073697 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 137, value 1816769. -/
theorem cell28_meet : iter 137 379351748341522 = iter 137 3414165735073697 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1453: [1, 5, 7, 11, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3348370 ≠ iter k 30135329 ∧
    iter k 53565202 ≠ iter k 482086817 ∧
    iter k 214273810 ≠ iter k 1928464289 ∧
    iter k 3428740882 ≠ iter k 30858667937 ∧
    iter k 13714091794 ≠ iter k 123426826145 ∧
    iter k 27431038738 ≠ iter k 246879348641 ∧
    iter k 219524919058 ≠ iter k 1975724271521 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell7_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1453
