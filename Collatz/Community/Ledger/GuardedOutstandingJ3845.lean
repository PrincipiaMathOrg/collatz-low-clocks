set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3845.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3845, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3845 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3845.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3845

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










/-- Cell 0 at j = 3845: u = 0 + 3845*2 = 7690, B = 4429522, arrivals 119/119. -/
theorem cell0_arrivals :
    iter 119 4429522 = 1 ∧ iter 119 39865697 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4429522 ↔ P 39865697 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 24, value 140312. -/
theorem cell0_meet : iter 24 4429522 = iter 24 39865697 := by
  decide +kernel
/-- Cell 1 at j = 3845: u = 1 + 3845*4 = 15381, B = 8859538, arrivals 96/296. -/
theorem cell1_arrivals :
    iter 96 8859538 = 1 ∧ iter 296 79735841 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8859538 ↔ P 79735841 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 295, value 2. -/
theorem cell1_meet : iter 295 8859538 = iter 295 79735841 := by
  decide +kernel
/-- Cell 2 at j = 3845: u = 7 + 3845*8 = 30767, B = 17721874, arrivals 113/113. -/
theorem cell2_arrivals :
    iter 113 17721874 = 1 ∧ iter 113 159496865 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17721874 ↔ P 159496865 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 80, value 14438. -/
theorem cell2_meet : iter 80 17721874 = iter 80 159496865 := by
  decide +kernel
/-- Cell 3 at j = 3845: u = 11 + 3845*16 = 61531, B = 35441938, arrivals 98/130. -/
theorem cell3_arrivals :
    iter 98 35441938 = 1 ∧ iter 130 318977441 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35441938 ↔ P 318977441 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 129, value 2. -/
theorem cell3_meet : iter 129 35441938 = iter 129 318977441 := by
  decide +kernel
/-- Cell 4 at j = 3845: u = 19 + 3845*32 = 123059, B = 70882066, arrivals 142/131. -/
theorem cell4_arrivals :
    iter 142 70882066 = 1 ∧ iter 131 637938593 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70882066 ↔ P 637938593 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 70882066 ≠ iter k 637938593 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3845: u = 3 + 3845*64 = 246083, B = 141743890, arrivals 162/170. -/
theorem cell5_arrivals :
    iter 162 141743890 = 1 ∧ iter 170 1275695009 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141743890 ↔ P 1275695009 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 169, value 2. -/
theorem cell5_meet : iter 169 141743890 = iter 169 1275695009 := by
  decide +kernel
/-- Cell 6 at j = 3845: u = 99 + 3845*128 = 492259, B = 283541266, arrivals 163/163. -/
theorem cell6_arrivals :
    iter 163 283541266 = 1 ∧ iter 163 2551871393 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283541266 ↔ P 2551871393 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 40, value 2697509. -/
theorem cell6_meet : iter 40 283541266 = iter 40 2551871393 := by
  decide +kernel
/-- Cell 7 at j = 3845: u = 35 + 3845*256 = 984355, B = 566988562, arrivals 134/172. -/
theorem cell7_arrivals :
    iter 134 566988562 = 1 ∧ iter 172 5102897057 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 566988562 ↔ P 5102897057 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 171, value 2. -/
theorem cell7_meet : iter 171 566988562 = iter 171 5102897057 := by
  decide +kernel
/-- Cell 8 at j = 3845: u = 419 + 3845*512 = 1969059, B = 1134178066, arrivals 108/89. -/
theorem cell8_arrivals :
    iter 108 1134178066 = 1 ∧ iter 89 10207602593 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1134178066 ↔ P 10207602593 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1134178066 ≠ iter k 10207602593 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3845: u = 675 + 3845*1024 = 3937955, B = 2268262162, arrivals 147/147. -/
theorem cell9_arrivals :
    iter 147 2268262162 = 1 ∧ iter 147 20414359457 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2268262162 ↔ P 20414359457 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 54, value 2880506. -/
theorem cell9_meet : iter 54 2268262162 = iter 54 20414359457 := by
  decide +kernel
/-- Cell 10 at j = 3845: u = 163 + 3845*2048 = 7874723, B = 4535840530, arrivals 167/186. -/
theorem cell10_arrivals :
    iter 167 4535840530 = 1 ∧ iter 186 40822564769 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4535840530 ↔ P 40822564769 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4535840530 ≠ iter k 40822564769 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3845: u = 1187 + 3845*4096 = 15750307, B = 9072176914, arrivals 122/122. -/
theorem cell11_arrivals :
    iter 122 9072176914 = 1 ∧ iter 122 81649592225 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9072176914 ↔ P 81649592225 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 34, value 68195072. -/
theorem cell11_meet : iter 34 9072176914 = iter 34 81649592225 := by
  decide +kernel
/-- Cell 12 at j = 3845: u = 7331 + 3845*8192 = 31505571, B = 18147208978, arrivals 191/123. -/
theorem cell12_arrivals :
    iter 191 18147208978 = 1 ∧ iter 123 163324880801 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18147208978 ↔ P 163324880801 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 190, value 2. -/
theorem cell12_meet : iter 190 18147208978 = iter 190 163324880801 := by
  decide +kernel
/-- Cell 13 at j = 3845: u = 3235 + 3845*16384 = 62999715, B = 36287835922, arrivals 170/140. -/
theorem cell13_arrivals :
    iter 170 36287835922 = 1 ∧ iter 140 326590523297 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36287835922 ↔ P 326590523297 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 169, value 2. -/
theorem cell13_meet : iter 169 36287835922 = iter 169 326590523297 := by
  decide +kernel
/-- Cell 14 at j = 3845: u = 11427 + 3845*32768 = 126004387, B = 72578526994, arrivals 282/125. -/
theorem cell14_arrivals :
    iter 282 72578526994 = 1 ∧ iter 125 653206742945 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72578526994 ↔ P 653206742945 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 72578526994 ≠ iter k 653206742945 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3845: u = 27811 + 3845*131072 = 503999651, B = 290303799058, arrivals 146/173. -/
theorem cell16_arrivals :
    iter 146 290303799058 = 1 ∧ iter 173 2612734191521 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290303799058 ↔ P 2612734191521 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 290303799058 ≠ iter k 2612734191521 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3845: u = 224419 + 3845*262144 = 1008168099, B = 580704825106, arrivals 212/212. -/
theorem cell17_arrivals :
    iter 212 580704825106 = 1 ∧ iter 212 5226343425953 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 580704825106 ↔ P 5226343425953 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 111, value 117065. -/
theorem cell17_meet : iter 111 580704825106 = iter 111 5226343425953 := by
  decide +kernel
/-- Cell 18 at j = 3845: u = 93347 + 3845*524288 = 2015980707, B = 1161204887314, arrivals 113/213. -/
theorem cell18_arrivals :
    iter 113 1161204887314 = 1 ∧ iter 213 10450843985825 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1161204887314 ↔ P 10450843985825 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 212, value 2. -/
theorem cell18_meet : iter 212 1161204887314 = iter 212 10450843985825 := by
  decide +kernel
/-- Cell 28 at j = 3845: u = 409824419 + 3845*452984832 = 1742136503459, B = 1003470625992466, arrivals 202/202. -/
theorem cell28_arrivals :
    iter 202 1003470625992466 = 1 ∧ iter 202 9031235633932193 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1003470625992466 ↔ P 9031235633932193 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 165, value 9515. -/
theorem cell28_meet : iter 165 1003470625992466 = iter 165 9031235633932193 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3845: [4, 8, 10, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 70882066 ≠ iter k 637938593 ∧
    iter k 1134178066 ≠ iter k 10207602593 ∧
    iter k 4535840530 ≠ iter k 40822564769 ∧
    iter k 72578526994 ≠ iter k 653206742945 ∧
    iter k 290303799058 ≠ iter k 2612734191521 :=
  ⟨cell4_never_meet k, cell8_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3845
