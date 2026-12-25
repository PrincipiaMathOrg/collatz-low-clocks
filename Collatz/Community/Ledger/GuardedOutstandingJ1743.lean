set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1743.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1743, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1743 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1743.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1743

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










/-- Cell 0 at j = 1743: u = 0 + 1743*2 = 3486, B = 2008018, arrivals 64/121. -/
theorem cell0_arrivals :
    iter 64 2008018 = 1 ∧ iter 121 18072161 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2008018 ↔ P 18072161 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2008018 ≠ iter k 18072161 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1743: u = 1 + 1743*4 = 6973, B = 4016530, arrivals 149/111. -/
theorem cell1_arrivals :
    iter 149 4016530 = 1 ∧ iter 111 36148769 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4016530 ↔ P 36148769 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 148, value 2. -/
theorem cell1_meet : iter 148 4016530 = iter 148 36148769 := by
  decide +kernel
/-- Cell 2 at j = 1743: u = 7 + 1743*8 = 13951, B = 8035858, arrivals 169/169. -/
theorem cell2_arrivals :
    iter 169 8035858 = 1 ∧ iter 169 72322721 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8035858 ↔ P 72322721 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 73, value 3449. -/
theorem cell2_meet : iter 73 8035858 = iter 73 72322721 := by
  decide +kernel
/-- Cell 3 at j = 1743: u = 11 + 1743*16 = 27899, B = 16069906, arrivals 113/113. -/
theorem cell3_arrivals :
    iter 113 16069906 = 1 ∧ iter 113 144629153 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16069906 ↔ P 144629153 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 43, value 57332. -/
theorem cell3_meet : iter 43 16069906 = iter 43 144629153 := by
  decide +kernel
/-- Cell 4 at j = 1743: u = 19 + 1743*32 = 55795, B = 32138002, arrivals 95/182. -/
theorem cell4_arrivals :
    iter 95 32138002 = 1 ∧ iter 182 289242017 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32138002 ↔ P 289242017 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 32138002 ≠ iter k 289242017 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1743: u = 3 + 1743*64 = 111555, B = 64255762, arrivals 134/191. -/
theorem cell5_arrivals :
    iter 134 64255762 = 1 ∧ iter 191 578301857 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64255762 ↔ P 578301857 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 64255762 ≠ iter k 578301857 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1743: u = 99 + 1743*128 = 223203, B = 128565010, arrivals 116/100. -/
theorem cell6_arrivals :
    iter 116 128565010 = 1 ∧ iter 100 1157085089 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128565010 ↔ P 1157085089 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 115, value 2. -/
theorem cell6_meet : iter 115 128565010 = iter 115 1157085089 := by
  decide +kernel
/-- Cell 7 at j = 1743: u = 35 + 1743*256 = 446243, B = 257036050, arrivals 174/174. -/
theorem cell7_arrivals :
    iter 174 257036050 = 1 ∧ iter 174 2313324449 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257036050 ↔ P 2313324449 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 57898415. -/
theorem cell7_meet : iter 18 257036050 = iter 18 2313324449 := by
  decide +kernel
/-- Cell 8 at j = 1743: u = 419 + 1743*512 = 892835, B = 514273042, arrivals 118/175. -/
theorem cell8_arrivals :
    iter 118 514273042 = 1 ∧ iter 175 4628457377 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 514273042 ↔ P 4628457377 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 514273042 ≠ iter k 4628457377 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1743: u = 675 + 1743*1024 = 1785507, B = 1028452114, arrivals 138/119. -/
theorem cell9_arrivals :
    iter 138 1028452114 = 1 ∧ iter 119 9256069025 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1028452114 ↔ P 9256069025 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1028452114 ≠ iter k 9256069025 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1743: u = 163 + 1743*2048 = 3569827, B = 2056220434, arrivals 131/196. -/
theorem cell10_arrivals :
    iter 131 2056220434 = 1 ∧ iter 196 18505983905 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2056220434 ↔ P 18505983905 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2056220434 ≠ iter k 18505983905 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1743: u = 1187 + 1743*4096 = 7140515, B = 4112936722, arrivals 262/159. -/
theorem cell11_arrivals :
    iter 262 4112936722 = 1 ∧ iter 159 37016430497 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4112936722 ↔ P 37016430497 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4112936722 ≠ iter k 37016430497 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1743: u = 7331 + 1743*8192 = 14285987, B = 8228728594, arrivals 122/141. -/
theorem cell12_arrivals :
    iter 122 8228728594 = 1 ∧ iter 141 74058557345 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8228728594 ↔ P 74058557345 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8228728594 ≠ iter k 74058557345 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1743: u = 3235 + 1743*16384 = 28560547, B = 16450875154, arrivals 123/123. -/
theorem cell13_arrivals :
    iter 123 16450875154 = 1 ∧ iter 123 148057876385 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16450875154 ↔ P 148057876385 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 39, value 34779476. -/
theorem cell13_meet : iter 39 16450875154 = iter 39 148057876385 := by
  decide +kernel
/-- Cell 14 at j = 1743: u = 11427 + 1743*32768 = 57126051, B = 32904605458, arrivals 265/162. -/
theorem cell14_arrivals :
    iter 265 32904605458 = 1 ∧ iter 162 296141449121 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32904605458 ↔ P 296141449121 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 32904605458 ≠ iter k 296141449121 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1743: u = 27811 + 1743*131072 = 228486307, B = 131608112914, arrivals 164/118. -/
theorem cell16_arrivals :
    iter 164 131608112914 = 1 ∧ iter 118 1184473016225 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131608112914 ↔ P 1184473016225 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 163, value 2. -/
theorem cell16_meet : iter 163 131608112914 = iter 163 1184473016225 := by
  decide +kernel
/-- Cell 17 at j = 1743: u = 224419 + 1743*262144 = 457141411, B = 263313452818, arrivals 127/165. -/
theorem cell17_arrivals :
    iter 127 263313452818 = 1 ∧ iter 165 2369821075361 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263313452818 ↔ P 2369821075361 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 164, value 2. -/
theorem cell17_meet : iter 164 263313452818 = iter 164 2369821075361 := by
  decide +kernel
/-- Cell 18 at j = 1743: u = 93347 + 1743*524288 = 913927331, B = 526422142738, arrivals 196/120. -/
theorem cell18_arrivals :
    iter 196 526422142738 = 1 ∧ iter 120 4737799284641 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 526422142738 ↔ P 4737799284641 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 195, value 2. -/
theorem cell18_meet : iter 195 526422142738 = iter 195 4737799284641 := by
  decide +kernel
/-- Cell 28 at j = 1743: u = 409824419 + 1743*452984832 = 789962386595, B = 455018334678802, arrivals 171/171. -/
theorem cell28_arrivals :
    iter 171 455018334678802 = 1 ∧ iter 171 4095165012109217 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 455018334678802 ↔ P 4095165012109217 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 141, value 1682. -/
theorem cell28_meet : iter 141 455018334678802 = iter 141 4095165012109217 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1743: [0, 4, 5, 8, 9, 10, 11, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2008018 ≠ iter k 18072161 ∧
    iter k 32138002 ≠ iter k 289242017 ∧
    iter k 64255762 ≠ iter k 578301857 ∧
    iter k 514273042 ≠ iter k 4628457377 ∧
    iter k 1028452114 ≠ iter k 9256069025 ∧
    iter k 2056220434 ≠ iter k 18505983905 ∧
    iter k 4112936722 ≠ iter k 37016430497 ∧
    iter k 8228728594 ≠ iter k 74058557345 ∧
    iter k 32904605458 ≠ iter k 296141449121 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1743
