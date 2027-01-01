set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3625.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3625, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3625 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3625.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3625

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










/-- Cell 0 at j = 3625: u = 0 + 3625*2 = 7250, B = 4176082, arrivals 92/157. -/
theorem cell0_arrivals :
    iter 92 4176082 = 1 ∧ iter 157 37584737 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4176082 ↔ P 37584737 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4176082 ≠ iter k 37584737 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3625: u = 1 + 3625*4 = 14501, B = 8352658, arrivals 150/196. -/
theorem cell1_arrivals :
    iter 150 8352658 = 1 ∧ iter 196 75173921 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8352658 ↔ P 75173921 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 195, value 2. -/
theorem cell1_meet : iter 195 8352658 = iter 195 75173921 := by
  decide +kernel
/-- Cell 2 at j = 3625: u = 7 + 3625*8 = 29007, B = 16708114, arrivals 121/124. -/
theorem cell2_arrivals :
    iter 121 16708114 = 1 ∧ iter 124 150373025 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16708114 ↔ P 150373025 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16708114 ≠ iter k 150373025 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3625: u = 11 + 3625*16 = 58011, B = 33414418, arrivals 125/125. -/
theorem cell3_arrivals :
    iter 125 33414418 = 1 ∧ iter 125 300729761 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33414418 ↔ P 300729761 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 96, value 911. -/
theorem cell3_meet : iter 96 33414418 = iter 96 300729761 := by
  decide +kernel
/-- Cell 4 at j = 3625: u = 19 + 3625*32 = 116019, B = 66827026, arrivals 126/142. -/
theorem cell4_arrivals :
    iter 126 66827026 = 1 ∧ iter 142 601443233 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66827026 ↔ P 601443233 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 141, value 2. -/
theorem cell4_meet : iter 141 66827026 = iter 141 601443233 := by
  decide +kernel
/-- Cell 5 at j = 3625: u = 3 + 3625*64 = 232003, B = 133633810, arrivals 124/124. -/
theorem cell5_arrivals :
    iter 124 133633810 = 1 ∧ iter 124 1202704289 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133633810 ↔ P 1202704289 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 35, value 4520333. -/
theorem cell5_meet : iter 35 133633810 = iter 35 1202704289 := by
  decide +kernel
/-- Cell 6 at j = 3625: u = 99 + 3625*128 = 464099, B = 267321106, arrivals 193/220. -/
theorem cell6_arrivals :
    iter 193 267321106 = 1 ∧ iter 220 2405889953 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267321106 ↔ P 2405889953 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 267321106 ≠ iter k 2405889953 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3625: u = 35 + 3625*256 = 928035, B = 534548242, arrivals 202/202. -/
theorem cell7_arrivals :
    iter 202 534548242 = 1 ∧ iter 202 4810934177 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 534548242 ↔ P 4810934177 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 80272775. -/
theorem cell7_meet : iter 17 534548242 = iter 17 4810934177 := by
  decide +kernel
/-- Cell 8 at j = 3625: u = 419 + 3625*512 = 1856419, B = 1069297426, arrivals 127/127. -/
theorem cell8_arrivals :
    iter 127 1069297426 = 1 ∧ iter 127 9623676833 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1069297426 ↔ P 9623676833 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 60215897. -/
theorem cell8_meet : iter 20 1069297426 = iter 20 9623676833 := by
  decide +kernel
/-- Cell 9 at j = 3625: u = 675 + 3625*1024 = 3712675, B = 2138500882, arrivals 131/131. -/
theorem cell9_arrivals :
    iter 131 2138500882 = 1 ∧ iter 131 19246507937 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2138500882 ↔ P 19246507937 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 60213251. -/
theorem cell9_meet : iter 21 2138500882 = iter 21 19246507937 := by
  decide +kernel
/-- Cell 10 at j = 3625: u = 163 + 3625*2048 = 7424163, B = 4276317970, arrivals 148/159. -/
theorem cell10_arrivals :
    iter 148 4276317970 = 1 ∧ iter 159 38486861729 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4276317970 ↔ P 38486861729 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4276317970 ≠ iter k 38486861729 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3625: u = 1187 + 3625*4096 = 14849187, B = 8553131794, arrivals 206/149. -/
theorem cell11_arrivals :
    iter 206 8553131794 = 1 ∧ iter 149 76978186145 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8553131794 ↔ P 76978186145 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8553131794 ≠ iter k 76978186145 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3625: u = 7331 + 3625*8192 = 29703331, B = 17109118738, arrivals 131/88. -/
theorem cell12_arrivals :
    iter 131 17109118738 = 1 ∧ iter 88 153982068641 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17109118738 ↔ P 153982068641 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17109118738 ≠ iter k 153982068641 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3625: u = 3235 + 3625*16384 = 59395235, B = 34211655442, arrivals 189/135. -/
theorem cell13_arrivals :
    iter 189 34211655442 = 1 ∧ iter 135 307904898977 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34211655442 ↔ P 307904898977 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 188, value 2. -/
theorem cell13_meet : iter 188 34211655442 = iter 188 307904898977 := by
  decide +kernel
/-- Cell 14 at j = 3625: u = 11427 + 3625*32768 = 118795427, B = 68426166034, arrivals 190/152. -/
theorem cell14_arrivals :
    iter 190 68426166034 = 1 ∧ iter 152 615835494305 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68426166034 ↔ P 615835494305 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 189, value 2. -/
theorem cell14_meet : iter 189 68426166034 = iter 189 615835494305 := by
  decide +kernel
/-- Cell 16 at j = 3625: u = 27811 + 3625*131072 = 475163811, B = 273694355218, arrivals 192/192. -/
theorem cell16_arrivals :
    iter 192 273694355218 = 1 ∧ iter 192 2463249196961 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273694355218 ↔ P 2463249196961 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 57, value 4827350. -/
theorem cell16_meet : iter 57 273694355218 = iter 57 2463249196961 := by
  decide +kernel
/-- Cell 17 at j = 3625: u = 224419 + 3625*262144 = 950496419, B = 547485937426, arrivals 174/139. -/
theorem cell17_arrivals :
    iter 174 547485937426 = 1 ∧ iter 139 4927373436833 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 547485937426 ↔ P 4927373436833 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 547485937426 ≠ iter k 4927373436833 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3625: u = 93347 + 3625*524288 = 1900637347, B = 1094767111954, arrivals 197/156. -/
theorem cell18_arrivals :
    iter 197 1094767111954 = 1 ∧ iter 156 9852904007585 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1094767111954 ↔ P 9852904007585 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1094767111954 ≠ iter k 9852904007585 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3625: u = 409824419 + 3625*452984832 = 1642479840419, B = 946068388081426, arrivals 302/302. -/
theorem cell28_arrivals :
    iter 302 946068388081426 = 1 ∧ iter 302 8514615492732833 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 946068388081426 ↔ P 8514615492732833 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 296314406651. -/
theorem cell28_meet : iter 37 946068388081426 = iter 37 8514615492732833 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3625: [0, 2, 6, 10, 11, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4176082 ≠ iter k 37584737 ∧
    iter k 16708114 ≠ iter k 150373025 ∧
    iter k 267321106 ≠ iter k 2405889953 ∧
    iter k 4276317970 ≠ iter k 38486861729 ∧
    iter k 8553131794 ≠ iter k 76978186145 ∧
    iter k 17109118738 ≠ iter k 153982068641 ∧
    iter k 547485937426 ≠ iter k 4927373436833 ∧
    iter k 1094767111954 ≠ iter k 9852904007585 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3625
