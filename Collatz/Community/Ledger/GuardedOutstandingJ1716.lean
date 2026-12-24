set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1716.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1716, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1716 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1716.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1716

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










/-- Cell 0 at j = 1716: u = 0 + 1716*2 = 3432, B = 1976914, arrivals 102/97. -/
theorem cell0_arrivals :
    iter 102 1976914 = 1 ∧ iter 97 17792225 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1976914 ↔ P 17792225 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1976914 ≠ iter k 17792225 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1716: u = 1 + 1716*4 = 6865, B = 3954322, arrivals 114/130. -/
theorem cell1_arrivals :
    iter 114 3954322 = 1 ∧ iter 130 35588897 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3954322 ↔ P 35588897 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 129, value 2. -/
theorem cell1_meet : iter 129 3954322 = iter 129 35588897 := by
  decide +kernel
/-- Cell 2 at j = 1716: u = 7 + 1716*8 = 13735, B = 7911442, arrivals 142/226. -/
theorem cell2_arrivals :
    iter 142 7911442 = 1 ∧ iter 226 71202977 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7911442 ↔ P 71202977 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 225, value 2. -/
theorem cell2_meet : iter 225 7911442 = iter 225 71202977 := by
  decide +kernel
/-- Cell 3 at j = 1716: u = 11 + 1716*16 = 27467, B = 15821074, arrivals 132/132. -/
theorem cell3_arrivals :
    iter 132 15821074 = 1 ∧ iter 132 142389665 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15821074 ↔ P 142389665 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 71, value 27155. -/
theorem cell3_meet : iter 71 15821074 = iter 71 142389665 := by
  decide +kernel
/-- Cell 4 at j = 1716: u = 19 + 1716*32 = 54931, B = 31640338, arrivals 133/117. -/
theorem cell4_arrivals :
    iter 133 31640338 = 1 ∧ iter 117 284763041 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31640338 ↔ P 284763041 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 132, value 2. -/
theorem cell4_meet : iter 132 31640338 = iter 132 284763041 := by
  decide +kernel
/-- Cell 5 at j = 1716: u = 3 + 1716*64 = 109827, B = 63260434, arrivals 134/134. -/
theorem cell5_arrivals :
    iter 134 63260434 = 1 ∧ iter 134 569343905 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63260434 ↔ P 569343905 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 751448. -/
theorem cell5_meet : iter 27 63260434 = iter 27 569343905 := by
  decide +kernel
/-- Cell 6 at j = 1716: u = 99 + 1716*128 = 219747, B = 126574354, arrivals 89/173. -/
theorem cell6_arrivals :
    iter 89 126574354 = 1 ∧ iter 173 1139169185 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126574354 ↔ P 1139169185 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 172, value 2. -/
theorem cell6_meet : iter 172 126574354 = iter 172 1139169185 := by
  decide +kernel
/-- Cell 7 at j = 1716: u = 35 + 1716*256 = 439331, B = 253054738, arrivals 109/109. -/
theorem cell7_arrivals :
    iter 109 253054738 = 1 ∧ iter 109 2277492641 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253054738 ↔ P 2277492641 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 25334048. -/
theorem cell7_meet : iter 16 253054738 = iter 16 2277492641 := by
  decide +kernel
/-- Cell 8 at j = 1716: u = 419 + 1716*512 = 879011, B = 506310418, arrivals 137/72. -/
theorem cell8_arrivals :
    iter 137 506310418 = 1 ∧ iter 72 4556793761 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 506310418 ↔ P 4556793761 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 506310418 ≠ iter k 4556793761 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1716: u = 675 + 1716*1024 = 1757859, B = 1012526866, arrivals 138/122. -/
theorem cell9_arrivals :
    iter 138 1012526866 = 1 ∧ iter 122 9112741793 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1012526866 ↔ P 9112741793 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 137, value 2. -/
theorem cell9_meet : iter 137 1012526866 = iter 137 9112741793 := by
  decide +kernel
/-- Cell 10 at j = 1716: u = 163 + 1716*2048 = 3514531, B = 2024369938, arrivals 139/112. -/
theorem cell10_arrivals :
    iter 139 2024369938 = 1 ∧ iter 112 18219329441 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2024369938 ↔ P 18219329441 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2024369938 ≠ iter k 18219329441 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1716: u = 1187 + 1716*4096 = 7029923, B = 4049235730, arrivals 140/140. -/
theorem cell11_arrivals :
    iter 140 4049235730 = 1 ∧ iter 140 36443121569 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4049235730 ↔ P 36443121569 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 42755006. -/
theorem cell11_meet : iter 24 4049235730 = iter 24 36443121569 := by
  decide +kernel
/-- Cell 12 at j = 1716: u = 7331 + 1716*8192 = 14064803, B = 8101326610, arrivals 109/109. -/
theorem cell12_arrivals :
    iter 109 8101326610 = 1 ∧ iter 109 72911939489 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8101326610 ↔ P 72911939489 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 70, value 343325. -/
theorem cell12_meet : iter 70 8101326610 = iter 70 72911939489 := by
  decide +kernel
/-- Cell 13 at j = 1716: u = 3235 + 1716*16384 = 28118179, B = 16196071186, arrivals 207/207. -/
theorem cell13_arrivals :
    iter 207 16196071186 = 1 ∧ iter 207 145764640673 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16196071186 ↔ P 145764640673 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 76, value 868679. -/
theorem cell13_meet : iter 76 16196071186 = iter 76 145764640673 := by
  decide +kernel
/-- Cell 14 at j = 1716: u = 11427 + 1716*32768 = 56241315, B = 32394997522, arrivals 127/111. -/
theorem cell14_arrivals :
    iter 127 32394997522 = 1 ∧ iter 111 291554977697 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32394997522 ↔ P 291554977697 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 126, value 2. -/
theorem cell14_meet : iter 126 32394997522 = iter 126 291554977697 := by
  decide +kernel
/-- Cell 16 at j = 1716: u = 27811 + 1716*131072 = 224947363, B = 129569681170, arrivals 221/213. -/
theorem cell16_arrivals :
    iter 221 129569681170 = 1 ∧ iter 213 1166127130529 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129569681170 ↔ P 1166127130529 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 220, value 2. -/
theorem cell16_meet : iter 220 129569681170 = iter 220 1166127130529 := by
  decide +kernel
/-- Cell 17 at j = 1716: u = 224419 + 1716*262144 = 450063523, B = 259236589330, arrivals 114/211. -/
theorem cell17_arrivals :
    iter 114 259236589330 = 1 ∧ iter 211 2333129303969 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259236589330 ↔ P 2333129303969 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 259236589330 ≠ iter k 2333129303969 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1716: u = 93347 + 1716*524288 = 899771555, B = 518268415762, arrivals 120/177. -/
theorem cell18_arrivals :
    iter 120 518268415762 = 1 ∧ iter 177 4664415741857 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 518268415762 ↔ P 4664415741857 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 518268415762 ≠ iter k 4664415741857 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1716: u = 409824419 + 1716*452984832 = 777731796131, B = 447973514571538, arrivals 190/236. -/
theorem cell28_arrivals :
    iter 190 447973514571538 = 1 ∧ iter 236 4031761631143841 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 447973514571538 ↔ P 4031761631143841 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 235, value 2. -/
theorem cell28_meet : iter 235 447973514571538 = iter 235 4031761631143841 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1716: [0, 8, 10, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1976914 ≠ iter k 17792225 ∧
    iter k 506310418 ≠ iter k 4556793761 ∧
    iter k 2024369938 ≠ iter k 18219329441 ∧
    iter k 259236589330 ≠ iter k 2333129303969 ∧
    iter k 518268415762 ≠ iter k 4664415741857 :=
  ⟨cell0_never_meet k, cell8_never_meet k, cell10_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1716
