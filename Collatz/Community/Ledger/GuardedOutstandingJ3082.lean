set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3082.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3082, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3082 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3082.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3082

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










/-- Cell 0 at j = 3082: u = 0 + 3082*2 = 6164, B = 3550546, arrivals 82/117. -/
theorem cell0_arrivals :
    iter 82 3550546 = 1 ∧ iter 117 31954913 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3550546 ↔ P 31954913 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3550546 ≠ iter k 31954913 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3082: u = 1 + 3082*4 = 12329, B = 7101586, arrivals 61/153. -/
theorem cell1_arrivals :
    iter 61 7101586 = 1 ∧ iter 153 63914273 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7101586 ↔ P 63914273 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 152, value 2. -/
theorem cell1_meet : iter 152 7101586 = iter 152 63914273 := by
  decide +kernel
/-- Cell 2 at j = 3082: u = 7 + 3082*8 = 24663, B = 14205970, arrivals 62/154. -/
theorem cell2_arrivals :
    iter 62 14205970 = 1 ∧ iter 154 127853729 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14205970 ↔ P 127853729 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 153, value 2. -/
theorem cell2_meet : iter 153 14205970 = iter 153 127853729 := by
  decide +kernel
/-- Cell 3 at j = 3082: u = 11 + 3082*16 = 49323, B = 28410130, arrivals 147/155. -/
theorem cell3_arrivals :
    iter 147 28410130 = 1 ∧ iter 155 255691169 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28410130 ↔ P 255691169 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 154, value 2. -/
theorem cell3_meet : iter 154 28410130 = iter 154 255691169 := by
  decide +kernel
/-- Cell 4 at j = 3082: u = 19 + 3082*32 = 98643, B = 56818450, arrivals 64/148. -/
theorem cell4_arrivals :
    iter 64 56818450 = 1 ∧ iter 148 511366049 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56818450 ↔ P 511366049 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 147, value 2. -/
theorem cell4_meet : iter 147 56818450 = iter 147 511366049 := by
  decide +kernel
/-- Cell 5 at j = 3082: u = 3 + 3082*64 = 197251, B = 113616658, arrivals 122/87. -/
theorem cell5_arrivals :
    iter 122 113616658 = 1 ∧ iter 87 1022549921 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113616658 ↔ P 1022549921 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 113616658 ≠ iter k 1022549921 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3082: u = 99 + 3082*128 = 394595, B = 227286802, arrivals 120/131. -/
theorem cell6_arrivals :
    iter 120 227286802 = 1 ∧ iter 131 2045581217 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227286802 ↔ P 2045581217 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 227286802 ≠ iter k 2045581217 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3082: u = 35 + 3082*256 = 789027, B = 454479634, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 454479634 = 1 ∧ iter 151 4090316705 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 454479634 ↔ P 4090316705 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 24, value 14396258. -/
theorem cell7_meet : iter 24 454479634 = iter 24 4090316705 := by
  decide +kernel
/-- Cell 8 at j = 3082: u = 419 + 3082*512 = 1578403, B = 909160210, arrivals 174/163. -/
theorem cell8_arrivals :
    iter 174 909160210 = 1 ∧ iter 163 8182441889 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 909160210 ↔ P 8182441889 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 909160210 ≠ iter k 8182441889 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3082: u = 675 + 3082*1024 = 3156643, B = 1818226450, arrivals 91/164. -/
theorem cell9_arrivals :
    iter 91 1818226450 = 1 ∧ iter 164 16364038049 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1818226450 ↔ P 16364038049 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1818226450 ≠ iter k 16364038049 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3082: u = 163 + 3082*2048 = 6312099, B = 3635769106, arrivals 173/92. -/
theorem cell10_arrivals :
    iter 173 3635769106 = 1 ∧ iter 92 32721921953 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3635769106 ↔ P 32721921953 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3635769106 ≠ iter k 32721921953 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3082: u = 1187 + 3082*4096 = 12625059, B = 7272034066, arrivals 193/125. -/
theorem cell11_arrivals :
    iter 193 7272034066 = 1 ∧ iter 125 65448306593 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7272034066 ↔ P 65448306593 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 192, value 2. -/
theorem cell11_meet : iter 192 7272034066 = iter 192 65448306593 := by
  decide +kernel
/-- Cell 12 at j = 3082: u = 7331 + 3082*8192 = 25255075, B = 14546923282, arrivals 118/164. -/
theorem cell12_arrivals :
    iter 118 14546923282 = 1 ∧ iter 164 130922309537 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14546923282 ↔ P 130922309537 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 163, value 2. -/
theorem cell12_meet : iter 163 14546923282 = iter 163 130922309537 := by
  decide +kernel
/-- Cell 13 at j = 3082: u = 3235 + 3082*16384 = 50498723, B = 29087264530, arrivals 179/165. -/
theorem cell13_arrivals :
    iter 179 29087264530 = 1 ∧ iter 165 261785380769 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29087264530 ↔ P 261785380769 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 178, value 2. -/
theorem cell13_meet : iter 178 29087264530 = iter 178 261785380769 := by
  decide +kernel
/-- Cell 14 at j = 3082: u = 11427 + 3082*32768 = 101002403, B = 58177384210, arrivals 158/269. -/
theorem cell14_arrivals :
    iter 158 58177384210 = 1 ∧ iter 269 523596457889 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58177384210 ↔ P 523596457889 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 58177384210 ≠ iter k 523596457889 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3082: u = 27811 + 3082*131072 = 403991715, B = 232699227922, arrivals 214/179. -/
theorem cell16_arrivals :
    iter 214 232699227922 = 1 ∧ iter 179 2094293051297 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232699227922 ↔ P 2094293051297 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 232699227922 ≠ iter k 2094293051297 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3082: u = 224419 + 3082*262144 = 808152227, B = 465495682834, arrivals 169/134. -/
theorem cell17_arrivals :
    iter 169 465495682834 = 1 ∧ iter 134 4189461145505 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 465495682834 ↔ P 4189461145505 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 465495682834 ≠ iter k 4189461145505 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3082: u = 93347 + 3082*524288 = 1615948963, B = 930786602770, arrivals 132/181. -/
theorem cell18_arrivals :
    iter 132 930786602770 = 1 ∧ iter 181 8377079424929 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 930786602770 ↔ P 8377079424929 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 930786602770 ≠ iter k 8377079424929 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3082: u = 409824419 + 3082*452984832 = 1396509076643, B = 804389228146450, arrivals 178/178. -/
theorem cell28_arrivals :
    iter 178 804389228146450 = 1 ∧ iter 178 7239503053318049 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 804389228146450 ↔ P 7239503053318049 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 112, value 9008543. -/
theorem cell28_meet : iter 112 804389228146450 = iter 112 7239503053318049 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 3082: [0, 5, 6, 8, 9, 10, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3550546 ≠ iter k 31954913 ∧
    iter k 113616658 ≠ iter k 1022549921 ∧
    iter k 227286802 ≠ iter k 2045581217 ∧
    iter k 909160210 ≠ iter k 8182441889 ∧
    iter k 1818226450 ≠ iter k 16364038049 ∧
    iter k 3635769106 ≠ iter k 32721921953 ∧
    iter k 58177384210 ≠ iter k 523596457889 ∧
    iter k 232699227922 ≠ iter k 2094293051297 ∧
    iter k 465495682834 ≠ iter k 4189461145505 ∧
    iter k 930786602770 ≠ iter k 8377079424929 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3082
