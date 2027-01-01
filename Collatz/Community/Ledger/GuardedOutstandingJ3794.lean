set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3794.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3794, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3794 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3794.  For the 1 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3794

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










/-- Cell 0 at j = 3794: u = 0 + 3794*2 = 7588, B = 4370770, arrivals 100/138. -/
theorem cell0_arrivals :
    iter 100 4370770 = 1 ∧ iter 138 39336929 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4370770 ↔ P 39336929 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 137, value 2. -/
theorem cell0_meet : iter 137 4370770 = iter 137 39336929 := by
  decide +kernel
/-- Cell 1 at j = 3794: u = 1 + 3794*4 = 15177, B = 8742034, arrivals 177/177. -/
theorem cell1_arrivals :
    iter 177 8742034 = 1 ∧ iter 177 78678305 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8742034 ↔ P 78678305 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 21, value 738443. -/
theorem cell1_meet : iter 21 8742034 = iter 21 78678305 := by
  decide +kernel
/-- Cell 2 at j = 3794: u = 7 + 3794*8 = 30359, B = 17486866, arrivals 178/186. -/
theorem cell2_arrivals :
    iter 178 17486866 = 1 ∧ iter 186 157381793 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17486866 ↔ P 157381793 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 185, value 2. -/
theorem cell2_meet : iter 185 17486866 = iter 185 157381793 := by
  decide +kernel
/-- Cell 3 at j = 3794: u = 11 + 3794*16 = 60715, B = 34971922, arrivals 68/179. -/
theorem cell3_arrivals :
    iter 68 34971922 = 1 ∧ iter 179 314747297 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34971922 ↔ P 314747297 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34971922 ≠ iter k 314747297 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3794: u = 19 + 3794*32 = 121427, B = 69942034, arrivals 134/134. -/
theorem cell4_arrivals :
    iter 134 69942034 = 1 ∧ iter 134 629478305 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69942034 ↔ P 629478305 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 48, value 210539. -/
theorem cell4_meet : iter 48 69942034 = iter 48 629478305 := by
  decide +kernel
/-- Cell 5 at j = 3794: u = 3 + 3794*64 = 242819, B = 139863826, arrivals 119/105. -/
theorem cell5_arrivals :
    iter 119 139863826 = 1 ∧ iter 105 1258774433 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139863826 ↔ P 1258774433 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 118, value 2. -/
theorem cell5_meet : iter 118 139863826 = iter 118 1258774433 := by
  decide +kernel
/-- Cell 6 at j = 3794: u = 99 + 3794*128 = 485731, B = 279781138, arrivals 106/152. -/
theorem cell6_arrivals :
    iter 106 279781138 = 1 ∧ iter 152 2518030241 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279781138 ↔ P 2518030241 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 151, value 2. -/
theorem cell6_meet : iter 151 279781138 = iter 151 2518030241 := by
  decide +kernel
/-- Cell 7 at j = 3794: u = 35 + 3794*256 = 971299, B = 559468306, arrivals 107/121. -/
theorem cell7_arrivals :
    iter 107 559468306 = 1 ∧ iter 121 5035214753 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 559468306 ↔ P 5035214753 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 120, value 2. -/
theorem cell7_meet : iter 120 559468306 = iter 120 5035214753 := by
  decide +kernel
/-- Cell 8 at j = 3794: u = 419 + 3794*512 = 1942947, B = 1119137554, arrivals 154/154. -/
theorem cell8_arrivals :
    iter 154 1119137554 = 1 ∧ iter 154 10072237985 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1119137554 ↔ P 10072237985 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 189067709. -/
theorem cell8_meet : iter 20 1119137554 = iter 20 10072237985 := by
  decide +kernel
/-- Cell 9 at j = 3794: u = 675 + 3794*1024 = 3885731, B = 2238181138, arrivals 193/109. -/
theorem cell9_arrivals :
    iter 193 2238181138 = 1 ∧ iter 109 20143630241 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2238181138 ↔ P 20143630241 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 192, value 2. -/
theorem cell9_meet : iter 192 2238181138 = iter 192 20143630241 := by
  decide +kernel
/-- Cell 10 at j = 3794: u = 163 + 3794*2048 = 7770275, B = 4475678482, arrivals 140/110. -/
theorem cell10_arrivals :
    iter 140 4475678482 = 1 ∧ iter 110 40281106337 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4475678482 ↔ P 40281106337 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 139, value 2. -/
theorem cell10_meet : iter 139 4475678482 = iter 139 40281106337 := by
  decide +kernel
/-- Cell 11 at j = 3794: u = 1187 + 3794*4096 = 15541411, B = 8951852818, arrivals 141/225. -/
theorem cell11_arrivals :
    iter 141 8951852818 = 1 ∧ iter 225 80566675361 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8951852818 ↔ P 80566675361 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 224, value 2. -/
theorem cell11_meet : iter 224 8951852818 = iter 224 80566675361 := by
  decide +kernel
/-- Cell 12 at j = 3794: u = 7331 + 3794*8192 = 31087779, B = 17906560786, arrivals 196/158. -/
theorem cell12_arrivals :
    iter 196 17906560786 = 1 ∧ iter 158 161159047073 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17906560786 ↔ P 161159047073 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 195, value 2. -/
theorem cell12_meet : iter 195 17906560786 = iter 195 161159047073 := by
  decide +kernel
/-- Cell 13 at j = 3794: u = 3235 + 3794*16384 = 62164131, B = 35806539538, arrivals 159/159. -/
theorem cell13_arrivals :
    iter 159 35806539538 = 1 ∧ iter 159 322258855841 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35806539538 ↔ P 322258855841 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 99, value 365006. -/
theorem cell13_meet : iter 99 35806539538 = iter 99 322258855841 := by
  decide +kernel
/-- Cell 14 at j = 3794: u = 11427 + 3794*32768 = 124333219, B = 71615934226, arrivals 263/263. -/
theorem cell14_arrivals :
    iter 263 71615934226 = 1 ∧ iter 263 644543408033 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71615934226 ↔ P 644543408033 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 48, value 215576417. -/
theorem cell14_meet : iter 48 71615934226 = iter 48 644543408033 := by
  decide +kernel
/-- Cell 16 at j = 3794: u = 27811 + 3794*131072 = 497314979, B = 286453427986, arrivals 146/200. -/
theorem cell16_arrivals :
    iter 146 286453427986 = 1 ∧ iter 200 2578080851873 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286453427986 ↔ P 2578080851873 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 199, value 2. -/
theorem cell16_meet : iter 199 286453427986 = iter 199 2578080851873 := by
  decide +kernel
/-- Cell 17 at j = 3794: u = 224419 + 3794*262144 = 994798755, B = 573004082962, arrivals 155/277. -/
theorem cell17_arrivals :
    iter 155 573004082962 = 1 ∧ iter 277 5157036746657 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 573004082962 ↔ P 5157036746657 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 276, value 2. -/
theorem cell17_meet : iter 276 573004082962 = iter 276 5157036746657 := by
  decide +kernel
/-- Cell 18 at j = 3794: u = 93347 + 3794*524288 = 1989242019, B = 1145803403026, arrivals 164/232. -/
theorem cell18_arrivals :
    iter 164 1145803403026 = 1 ∧ iter 232 10312230627233 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1145803403026 ↔ P 10312230627233 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 231, value 2. -/
theorem cell18_meet : iter 231 1145803403026 = iter 231 10312230627233 := by
  decide +kernel
/-- Cell 28 at j = 3794: u = 409824419 + 3794*452984832 = 1719034277027, B = 990163743567634, arrivals 207/305. -/
theorem cell28_arrivals :
    iter 207 990163743567634 = 1 ∧ iter 305 8911473692108705 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 990163743567634 ↔ P 8911473692108705 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 304, value 2. -/
theorem cell28_meet : iter 304 990163743567634 = iter 304 8911473692108705 := by
  decide +kernel
/-- The 1 opposite-parity cells at j = 3794: [3]. -/
theorem never_meet_cells (k : Nat) :
    iter k 34971922 ≠ iter k 314747297 :=
  cell3_never_meet k

end GuardedOutstandingJ3794
