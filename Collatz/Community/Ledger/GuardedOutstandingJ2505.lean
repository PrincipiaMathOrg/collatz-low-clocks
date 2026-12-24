set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2505.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2505, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2505 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2505.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2505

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










/-- Cell 0 at j = 2505: u = 0 + 2505*2 = 5010, B = 2885842, arrivals 82/101. -/
theorem cell0_arrivals :
    iter 82 2885842 = 1 ∧ iter 101 25972577 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2885842 ↔ P 25972577 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2885842 ≠ iter k 25972577 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2505: u = 1 + 2505*4 = 10021, B = 5772178, arrivals 121/121. -/
theorem cell1_arrivals :
    iter 121 5772178 = 1 ∧ iter 121 51949601 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5772178 ↔ P 51949601 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 55, value 296885. -/
theorem cell1_meet : iter 55 5772178 = iter 55 51949601 := by
  decide +kernel
/-- Cell 2 at j = 2505: u = 7 + 2505*8 = 20047, B = 11547154, arrivals 141/263. -/
theorem cell2_arrivals :
    iter 141 11547154 = 1 ∧ iter 263 103924385 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11547154 ↔ P 103924385 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 262, value 2. -/
theorem cell2_meet : iter 262 11547154 = iter 262 103924385 := by
  decide +kernel
/-- Cell 3 at j = 2505: u = 11 + 2505*16 = 40091, B = 23092498, arrivals 226/142. -/
theorem cell3_arrivals :
    iter 226 23092498 = 1 ∧ iter 142 207832481 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23092498 ↔ P 207832481 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 225, value 2. -/
theorem cell3_meet : iter 225 23092498 = iter 225 207832481 := by
  decide +kernel
/-- Cell 4 at j = 2505: u = 19 + 2505*32 = 80179, B = 46183186, arrivals 170/124. -/
theorem cell4_arrivals :
    iter 170 46183186 = 1 ∧ iter 124 415648673 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46183186 ↔ P 415648673 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 169, value 2. -/
theorem cell4_meet : iter 169 46183186 = iter 169 415648673 := by
  decide +kernel
/-- Cell 5 at j = 2505: u = 3 + 2505*64 = 160323, B = 92346130, arrivals 139/125. -/
theorem cell5_arrivals :
    iter 139 92346130 = 1 ∧ iter 125 831115169 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92346130 ↔ P 831115169 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 138, value 2. -/
theorem cell5_meet : iter 138 92346130 = iter 138 831115169 := by
  decide +kernel
/-- Cell 6 at j = 2505: u = 99 + 2505*128 = 320739, B = 184745746, arrivals 145/145. -/
theorem cell6_arrivals :
    iter 145 184745746 = 1 ∧ iter 145 1662711713 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184745746 ↔ P 1662711713 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 31211048. -/
theorem cell6_meet : iter 20 184745746 = iter 20 1662711713 := by
  decide +kernel
/-- Cell 7 at j = 2505: u = 35 + 2505*256 = 641315, B = 369397522, arrivals 127/127. -/
theorem cell7_arrivals :
    iter 127 369397522 = 1 ∧ iter 127 3324577697 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 369397522 ↔ P 3324577697 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 55472195. -/
theorem cell7_meet : iter 17 369397522 = iter 17 3324577697 := by
  decide +kernel
/-- Cell 8 at j = 2505: u = 419 + 2505*512 = 1282979, B = 738995986, arrivals 147/147. -/
theorem cell8_arrivals :
    iter 147 738995986 = 1 ∧ iter 147 6650963873 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 738995986 ↔ P 6650963873 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 41615462. -/
theorem cell8_meet : iter 20 738995986 = iter 20 6650963873 := by
  decide +kernel
/-- Cell 9 at j = 2505: u = 675 + 2505*1024 = 2565795, B = 1477898002, arrivals 94/94. -/
theorem cell9_arrivals :
    iter 94 1477898002 = 1 ∧ iter 94 13301082017 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1477898002 ↔ P 13301082017 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 41612816. -/
theorem cell9_meet : iter 21 1477898002 = iter 21 13301082017 := by
  decide +kernel
/-- Cell 10 at j = 2505: u = 163 + 2505*2048 = 5130403, B = 2955112210, arrivals 233/144. -/
theorem cell10_arrivals :
    iter 233 2955112210 = 1 ∧ iter 144 26596009889 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2955112210 ↔ P 26596009889 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2955112210 ≠ iter k 26596009889 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2505: u = 1187 + 2505*4096 = 10261667, B = 5910720274, arrivals 93/145. -/
theorem cell11_arrivals :
    iter 93 5910720274 = 1 ∧ iter 145 53196482465 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5910720274 ↔ P 53196482465 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 144, value 2. -/
theorem cell11_meet : iter 144 5910720274 = iter 144 53196482465 := by
  decide +kernel
/-- Cell 12 at j = 2505: u = 7331 + 2505*8192 = 20528291, B = 11824295698, arrivals 94/162. -/
theorem cell12_arrivals :
    iter 94 11824295698 = 1 ∧ iter 162 106418661281 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11824295698 ↔ P 106418661281 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 161, value 2. -/
theorem cell12_meet : iter 161 11824295698 = iter 161 106418661281 := by
  decide +kernel
/-- Cell 13 at j = 2505: u = 3235 + 2505*16384 = 41045155, B = 23642009362, arrivals 114/236. -/
theorem cell13_arrivals :
    iter 114 23642009362 = 1 ∧ iter 236 212778084257 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23642009362 ↔ P 212778084257 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 235, value 2. -/
theorem cell13_meet : iter 235 23642009362 = iter 235 212778084257 := by
  decide +kernel
/-- Cell 14 at j = 2505: u = 11427 + 2505*32768 = 82095267, B = 47286873874, arrivals 148/134. -/
theorem cell14_arrivals :
    iter 148 47286873874 = 1 ∧ iter 134 425581864865 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47286873874 ↔ P 425581864865 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 147, value 2. -/
theorem cell14_meet : iter 147 47286873874 = iter 147 425581864865 := by
  decide +kernel
/-- Cell 16 at j = 2505: u = 27811 + 2505*131072 = 328363171, B = 189137186578, arrivals 136/136. -/
theorem cell16_arrivals :
    iter 136 189137186578 = 1 ∧ iter 136 1702234679201 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189137186578 ↔ P 1702234679201 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 177716774. -/
theorem cell16_meet : iter 37 189137186578 = iter 37 1702234679201 := by
  decide +kernel
/-- Cell 17 at j = 2505: u = 224419 + 2505*262144 = 656895139, B = 378371600146, arrivals 183/240. -/
theorem cell17_arrivals :
    iter 183 378371600146 = 1 ∧ iter 240 3405344401313 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 378371600146 ↔ P 3405344401313 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 378371600146 ≠ iter k 3405344401313 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2505: u = 93347 + 2505*524288 = 1313434787, B = 756538437394, arrivals 241/241. -/
theorem cell18_arrivals :
    iter 241 756538437394 = 1 ∧ iter 241 6808845936545 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 756538437394 ↔ P 6808845936545 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 58, value 60046319. -/
theorem cell18_meet : iter 58 756538437394 = iter 58 6808845936545 := by
  decide +kernel
/-- Cell 28 at j = 2505: u = 409824419 + 2505*452984832 = 1135136828579, B = 653838813261586, arrivals 189/189. -/
theorem cell28_arrivals :
    iter 189 653838813261586 = 1 ∧ iter 189 5884549319354273 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 653838813261586 ↔ P 5884549319354273 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 460769211281. -/
theorem cell28_meet : iter 39 653838813261586 = iter 39 5884549319354273 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 2505: [0, 10, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2885842 ≠ iter k 25972577 ∧
    iter k 2955112210 ≠ iter k 26596009889 ∧
    iter k 378371600146 ≠ iter k 3405344401313 :=
  ⟨cell0_never_meet k, cell10_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2505
