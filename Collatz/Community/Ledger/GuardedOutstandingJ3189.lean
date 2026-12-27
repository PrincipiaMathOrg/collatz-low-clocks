set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3189.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3189, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3189 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3189.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3189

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










/-- Cell 0 at j = 3189: u = 0 + 3189*2 = 6378, B = 3673810, arrivals 133/133. -/
theorem cell0_arrivals :
    iter 133 3673810 = 1 ∧ iter 133 33064289 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3673810 ↔ P 33064289 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 127, value 20. -/
theorem cell0_meet : iter 127 3673810 = iter 127 33064289 := by
  decide +kernel
/-- Cell 1 at j = 3189: u = 1 + 3189*4 = 12757, B = 7348114, arrivals 142/142. -/
theorem cell1_arrivals :
    iter 142 7348114 = 1 ∧ iter 142 66133025 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7348114 ↔ P 66133025 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 344. -/
theorem cell1_meet : iter 119 7348114 = iter 119 66133025 := by
  decide +kernel
/-- Cell 2 at j = 3189: u = 7 + 3189*8 = 25519, B = 14699026, arrivals 116/116. -/
theorem cell2_arrivals :
    iter 116 14699026 = 1 ∧ iter 116 132291233 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14699026 ↔ P 132291233 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 71, value 25229. -/
theorem cell2_meet : iter 71 14699026 = iter 71 132291233 := by
  decide +kernel
/-- Cell 3 at j = 3189: u = 11 + 3189*16 = 51035, B = 29396242, arrivals 136/79. -/
theorem cell3_arrivals :
    iter 136 29396242 = 1 ∧ iter 79 264566177 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29396242 ↔ P 264566177 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29396242 ≠ iter k 264566177 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3189: u = 19 + 3189*32 = 102067, B = 58790674, arrivals 175/221. -/
theorem cell4_arrivals :
    iter 175 58790674 = 1 ∧ iter 221 529116065 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58790674 ↔ P 529116065 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 220, value 2. -/
theorem cell4_meet : iter 220 58790674 = iter 220 529116065 := by
  decide +kernel
/-- Cell 5 at j = 3189: u = 3 + 3189*64 = 204099, B = 117561106, arrivals 73/138. -/
theorem cell5_arrivals :
    iter 73 117561106 = 1 ∧ iter 138 1058049953 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117561106 ↔ P 1058049953 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 117561106 ≠ iter k 1058049953 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3189: u = 99 + 3189*128 = 408291, B = 235175698, arrivals 120/120. -/
theorem cell6_arrivals :
    iter 120 235175698 = 1 ∧ iter 120 2116581281 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235175698 ↔ P 2116581281 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 97, value 119. -/
theorem cell6_meet : iter 97 235175698 = iter 97 2116581281 := by
  decide +kernel
/-- Cell 7 at j = 3189: u = 35 + 3189*256 = 816419, B = 470257426, arrivals 186/121. -/
theorem cell7_arrivals :
    iter 186 470257426 = 1 ∧ iter 121 4232316833 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 470257426 ↔ P 4232316833 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 470257426 ≠ iter k 4232316833 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3189: u = 419 + 3189*512 = 1633187, B = 940715794, arrivals 122/122. -/
theorem cell8_arrivals :
    iter 122 940715794 = 1 ∧ iter 122 8466442145 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 940715794 ↔ P 8466442145 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 30, value 12571220. -/
theorem cell8_meet : iter 30 940715794 = iter 30 8466442145 := by
  decide +kernel
/-- Cell 9 at j = 3189: u = 675 + 3189*1024 = 3266211, B = 1881337618, arrivals 123/123. -/
theorem cell9_arrivals :
    iter 123 1881337618 = 1 ∧ iter 123 16932038561 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1881337618 ↔ P 16932038561 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 55, value 1194572. -/
theorem cell9_meet : iter 55 1881337618 = iter 55 16932038561 := by
  decide +kernel
/-- Cell 10 at j = 3189: u = 163 + 3189*2048 = 6531235, B = 3761991442, arrivals 151/227. -/
theorem cell10_arrivals :
    iter 151 3761991442 = 1 ∧ iter 227 33857922977 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3761991442 ↔ P 33857922977 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 226, value 2. -/
theorem cell10_meet : iter 226 3761991442 = iter 226 33857922977 := by
  decide +kernel
/-- Cell 11 at j = 3189: u = 1187 + 3189*4096 = 13063331, B = 7524478738, arrivals 152/152. -/
theorem cell11_arrivals :
    iter 152 7524478738 = 1 ∧ iter 152 67720308641 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7524478738 ↔ P 67720308641 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 129, value 344. -/
theorem cell11_meet : iter 129 7524478738 = iter 129 67720308641 := by
  decide +kernel
/-- Cell 12 at j = 3189: u = 7331 + 3189*8192 = 26131619, B = 15051812626, arrivals 164/267. -/
theorem cell12_arrivals :
    iter 164 15051812626 = 1 ∧ iter 267 135466313633 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15051812626 ↔ P 135466313633 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15051812626 ≠ iter k 135466313633 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3189: u = 3235 + 3189*16384 = 52251811, B = 30097043218, arrivals 146/92. -/
theorem cell13_arrivals :
    iter 146 30097043218 = 1 ∧ iter 92 270873388961 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30097043218 ↔ P 270873388961 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 145, value 2. -/
theorem cell13_meet : iter 145 30097043218 = iter 145 270873388961 := by
  decide +kernel
/-- Cell 14 at j = 3189: u = 11427 + 3189*32768 = 104508579, B = 60196941586, arrivals 223/223. -/
theorem cell14_arrivals :
    iter 223 60196941586 = 1 ∧ iter 223 541772474273 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60196941586 ↔ P 541772474273 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 32, value 201109871. -/
theorem cell14_meet : iter 32 60196941586 = iter 32 541772474273 := by
  decide +kernel
/-- Cell 16 at j = 3189: u = 27811 + 3189*131072 = 418016419, B = 240777457426, arrivals 130/298. -/
theorem cell16_arrivals :
    iter 130 240777457426 = 1 ∧ iter 298 2166997116833 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240777457426 ↔ P 2166997116833 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 297, value 2. -/
theorem cell16_meet : iter 297 240777457426 = iter 297 2166997116833 := by
  decide +kernel
/-- Cell 17 at j = 3189: u = 224419 + 3189*262144 = 836201635, B = 481652141842, arrivals 158/158. -/
theorem cell17_arrivals :
    iter 158 481652141842 = 1 ∧ iter 158 4334869276577 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 481652141842 ↔ P 4334869276577 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 105, value 8525. -/
theorem cell17_meet : iter 105 481652141842 = iter 105 4334869276577 := by
  decide +kernel
/-- Cell 18 at j = 3189: u = 93347 + 3189*524288 = 1672047779, B = 963099520786, arrivals 170/319. -/
theorem cell18_arrivals :
    iter 170 963099520786 = 1 ∧ iter 319 8667895687073 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 963099520786 ↔ P 8667895687073 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 963099520786 ≠ iter k 8667895687073 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3189: u = 409824419 + 3189*452984832 = 1444978453667, B = 832307589312274, arrivals 278/278. -/
theorem cell28_arrivals :
    iter 278 832307589312274 = 1 ∧ iter 278 7490768303810465 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 832307589312274 ↔ P 7490768303810465 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 62, value 12386269082. -/
theorem cell28_meet : iter 62 832307589312274 = iter 62 7490768303810465 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3189: [3, 5, 7, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 29396242 ≠ iter k 264566177 ∧
    iter k 117561106 ≠ iter k 1058049953 ∧
    iter k 470257426 ≠ iter k 4232316833 ∧
    iter k 15051812626 ≠ iter k 135466313633 ∧
    iter k 963099520786 ≠ iter k 8667895687073 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3189
