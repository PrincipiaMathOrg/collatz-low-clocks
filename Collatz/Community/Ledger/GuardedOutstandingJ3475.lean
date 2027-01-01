set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3475.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3475, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3475 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3475.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3475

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










/-- Cell 0 at j = 3475: u = 0 + 3475*2 = 6950, B = 4003282, arrivals 168/168. -/
theorem cell0_arrivals :
    iter 168 4003282 = 1 ∧ iter 168 36029537 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4003282 ↔ P 36029537 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 21, value 338159. -/
theorem cell0_meet : iter 21 4003282 = iter 21 36029537 := by
  decide +kernel
/-- Cell 1 at j = 3475: u = 1 + 3475*4 = 13901, B = 8007058, arrivals 66/66. -/
theorem cell1_arrivals :
    iter 66 8007058 = 1 ∧ iter 66 72063521 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8007058 ↔ P 72063521 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 27, value 95114. -/
theorem cell1_meet : iter 27 8007058 = iter 27 72063521 := by
  decide +kernel
/-- Cell 2 at j = 3475: u = 7 + 3475*8 = 27807, B = 16016914, arrivals 81/81. -/
theorem cell2_arrivals :
    iter 81 16016914 = 1 ∧ iter 81 144152225 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16016914 ↔ P 144152225 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 53, value 40682. -/
theorem cell2_meet : iter 53 16016914 = iter 53 144152225 := by
  decide +kernel
/-- Cell 3 at j = 3475: u = 11 + 3475*16 = 55611, B = 32032018, arrivals 171/171. -/
theorem cell3_arrivals :
    iter 171 32032018 = 1 ∧ iter 171 288288161 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32032018 ↔ P 288288161 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 105, value 47. -/
theorem cell3_meet : iter 105 32032018 = iter 105 288288161 := by
  decide +kernel
/-- Cell 4 at j = 3475: u = 19 + 3475*32 = 111219, B = 64062226, arrivals 99/115. -/
theorem cell4_arrivals :
    iter 99 64062226 = 1 ∧ iter 115 576560033 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64062226 ↔ P 576560033 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 114, value 2. -/
theorem cell4_meet : iter 114 64062226 = iter 114 576560033 := by
  decide +kernel
/-- Cell 5 at j = 3475: u = 3 + 3475*64 = 222403, B = 128104210, arrivals 173/84. -/
theorem cell5_arrivals :
    iter 173 128104210 = 1 ∧ iter 84 1152937889 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128104210 ↔ P 1152937889 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 128104210 ≠ iter k 1152937889 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3475: u = 99 + 3475*128 = 444899, B = 256261906, arrivals 201/174. -/
theorem cell6_arrivals :
    iter 201 256261906 = 1 ∧ iter 174 2306357153 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256261906 ↔ P 2306357153 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 256261906 ≠ iter k 2306357153 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3475: u = 35 + 3475*256 = 889635, B = 512429842, arrivals 118/118. -/
theorem cell7_arrivals :
    iter 118 512429842 = 1 ∧ iter 118 4611868577 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 512429842 ↔ P 4611868577 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 173140355. -/
theorem cell7_meet : iter 19 512429842 = iter 19 4611868577 := by
  decide +kernel
/-- Cell 8 at j = 3475: u = 419 + 3475*512 = 1779619, B = 1025060626, arrivals 87/176. -/
theorem cell8_arrivals :
    iter 87 1025060626 = 1 ∧ iter 176 9225545633 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1025060626 ↔ P 9225545633 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1025060626 ≠ iter k 9225545633 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3475: u = 675 + 3475*1024 = 3559075, B = 2050027282, arrivals 104/158. -/
theorem cell9_arrivals :
    iter 104 2050027282 = 1 ∧ iter 158 18450245537 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2050027282 ↔ P 18450245537 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 157, value 2. -/
theorem cell9_meet : iter 157 2050027282 = iter 157 18450245537 := by
  decide +kernel
/-- Cell 10 at j = 3475: u = 163 + 3475*2048 = 7116963, B = 4099370770, arrivals 178/178. -/
theorem cell10_arrivals :
    iter 178 4099370770 = 1 ∧ iter 178 36894336929 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4099370770 ↔ P 36894336929 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 49, value 2056637. -/
theorem cell10_meet : iter 49 4099370770 = iter 49 36894336929 := by
  decide +kernel
/-- Cell 11 at j = 3475: u = 1187 + 3475*4096 = 14234787, B = 8199237394, arrivals 179/122. -/
theorem cell11_arrivals :
    iter 179 8199237394 = 1 ∧ iter 122 73793136545 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8199237394 ↔ P 73793136545 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8199237394 ≠ iter k 73793136545 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3475: u = 7331 + 3475*8192 = 28474531, B = 16401329938, arrivals 91/245. -/
theorem cell12_arrivals :
    iter 91 16401329938 = 1 ∧ iter 245 147611969441 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16401329938 ↔ P 147611969441 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 244, value 2. -/
theorem cell12_meet : iter 244 16401329938 = iter 244 147611969441 := by
  decide +kernel
/-- Cell 13 at j = 3475: u = 3235 + 3475*16384 = 56937635, B = 32796077842, arrivals 208/200. -/
theorem cell13_arrivals :
    iter 208 32796077842 = 1 ∧ iter 200 295164700577 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32796077842 ↔ P 295164700577 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 207, value 2. -/
theorem cell13_meet : iter 207 32796077842 = iter 207 295164700577 := by
  decide +kernel
/-- Cell 14 at j = 3475: u = 11427 + 3475*32768 = 113880227, B = 65595010834, arrivals 82/147. -/
theorem cell14_arrivals :
    iter 82 65595010834 = 1 ∧ iter 147 590355097505 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65595010834 ↔ P 590355097505 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 65595010834 ≠ iter k 590355097505 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3475: u = 27811 + 3475*131072 = 455503011, B = 262369734418, arrivals 165/149. -/
theorem cell16_arrivals :
    iter 165 262369734418 = 1 ∧ iter 149 2361327609761 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262369734418 ↔ P 2361327609761 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 164, value 2. -/
theorem cell16_meet : iter 164 262369734418 = iter 164 2361327609761 := by
  decide +kernel
/-- Cell 17 at j = 3475: u = 224419 + 3475*262144 = 911174819, B = 524836695826, arrivals 96/223. -/
theorem cell17_arrivals :
    iter 96 524836695826 = 1 ∧ iter 223 4723530262433 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 524836695826 ↔ P 4723530262433 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 524836695826 ≠ iter k 4723530262433 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3475: u = 93347 + 3475*524288 = 1821994147, B = 1049468628754, arrivals 86/213. -/
theorem cell18_arrivals :
    iter 86 1049468628754 = 1 ∧ iter 213 9445217658785 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1049468628754 ↔ P 9445217658785 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1049468628754 ≠ iter k 9445217658785 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3475: u = 409824419 + 3475*452984832 = 1574532115619, B = 906930498596626, arrivals 118/405. -/
theorem cell28_arrivals :
    iter 118 906930498596626 = 1 ∧ iter 405 8162374487369633 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 906930498596626 ↔ P 8162374487369633 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 906930498596626 ≠ iter k 8162374487369633 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3475: [5, 6, 8, 11, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 128104210 ≠ iter k 1152937889 ∧
    iter k 256261906 ≠ iter k 2306357153 ∧
    iter k 1025060626 ≠ iter k 9225545633 ∧
    iter k 8199237394 ≠ iter k 73793136545 ∧
    iter k 65595010834 ≠ iter k 590355097505 ∧
    iter k 524836695826 ≠ iter k 4723530262433 ∧
    iter k 1049468628754 ≠ iter k 9445217658785 ∧
    iter k 906930498596626 ≠ iter k 8162374487369633 :=
  ⟨cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3475
