set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 361.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 361, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 361 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 361.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ361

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










/-- Cell 0 at j = 361: u = 0 + 361*2 = 722, B = 415954, arrivals 106/179. -/
theorem cell0_arrivals :
    iter 106 415954 = 1 ∧ iter 179 3743585 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 415954 ↔ P 3743585 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 415954 ≠ iter k 3743585 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 361: u = 1 + 361*4 = 1445, B = 832402, arrivals 88/91. -/
theorem cell1_arrivals :
    iter 88 832402 = 1 ∧ iter 91 7491617 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 832402 ↔ P 7491617 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 832402 ≠ iter k 7491617 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 361: u = 7 + 361*8 = 2895, B = 1667602, arrivals 116/124. -/
theorem cell2_arrivals :
    iter 116 1667602 = 1 ∧ iter 124 15008417 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1667602 ↔ P 15008417 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 123, value 2. -/
theorem cell2_meet : iter 123 1667602 = iter 123 15008417 := by
  decide +kernel
/-- Cell 3 at j = 361: u = 11 + 361*16 = 5787, B = 3333394, arrivals 109/109. -/
theorem cell3_arrivals :
    iter 109 3333394 = 1 ∧ iter 109 30000545 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3333394 ↔ P 30000545 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 44, value 17840. -/
theorem cell3_meet : iter 44 3333394 = iter 44 30000545 := by
  decide +kernel
/-- Cell 4 at j = 361: u = 19 + 361*32 = 11571, B = 6664978, arrivals 80/80. -/
theorem cell4_arrivals :
    iter 80 6664978 = 1 ∧ iter 80 59984801 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6664978 ↔ P 59984801 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 70, value 11. -/
theorem cell4_meet : iter 70 6664978 = iter 70 59984801 := by
  decide +kernel
/-- Cell 5 at j = 361: u = 3 + 361*64 = 23107, B = 13309714, arrivals 100/146. -/
theorem cell5_arrivals :
    iter 100 13309714 = 1 ∧ iter 146 119787425 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13309714 ↔ P 119787425 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 145, value 2. -/
theorem cell5_meet : iter 145 13309714 = iter 145 119787425 := by
  decide +kernel
/-- Cell 6 at j = 361: u = 99 + 361*128 = 46307, B = 26672914, arrivals 166/96. -/
theorem cell6_arrivals :
    iter 166 26672914 = 1 ∧ iter 96 240056225 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26672914 ↔ P 240056225 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 165, value 2. -/
theorem cell6_meet : iter 165 26672914 = iter 165 240056225 := by
  decide +kernel
/-- Cell 7 at j = 361: u = 35 + 361*256 = 92451, B = 53251858, arrivals 129/129. -/
theorem cell7_arrivals :
    iter 129 53251858 = 1 ∧ iter 129 479266721 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53251858 ↔ P 479266721 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 7996799. -/
theorem cell7_meet : iter 17 53251858 = iter 17 479266721 := by
  decide +kernel
/-- Cell 8 at j = 361: u = 419 + 361*512 = 185251, B = 106704658, arrivals 114/114. -/
theorem cell8_arrivals :
    iter 114 106704658 = 1 ∧ iter 114 960341921 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106704658 ↔ P 960341921 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 6008915. -/
theorem cell8_meet : iter 20 106704658 = iter 20 960341921 := by
  decide +kernel
/-- Cell 9 at j = 361: u = 675 + 361*1024 = 370339, B = 213315346, arrivals 85/85. -/
theorem cell9_arrivals :
    iter 85 213315346 = 1 ∧ iter 85 1919838113 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213315346 ↔ P 1919838113 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 6006269. -/
theorem cell9_meet : iter 21 213315346 = iter 21 1919838113 := by
  decide +kernel
/-- Cell 10 at j = 361: u = 163 + 361*2048 = 739491, B = 425946898, arrivals 116/208. -/
theorem cell10_arrivals :
    iter 116 425946898 = 1 ∧ iter 208 3833522081 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 425946898 ↔ P 3833522081 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 207, value 2. -/
theorem cell10_meet : iter 207 425946898 = iter 207 3833522081 := by
  decide +kernel
/-- Cell 11 at j = 361: u = 1187 + 361*4096 = 1479843, B = 852389650, arrivals 101/190. -/
theorem cell11_arrivals :
    iter 101 852389650 = 1 ∧ iter 190 7671506849 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 852389650 ↔ P 7671506849 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 852389650 ≠ iter k 7671506849 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 361: u = 7331 + 361*8192 = 2964643, B = 1707634450, arrivals 102/118. -/
theorem cell12_arrivals :
    iter 102 1707634450 = 1 ∧ iter 118 15368710049 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1707634450 ↔ P 15368710049 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 117, value 2. -/
theorem cell12_meet : iter 117 1707634450 = iter 117 15368710049 := by
  decide +kernel
/-- Cell 13 at j = 361: u = 3235 + 361*16384 = 5917859, B = 3408686866, arrivals 146/103. -/
theorem cell13_arrivals :
    iter 146 3408686866 = 1 ∧ iter 103 30678181793 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3408686866 ↔ P 30678181793 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3408686866 ≠ iter k 30678181793 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 361: u = 11427 + 361*32768 = 11840675, B = 6820228882, arrivals 193/193. -/
theorem cell14_arrivals :
    iter 193 6820228882 = 1 ∧ iter 193 61382059937 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6820228882 ↔ P 61382059937 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 66, value 1541495. -/
theorem cell14_meet : iter 66 6820228882 = iter 66 61382059937 := by
  decide +kernel
/-- Cell 16 at j = 361: u = 27811 + 361*131072 = 47344803, B = 27270606610, arrivals 122/190. -/
theorem cell16_arrivals :
    iter 122 27270606610 = 1 ∧ iter 190 245435459489 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27270606610 ↔ P 245435459489 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 189, value 2. -/
theorem cell16_meet : iter 189 27270606610 = iter 189 245435459489 := by
  decide +kernel
/-- Cell 17 at j = 361: u = 224419 + 361*262144 = 94858403, B = 54638440210, arrivals 107/242. -/
theorem cell17_arrivals :
    iter 107 54638440210 = 1 ∧ iter 242 491745961889 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54638440210 ↔ P 491745961889 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 54638440210 ≠ iter k 491745961889 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 361: u = 93347 + 361*524288 = 189361315, B = 109072117522, arrivals 197/216. -/
theorem cell18_arrivals :
    iter 197 109072117522 = 1 ∧ iter 216 981649057697 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109072117522 ↔ P 981649057697 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 109072117522 ≠ iter k 981649057697 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 361: u = 409824419 + 361*452984832 = 163937348771, B = 94427912892178, arrivals 286/221. -/
theorem cell28_arrivals :
    iter 286 94427912892178 = 1 ∧ iter 221 849851216029601 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94427912892178 ↔ P 849851216029601 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 94427912892178 ≠ iter k 849851216029601 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 361: [0, 1, 11, 13, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 415954 ≠ iter k 3743585 ∧
    iter k 832402 ≠ iter k 7491617 ∧
    iter k 852389650 ≠ iter k 7671506849 ∧
    iter k 3408686866 ≠ iter k 30678181793 ∧
    iter k 54638440210 ≠ iter k 491745961889 ∧
    iter k 109072117522 ≠ iter k 981649057697 ∧
    iter k 94427912892178 ≠ iter k 849851216029601 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ361
