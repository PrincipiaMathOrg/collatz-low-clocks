set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 730.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 730, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 730 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 730.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ730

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










/-- Cell 0 at j = 730: u = 0 + 730*2 = 1460, B = 841042, arrivals 199/134. -/
theorem cell0_arrivals :
    iter 199 841042 = 1 ∧ iter 134 7569377 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 841042 ↔ P 7569377 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 841042 ≠ iter k 7569377 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 730: u = 1 + 730*4 = 2921, B = 1682578, arrivals 89/157. -/
theorem cell1_arrivals :
    iter 89 1682578 = 1 ∧ iter 157 15143201 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1682578 ↔ P 15143201 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 156, value 2. -/
theorem cell1_meet : iter 156 1682578 = iter 156 15143201 := by
  decide +kernel
/-- Cell 2 at j = 730: u = 7 + 730*8 = 5847, B = 3367954, arrivals 60/136. -/
theorem cell2_arrivals :
    iter 60 3367954 = 1 ∧ iter 136 30311585 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3367954 ↔ P 30311585 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 135, value 2. -/
theorem cell2_meet : iter 135 3367954 = iter 135 30311585 := by
  decide +kernel
/-- Cell 3 at j = 730: u = 11 + 730*16 = 11691, B = 6734098, arrivals 107/107. -/
theorem cell3_arrivals :
    iter 107 6734098 = 1 ∧ iter 107 60606881 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6734098 ↔ P 60606881 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 65, value 27398. -/
theorem cell3_meet : iter 65 6734098 = iter 65 60606881 := by
  decide +kernel
/-- Cell 4 at j = 730: u = 19 + 730*32 = 23379, B = 13466386, arrivals 76/108. -/
theorem cell4_arrivals :
    iter 76 13466386 = 1 ∧ iter 108 121197473 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13466386 ↔ P 121197473 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 107, value 2. -/
theorem cell4_meet : iter 107 13466386 = iter 107 121197473 := by
  decide +kernel
/-- Cell 5 at j = 730: u = 3 + 730*64 = 46723, B = 26912530, arrivals 82/158. -/
theorem cell5_arrivals :
    iter 82 26912530 = 1 ∧ iter 158 242212769 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26912530 ↔ P 242212769 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 157, value 2. -/
theorem cell5_meet : iter 157 26912530 = iter 157 242212769 := by
  decide +kernel
/-- Cell 6 at j = 730: u = 99 + 730*128 = 93539, B = 53878546, arrivals 78/213. -/
theorem cell6_arrivals :
    iter 78 53878546 = 1 ∧ iter 213 484906913 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53878546 ↔ P 484906913 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 53878546 ≠ iter k 484906913 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 730: u = 35 + 730*256 = 186915, B = 107663122, arrivals 163/79. -/
theorem cell7_arrivals :
    iter 163 107663122 = 1 ∧ iter 79 968968097 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107663122 ↔ P 968968097 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 162, value 2. -/
theorem cell7_meet : iter 162 107663122 = iter 162 968968097 := by
  decide +kernel
/-- Cell 8 at j = 730: u = 419 + 730*512 = 374179, B = 215527186, arrivals 164/80. -/
theorem cell8_arrivals :
    iter 164 215527186 = 1 ∧ iter 80 1939744673 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215527186 ↔ P 1939744673 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 163, value 2. -/
theorem cell8_meet : iter 163 215527186 = iter 163 1939744673 := by
  decide +kernel
/-- Cell 9 at j = 730: u = 675 + 730*1024 = 748195, B = 430960402, arrivals 170/113. -/
theorem cell9_arrivals :
    iter 170 430960402 = 1 ∧ iter 113 3878643617 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 430960402 ↔ P 3878643617 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 430960402 ≠ iter k 3878643617 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 730: u = 163 + 730*2048 = 1495203, B = 861237010, arrivals 82/114. -/
theorem cell10_arrivals :
    iter 82 861237010 = 1 ∧ iter 114 7751133089 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 861237010 ↔ P 7751133089 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 113, value 2. -/
theorem cell10_meet : iter 113 861237010 = iter 113 7751133089 := by
  decide +kernel
/-- Cell 11 at j = 730: u = 1187 + 730*4096 = 2991267, B = 1722969874, arrivals 172/107. -/
theorem cell11_arrivals :
    iter 172 1722969874 = 1 ∧ iter 107 15506728865 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1722969874 ↔ P 15506728865 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1722969874 ≠ iter k 15506728865 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 730: u = 7331 + 730*8192 = 5987491, B = 3448794898, arrivals 116/116. -/
theorem cell12_arrivals :
    iter 116 3448794898 = 1 ∧ iter 116 31039154081 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3448794898 ↔ P 31039154081 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 71, value 73082. -/
theorem cell12_meet : iter 71 3448794898 = iter 71 31039154081 := by
  decide +kernel
/-- Cell 13 at j = 730: u = 3235 + 730*16384 = 11963555, B = 6891007762, arrivals 109/193. -/
theorem cell13_arrivals :
    iter 109 6891007762 = 1 ∧ iter 193 62019069857 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6891007762 ↔ P 62019069857 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 192, value 2. -/
theorem cell13_meet : iter 192 6891007762 = iter 192 62019069857 := by
  decide +kernel
/-- Cell 14 at j = 730: u = 11427 + 730*32768 = 23932067, B = 13784870674, arrivals 86/156. -/
theorem cell14_arrivals :
    iter 86 13784870674 = 1 ∧ iter 156 124063836065 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13784870674 ↔ P 124063836065 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 155, value 2. -/
theorem cell14_meet : iter 155 13784870674 = iter 155 124063836065 := by
  decide +kernel
/-- Cell 16 at j = 730: u = 27811 + 730*131072 = 95710371, B = 55129173778, arrivals 172/123. -/
theorem cell16_arrivals :
    iter 172 55129173778 = 1 ∧ iter 123 496162564001 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55129173778 ↔ P 496162564001 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 55129173778 ≠ iter k 496162564001 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 730: u = 224419 + 730*262144 = 191589539, B = 110355574546, arrivals 121/170. -/
theorem cell17_arrivals :
    iter 121 110355574546 = 1 ∧ iter 170 993200170913 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110355574546 ↔ P 993200170913 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 110355574546 ≠ iter k 993200170913 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 730: u = 93347 + 730*524288 = 382823587, B = 220506386194, arrivals 114/190. -/
theorem cell18_arrivals :
    iter 114 220506386194 = 1 ∧ iter 190 1984557475745 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220506386194 ↔ P 1984557475745 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 189, value 2. -/
theorem cell18_meet : iter 189 220506386194 = iter 189 1984557475745 := by
  decide +kernel
/-- Cell 28 at j = 730: u = 409824419 + 730*452984832 = 331088751779, B = 190707121024786, arrivals 176/268. -/
theorem cell28_arrivals :
    iter 176 190707121024786 = 1 ∧ iter 268 1716364089223073 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190707121024786 ↔ P 1716364089223073 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 267, value 2. -/
theorem cell28_meet : iter 267 190707121024786 = iter 267 1716364089223073 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 730: [0, 6, 9, 11, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 841042 ≠ iter k 7569377 ∧
    iter k 53878546 ≠ iter k 484906913 ∧
    iter k 430960402 ≠ iter k 3878643617 ∧
    iter k 1722969874 ≠ iter k 15506728865 ∧
    iter k 55129173778 ≠ iter k 496162564001 ∧
    iter k 110355574546 ≠ iter k 993200170913 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ730
