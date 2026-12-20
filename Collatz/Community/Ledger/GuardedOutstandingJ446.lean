set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 446.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 446, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 446 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 446.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ446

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










/-- Cell 0 at j = 446: u = 0 + 446*2 = 892, B = 513874, arrivals 89/73. -/
theorem cell0_arrivals :
    iter 89 513874 = 1 ∧ iter 73 4624865 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 513874 ↔ P 4624865 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 88, value 2. -/
theorem cell0_meet : iter 88 513874 = iter 88 4624865 := by
  decide +kernel
/-- Cell 1 at j = 446: u = 1 + 446*4 = 1785, B = 1028242, arrivals 128/128. -/
theorem cell1_arrivals :
    iter 128 1028242 = 1 ∧ iter 128 9254177 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1028242 ↔ P 9254177 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 36, value 5798. -/
theorem cell1_meet : iter 36 1028242 = iter 36 9254177 := by
  decide +kernel
/-- Cell 2 at j = 446: u = 7 + 446*8 = 3575, B = 2059282, arrivals 156/148. -/
theorem cell2_arrivals :
    iter 156 2059282 = 1 ∧ iter 148 18533537 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2059282 ↔ P 18533537 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 155, value 2. -/
theorem cell2_meet : iter 155 2059282 = iter 155 18533537 := by
  decide +kernel
/-- Cell 3 at j = 446: u = 11 + 446*16 = 7147, B = 4116754, arrivals 130/111. -/
theorem cell3_arrivals :
    iter 130 4116754 = 1 ∧ iter 111 37050785 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4116754 ↔ P 37050785 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4116754 ≠ iter k 37050785 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 446: u = 19 + 446*32 = 14291, B = 8231698, arrivals 66/93. -/
theorem cell4_arrivals :
    iter 66 8231698 = 1 ∧ iter 93 74085281 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8231698 ↔ P 74085281 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 8231698 ≠ iter k 74085281 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 446: u = 3 + 446*64 = 28547, B = 16443154, arrivals 143/143. -/
theorem cell5_arrivals :
    iter 143 16443154 = 1 ∧ iter 143 147988385 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16443154 ↔ P 147988385 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 67, value 150518. -/
theorem cell5_meet : iter 67 16443154 = iter 67 147988385 := by
  decide +kernel
/-- Cell 6 at j = 446: u = 99 + 446*128 = 57187, B = 32939794, arrivals 114/152. -/
theorem cell6_arrivals :
    iter 114 32939794 = 1 ∧ iter 152 296458145 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32939794 ↔ P 296458145 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 151, value 2. -/
theorem cell6_meet : iter 151 32939794 = iter 151 296458145 := by
  decide +kernel
/-- Cell 7 at j = 446: u = 35 + 446*256 = 114211, B = 65785618, arrivals 99/99. -/
theorem cell7_arrivals :
    iter 99 65785618 = 1 ∧ iter 99 592070561 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65785618 ↔ P 592070561 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 76, value 3530. -/
theorem cell7_meet : iter 76 65785618 = iter 76 592070561 := by
  decide +kernel
/-- Cell 8 at j = 446: u = 419 + 446*512 = 228771, B = 131772178, arrivals 97/97. -/
theorem cell8_arrivals :
    iter 97 131772178 = 1 ∧ iter 97 1185949601 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131772178 ↔ P 1185949601 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 14841110. -/
theorem cell8_meet : iter 19 131772178 = iter 19 1185949601 := by
  decide +kernel
/-- Cell 9 at j = 446: u = 675 + 446*1024 = 457379, B = 263450386, arrivals 136/101. -/
theorem cell9_arrivals :
    iter 136 263450386 = 1 ∧ iter 101 2371053473 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263450386 ↔ P 2371053473 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 263450386 ≠ iter k 2371053473 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 446: u = 163 + 446*2048 = 913571, B = 526216978, arrivals 137/221. -/
theorem cell10_arrivals :
    iter 137 526216978 = 1 ∧ iter 221 4735952801 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 526216978 ↔ P 4735952801 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 220, value 2. -/
theorem cell10_meet : iter 220 526216978 = iter 220 4735952801 := by
  decide +kernel
/-- Cell 11 at j = 446: u = 1187 + 446*4096 = 1828003, B = 1052929810, arrivals 203/138. -/
theorem cell11_arrivals :
    iter 203 1052929810 = 1 ∧ iter 138 9476368289 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1052929810 ↔ P 9476368289 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1052929810 ≠ iter k 9476368289 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 446: u = 7331 + 446*8192 = 3660963, B = 2108714770, arrivals 158/158. -/
theorem cell12_arrivals :
    iter 158 2108714770 = 1 ∧ iter 158 18978432929 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2108714770 ↔ P 18978432929 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 73, value 11171. -/
theorem cell12_meet : iter 73 2108714770 = iter 73 18978432929 := by
  decide +kernel
/-- Cell 13 at j = 446: u = 3235 + 446*16384 = 7310499, B = 4210847506, arrivals 151/232. -/
theorem cell13_arrivals :
    iter 151 4210847506 = 1 ∧ iter 232 37897627553 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4210847506 ↔ P 37897627553 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4210847506 ≠ iter k 37897627553 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 446: u = 11427 + 446*32768 = 14625955, B = 8424550162, arrivals 106/160. -/
theorem cell14_arrivals :
    iter 106 8424550162 = 1 ∧ iter 160 75820951457 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8424550162 ↔ P 75820951457 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 159, value 2. -/
theorem cell14_meet : iter 159 8424550162 = iter 159 75820951457 := by
  decide +kernel
/-- Cell 16 at j = 446: u = 27811 + 446*131072 = 58485923, B = 33687891730, arrivals 181/162. -/
theorem cell16_arrivals :
    iter 181 33687891730 = 1 ∧ iter 162 303191025569 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33687891730 ↔ P 303191025569 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 33687891730 ≠ iter k 303191025569 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 446: u = 224419 + 446*262144 = 117140643, B = 67473010450, arrivals 144/209. -/
theorem cell17_arrivals :
    iter 144 67473010450 = 1 ∧ iter 209 607257094049 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67473010450 ↔ P 607257094049 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 67473010450 ≠ iter k 607257094049 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 446: u = 93347 + 446*524288 = 233925795, B = 134741258002, arrivals 156/210. -/
theorem cell18_arrivals :
    iter 156 134741258002 = 1 ∧ iter 210 1212671322017 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134741258002 ↔ P 1212671322017 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 209, value 2. -/
theorem cell18_meet : iter 209 134741258002 = iter 209 1212671322017 := by
  decide +kernel
/-- Cell 28 at j = 446: u = 409824419 + 446*452984832 = 202441059491, B = 116606050266898, arrivals 177/177. -/
theorem cell28_arrivals :
    iter 177 116606050266898 = 1 ∧ iter 177 1049454452402081 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116606050266898 ↔ P 1049454452402081 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 57, value 228518543. -/
theorem cell28_meet : iter 57 116606050266898 = iter 57 1049454452402081 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 446: [3, 4, 9, 11, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4116754 ≠ iter k 37050785 ∧
    iter k 8231698 ≠ iter k 74085281 ∧
    iter k 263450386 ≠ iter k 2371053473 ∧
    iter k 1052929810 ≠ iter k 9476368289 ∧
    iter k 4210847506 ≠ iter k 37897627553 ∧
    iter k 33687891730 ≠ iter k 303191025569 ∧
    iter k 67473010450 ≠ iter k 607257094049 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ446
