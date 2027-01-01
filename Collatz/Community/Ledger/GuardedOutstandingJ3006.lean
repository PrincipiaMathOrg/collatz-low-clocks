set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3006.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3006, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3006 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3006.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3006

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










/-- Cell 0 at j = 3006: u = 0 + 3006*2 = 6012, B = 3462994, arrivals 152/106. -/
theorem cell0_arrivals :
    iter 152 3462994 = 1 ∧ iter 106 31166945 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3462994 ↔ P 31166945 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 151, value 2. -/
theorem cell0_meet : iter 151 3462994 = iter 151 31166945 := by
  decide +kernel
/-- Cell 1 at j = 3006: u = 1 + 3006*4 = 12025, B = 6926482, arrivals 110/80. -/
theorem cell1_arrivals :
    iter 110 6926482 = 1 ∧ iter 80 62338337 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6926482 ↔ P 62338337 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 109, value 2. -/
theorem cell1_meet : iter 109 6926482 = iter 109 62338337 := by
  decide +kernel
/-- Cell 2 at j = 3006: u = 7 + 3006*8 = 24055, B = 13855762, arrivals 146/138. -/
theorem cell2_arrivals :
    iter 146 13855762 = 1 ∧ iter 138 124701857 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13855762 ↔ P 124701857 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 145, value 2. -/
theorem cell2_meet : iter 145 13855762 = iter 145 124701857 := by
  decide +kernel
/-- Cell 3 at j = 3006: u = 11 + 3006*16 = 48107, B = 27709714, arrivals 109/109. -/
theorem cell3_arrivals :
    iter 109 27709714 = 1 ∧ iter 109 249387425 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27709714 ↔ P 249387425 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 51, value 281513. -/
theorem cell3_meet : iter 51 27709714 = iter 51 249387425 := by
  decide +kernel
/-- Cell 4 at j = 3006: u = 19 + 3006*32 = 96211, B = 55417618, arrivals 83/83. -/
theorem cell4_arrivals :
    iter 83 55417618 = 1 ∧ iter 83 498758561 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55417618 ↔ P 498758561 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 49, value 250229. -/
theorem cell4_meet : iter 49 55417618 = iter 49 498758561 := by
  decide +kernel
/-- Cell 5 at j = 3006: u = 3 + 3006*64 = 192387, B = 110814994, arrivals 111/111. -/
theorem cell5_arrivals :
    iter 111 110814994 = 1 ∧ iter 111 997334945 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110814994 ↔ P 997334945 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 45, value 2668580. -/
theorem cell5_meet : iter 45 110814994 = iter 45 997334945 := by
  decide +kernel
/-- Cell 6 at j = 3006: u = 99 + 3006*128 = 384867, B = 221683474, arrivals 150/158. -/
theorem cell6_arrivals :
    iter 150 221683474 = 1 ∧ iter 158 1995151265 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221683474 ↔ P 1995151265 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 157, value 2. -/
theorem cell6_meet : iter 157 221683474 = iter 157 1995151265 := by
  decide +kernel
/-- Cell 7 at j = 3006: u = 35 + 3006*256 = 769571, B = 443272978, arrivals 78/124. -/
theorem cell7_arrivals :
    iter 78 443272978 = 1 ∧ iter 124 3989456801 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 443272978 ↔ P 3989456801 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 123, value 2. -/
theorem cell7_meet : iter 123 443272978 = iter 123 3989456801 := by
  decide +kernel
/-- Cell 8 at j = 3006: u = 419 + 3006*512 = 1539491, B = 886746898, arrivals 79/79. -/
theorem cell8_arrivals :
    iter 79 886746898 = 1 ∧ iter 79 7980722081 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 886746898 ↔ P 7980722081 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 99871670. -/
theorem cell8_meet : iter 19 886746898 = iter 19 7980722081 := by
  decide +kernel
/-- Cell 9 at j = 3006: u = 675 + 3006*1024 = 3078819, B = 1773399826, arrivals 115/118. -/
theorem cell9_arrivals :
    iter 115 1773399826 = 1 ∧ iter 118 15960598433 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1773399826 ↔ P 15960598433 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1773399826 ≠ iter k 15960598433 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3006: u = 163 + 3006*2048 = 6156451, B = 3546115858, arrivals 146/257. -/
theorem cell10_arrivals :
    iter 146 3546115858 = 1 ∧ iter 257 31915042721 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3546115858 ↔ P 31915042721 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3546115858 ≠ iter k 31915042721 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3006: u = 1187 + 3006*4096 = 12313763, B = 7092727570, arrivals 155/155. -/
theorem cell11_arrivals :
    iter 155 7092727570 = 1 ∧ iter 155 63834548129 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7092727570 ↔ P 63834548129 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 42125951. -/
theorem cell11_meet : iter 28 7092727570 = iter 28 63834548129 := by
  decide +kernel
/-- Cell 12 at j = 3006: u = 7331 + 3006*8192 = 24632483, B = 14188310290, arrivals 148/148. -/
theorem cell12_arrivals :
    iter 148 14188310290 = 1 ∧ iter 148 127694792609 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14188310290 ↔ P 127694792609 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 57, value 6756743. -/
theorem cell12_meet : iter 57 14188310290 = iter 57 127694792609 := by
  decide +kernel
/-- Cell 13 at j = 3006: u = 3235 + 3006*16384 = 49253539, B = 28370038546, arrivals 130/157. -/
theorem cell13_arrivals :
    iter 130 28370038546 = 1 ∧ iter 157 255330346913 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28370038546 ↔ P 255330346913 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 28370038546 ≠ iter k 255330346913 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3006: u = 11427 + 3006*32768 = 98512035, B = 56742932242, arrivals 123/93. -/
theorem cell14_arrivals :
    iter 123 56742932242 = 1 ∧ iter 93 510686390177 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56742932242 ↔ P 510686390177 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 122, value 2. -/
theorem cell14_meet : iter 122 56742932242 = iter 122 510686390177 := by
  decide +kernel
/-- Cell 16 at j = 3006: u = 27811 + 3006*131072 = 394030243, B = 226961420050, arrivals 225/152. -/
theorem cell16_arrivals :
    iter 225 226961420050 = 1 ∧ iter 152 2042652780449 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226961420050 ↔ P 2042652780449 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 226961420050 ≠ iter k 2042652780449 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3006: u = 224419 + 3006*262144 = 788229283, B = 454020067090, arrivals 153/169. -/
theorem cell17_arrivals :
    iter 153 454020067090 = 1 ∧ iter 169 4086180603809 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 454020067090 ↔ P 4086180603809 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 168, value 2. -/
theorem cell17_meet : iter 168 454020067090 = iter 168 4086180603809 := by
  decide +kernel
/-- Cell 18 at j = 3006: u = 93347 + 3006*524288 = 1576103075, B = 907835371282, arrivals 162/170. -/
theorem cell18_arrivals :
    iter 162 907835371282 = 1 ∧ iter 170 8170518341537 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 907835371282 ↔ P 8170518341537 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 169, value 2. -/
theorem cell18_meet : iter 169 907835371282 = iter 169 8170518341537 := by
  decide +kernel
/-- Cell 28 at j = 3006: u = 409824419 + 3006*452984832 = 1362082229411, B = 784559364140818, arrivals 232/232. -/
theorem cell28_arrivals :
    iter 232 784559364140818 = 1 ∧ iter 232 7061034277267361 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 784559364140818 ↔ P 7061034277267361 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 55, value 6150156428. -/
theorem cell28_meet : iter 55 784559364140818 = iter 55 7061034277267361 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3006: [9, 10, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1773399826 ≠ iter k 15960598433 ∧
    iter k 3546115858 ≠ iter k 31915042721 ∧
    iter k 28370038546 ≠ iter k 255330346913 ∧
    iter k 226961420050 ≠ iter k 2042652780449 :=
  ⟨cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3006
