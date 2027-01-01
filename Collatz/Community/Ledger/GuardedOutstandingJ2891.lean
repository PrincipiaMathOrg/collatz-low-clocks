set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2891.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2891, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2891 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2891.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2891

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










/-- Cell 0 at j = 2891: u = 0 + 2891*2 = 5782, B = 3330514, arrivals 109/79. -/
theorem cell0_arrivals :
    iter 109 3330514 = 1 ∧ iter 79 29974625 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3330514 ↔ P 29974625 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 108, value 2. -/
theorem cell0_meet : iter 108 3330514 = iter 108 29974625 := by
  decide +kernel
/-- Cell 1 at j = 2891: u = 1 + 2891*4 = 11565, B = 6661522, arrivals 110/221. -/
theorem cell1_arrivals :
    iter 110 6661522 = 1 ∧ iter 221 59953697 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6661522 ↔ P 59953697 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6661522 ≠ iter k 59953697 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2891: u = 7 + 2891*8 = 23135, B = 13325842, arrivals 111/111. -/
theorem cell2_arrivals :
    iter 111 13325842 = 1 ∧ iter 111 119932577 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13325842 ↔ P 119932577 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 82, value 911. -/
theorem cell2_meet : iter 82 13325842 = iter 82 119932577 := by
  decide +kernel
/-- Cell 3 at j = 2891: u = 11 + 2891*16 = 46267, B = 26649874, arrivals 82/82. -/
theorem cell3_arrivals :
    iter 82 26649874 = 1 ∧ iter 82 239848865 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26649874 ↔ P 239848865 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 52, value 5015. -/
theorem cell3_meet : iter 52 26649874 = iter 52 239848865 := by
  decide +kernel
/-- Cell 4 at j = 2891: u = 19 + 2891*32 = 92531, B = 53297938, arrivals 121/97. -/
theorem cell4_arrivals :
    iter 121 53297938 = 1 ∧ iter 97 479681441 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53297938 ↔ P 479681441 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 120, value 2. -/
theorem cell4_meet : iter 120 53297938 = iter 120 479681441 := by
  decide +kernel
/-- Cell 5 at j = 2891: u = 3 + 2891*64 = 185027, B = 106575634, arrivals 160/98. -/
theorem cell5_arrivals :
    iter 160 106575634 = 1 ∧ iter 98 959180705 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106575634 ↔ P 959180705 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 159, value 2. -/
theorem cell5_meet : iter 159 106575634 = iter 159 959180705 := by
  decide +kernel
/-- Cell 6 at j = 2891: u = 99 + 2891*128 = 370147, B = 213204754, arrivals 123/85. -/
theorem cell6_arrivals :
    iter 123 213204754 = 1 ∧ iter 85 1918842785 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213204754 ↔ P 1918842785 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 122, value 2. -/
theorem cell6_meet : iter 122 213204754 = iter 122 1918842785 := by
  decide +kernel
/-- Cell 7 at j = 2891: u = 35 + 2891*256 = 740131, B = 426315538, arrivals 135/200. -/
theorem cell7_arrivals :
    iter 135 426315538 = 1 ∧ iter 200 3836839841 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 426315538 ↔ P 3836839841 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 426315538 ≠ iter k 3836839841 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2891: u = 419 + 2891*512 = 1480611, B = 852832018, arrivals 255/155. -/
theorem cell8_arrivals :
    iter 255 852832018 = 1 ∧ iter 155 7675488161 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 852832018 ↔ P 7675488161 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 254, value 2. -/
theorem cell8_meet : iter 254 852832018 = iter 254 7675488161 := by
  decide +kernel
/-- Cell 9 at j = 2891: u = 675 + 2891*1024 = 2961059, B = 1705570066, arrivals 164/118. -/
theorem cell9_arrivals :
    iter 164 1705570066 = 1 ∧ iter 118 15350130593 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1705570066 ↔ P 15350130593 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 163, value 2. -/
theorem cell9_meet : iter 163 1705570066 = iter 163 15350130593 := by
  decide +kernel
/-- Cell 10 at j = 2891: u = 163 + 2891*2048 = 5920931, B = 3410456338, arrivals 89/238. -/
theorem cell10_arrivals :
    iter 89 3410456338 = 1 ∧ iter 238 30694107041 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3410456338 ↔ P 30694107041 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3410456338 ≠ iter k 30694107041 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2891: u = 1187 + 2891*4096 = 11842723, B = 6821408530, arrivals 139/139. -/
theorem cell11_arrivals :
    iter 139 6821408530 = 1 ∧ iter 139 61392676769 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6821408530 ↔ P 61392676769 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 94, value 2225153. -/
theorem cell11_meet : iter 94 6821408530 = iter 94 61392676769 := by
  decide +kernel
/-- Cell 12 at j = 2891: u = 7331 + 2891*8192 = 23690403, B = 13645672210, arrivals 232/232. -/
theorem cell12_arrivals :
    iter 232 13645672210 = 1 ∧ iter 232 122811049889 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13645672210 ↔ P 122811049889 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 38, value 173093276. -/
theorem cell12_meet : iter 38 13645672210 = iter 38 122811049889 := by
  decide +kernel
/-- Cell 13 at j = 2891: u = 3235 + 2891*16384 = 47369379, B = 27284762386, arrivals 195/206. -/
theorem cell13_arrivals :
    iter 195 27284762386 = 1 ∧ iter 206 245562861473 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27284762386 ↔ P 245562861473 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27284762386 ≠ iter k 245562861473 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2891: u = 11427 + 2891*32768 = 94743715, B = 54572379922, arrivals 161/158. -/
theorem cell14_arrivals :
    iter 161 54572379922 = 1 ∧ iter 158 491151419297 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54572379922 ↔ P 491151419297 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 54572379922 ≠ iter k 491151419297 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2891: u = 27811 + 2891*131072 = 378956963, B = 218279210770, arrivals 171/109. -/
theorem cell16_arrivals :
    iter 171 218279210770 = 1 ∧ iter 109 1964512896929 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218279210770 ↔ P 1964512896929 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 170, value 2. -/
theorem cell16_meet : iter 170 218279210770 = iter 170 1964512896929 := by
  decide +kernel
/-- Cell 17 at j = 2891: u = 224419 + 2891*262144 = 758082723, B = 436655648530, arrivals 180/180. -/
theorem cell17_arrivals :
    iter 180 436655648530 = 1 ∧ iter 180 3929900836769 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 436655648530 ↔ P 3929900836769 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 72, value 124907087. -/
theorem cell17_meet : iter 72 436655648530 = iter 72 3929900836769 := by
  decide +kernel
/-- Cell 18 at j = 2891: u = 93347 + 2891*524288 = 1515809955, B = 873106534162, arrivals 295/116. -/
theorem cell18_arrivals :
    iter 295 873106534162 = 1 ∧ iter 116 7857958807457 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 873106534162 ↔ P 7857958807457 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 873106534162 ≠ iter k 7857958807457 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2891: u = 409824419 + 2891*452984832 = 1309988973731, B = 754553648869138, arrivals 140/289. -/
theorem cell28_arrivals :
    iter 140 754553648869138 = 1 ∧ iter 289 6790982839822241 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 754553648869138 ↔ P 6790982839822241 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 754553648869138 ≠ iter k 6790982839822241 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2891: [1, 7, 10, 13, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6661522 ≠ iter k 59953697 ∧
    iter k 426315538 ≠ iter k 3836839841 ∧
    iter k 3410456338 ≠ iter k 30694107041 ∧
    iter k 27284762386 ≠ iter k 245562861473 ∧
    iter k 54572379922 ≠ iter k 491151419297 ∧
    iter k 873106534162 ≠ iter k 7857958807457 ∧
    iter k 754553648869138 ≠ iter k 6790982839822241 :=
  ⟨cell1_never_meet k, cell7_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2891
