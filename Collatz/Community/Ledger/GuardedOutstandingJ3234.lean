set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3234.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3234, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3234 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3234.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3234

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










/-- Cell 0 at j = 3234: u = 0 + 3234*2 = 6468, B = 3725650, arrivals 106/95. -/
theorem cell0_arrivals :
    iter 106 3725650 = 1 ∧ iter 95 33530849 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3725650 ↔ P 33530849 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3725650 ≠ iter k 33530849 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3234: u = 1 + 3234*4 = 12937, B = 7451794, arrivals 96/180. -/
theorem cell1_arrivals :
    iter 96 7451794 = 1 ∧ iter 180 67066145 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7451794 ↔ P 67066145 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 179, value 2. -/
theorem cell1_meet : iter 179 7451794 = iter 179 67066145 := by
  decide +kernel
/-- Cell 2 at j = 3234: u = 7 + 3234*8 = 25879, B = 14906386, arrivals 97/62. -/
theorem cell2_arrivals :
    iter 97 14906386 = 1 ∧ iter 62 134157473 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14906386 ↔ P 134157473 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14906386 ≠ iter k 134157473 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3234: u = 11 + 3234*16 = 51755, B = 29810962, arrivals 125/136. -/
theorem cell3_arrivals :
    iter 125 29810962 = 1 ∧ iter 136 268298657 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29810962 ↔ P 268298657 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29810962 ≠ iter k 268298657 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3234: u = 19 + 3234*32 = 103507, B = 59620114, arrivals 99/99. -/
theorem cell4_arrivals :
    iter 99 59620114 = 1 ∧ iter 99 536581025 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59620114 ↔ P 536581025 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 37, value 504182. -/
theorem cell4_meet : iter 37 59620114 = iter 37 536581025 := by
  decide +kernel
/-- Cell 5 at j = 3234: u = 3 + 3234*64 = 206979, B = 119219986, arrivals 111/111. -/
theorem cell5_arrivals :
    iter 111 119219986 = 1 ∧ iter 111 1072979873 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119219986 ↔ P 1072979873 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 15105818. -/
theorem cell5_meet : iter 22 119219986 = iter 22 1072979873 := by
  decide +kernel
/-- Cell 6 at j = 3234: u = 99 + 3234*128 = 414051, B = 238493458, arrivals 101/101. -/
theorem cell6_arrivals :
    iter 101 238493458 = 1 ∧ iter 101 2146441121 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238493458 ↔ P 2146441121 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 31, value 43025825. -/
theorem cell6_meet : iter 31 238493458 = iter 31 2146441121 := by
  decide +kernel
/-- Cell 7 at j = 3234: u = 35 + 3234*256 = 827939, B = 476892946, arrivals 167/159. -/
theorem cell7_arrivals :
    iter 167 476892946 = 1 ∧ iter 159 4292036513 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 476892946 ↔ P 4292036513 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 166, value 2. -/
theorem cell7_meet : iter 166 476892946 = iter 166 4292036513 := by
  decide +kernel
/-- Cell 8 at j = 3234: u = 419 + 3234*512 = 1656227, B = 953986834, arrivals 130/141. -/
theorem cell8_arrivals :
    iter 130 953986834 = 1 ∧ iter 141 8585881505 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 953986834 ↔ P 8585881505 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 953986834 ≠ iter k 8585881505 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3234: u = 675 + 3234*1024 = 3312291, B = 1907879698, arrivals 104/104. -/
theorem cell9_arrivals :
    iter 104 1907879698 = 1 ∧ iter 104 17170917281 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1907879698 ↔ P 17170917281 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 54, value 807617. -/
theorem cell9_meet : iter 54 1907879698 = iter 54 17170917281 := by
  decide +kernel
/-- Cell 10 at j = 3234: u = 163 + 3234*2048 = 6623395, B = 3815075602, arrivals 116/124. -/
theorem cell10_arrivals :
    iter 116 3815075602 = 1 ∧ iter 124 34335680417 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3815075602 ↔ P 34335680417 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 123, value 2. -/
theorem cell10_meet : iter 123 3815075602 = iter 123 34335680417 := by
  decide +kernel
/-- Cell 11 at j = 3234: u = 1187 + 3234*4096 = 13247651, B = 7630647058, arrivals 163/125. -/
theorem cell11_arrivals :
    iter 163 7630647058 = 1 ∧ iter 125 68675823521 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7630647058 ↔ P 68675823521 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 162, value 2. -/
theorem cell11_meet : iter 162 7630647058 = iter 162 68675823521 := by
  decide +kernel
/-- Cell 12 at j = 3234: u = 7331 + 3234*8192 = 26500259, B = 15264149266, arrivals 164/134. -/
theorem cell12_arrivals :
    iter 164 15264149266 = 1 ∧ iter 134 137377343393 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15264149266 ↔ P 137377343393 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 163, value 2. -/
theorem cell12_meet : iter 163 15264149266 = iter 163 137377343393 := by
  decide +kernel
/-- Cell 13 at j = 3234: u = 3235 + 3234*16384 = 52989091, B = 30521716498, arrivals 219/187. -/
theorem cell13_arrivals :
    iter 219 30521716498 = 1 ∧ iter 187 274695448481 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30521716498 ↔ P 274695448481 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 218, value 2. -/
theorem cell13_meet : iter 218 30521716498 = iter 218 274695448481 := by
  decide +kernel
/-- Cell 14 at j = 3234: u = 11427 + 3234*32768 = 105983139, B = 61046288146, arrivals 193/166. -/
theorem cell14_arrivals :
    iter 193 61046288146 = 1 ∧ iter 166 549416593313 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61046288146 ↔ P 549416593313 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 61046288146 ≠ iter k 549416593313 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3234: u = 27811 + 3234*131072 = 423914659, B = 244174843666, arrivals 195/149. -/
theorem cell16_arrivals :
    iter 195 244174843666 = 1 ∧ iter 149 2197573592993 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244174843666 ↔ P 2197573592993 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 194, value 2. -/
theorem cell16_meet : iter 194 244174843666 = iter 194 2197573592993 := by
  decide +kernel
/-- Cell 17 at j = 3234: u = 224419 + 3234*262144 = 847998115, B = 488446914322, arrivals 196/191. -/
theorem cell17_arrivals :
    iter 196 488446914322 = 1 ∧ iter 191 4396022228897 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 488446914322 ↔ P 4396022228897 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 488446914322 ≠ iter k 4396022228897 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3234: u = 93347 + 3234*524288 = 1695640739, B = 976689065746, arrivals 197/151. -/
theorem cell18_arrivals :
    iter 197 976689065746 = 1 ∧ iter 151 8790201591713 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 976689065746 ↔ P 8790201591713 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 196, value 2. -/
theorem cell18_meet : iter 196 976689065746 = iter 196 8790201591713 := by
  decide +kernel
/-- Cell 28 at j = 3234: u = 409824419 + 3234*452984832 = 1465362771107, B = 844048956157714, arrivals 183/221. -/
theorem cell28_arrivals :
    iter 183 844048956157714 = 1 ∧ iter 221 7596440605419425 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 844048956157714 ↔ P 7596440605419425 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 220, value 2. -/
theorem cell28_meet : iter 220 844048956157714 = iter 220 7596440605419425 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3234: [0, 2, 3, 8, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3725650 ≠ iter k 33530849 ∧
    iter k 14906386 ≠ iter k 134157473 ∧
    iter k 29810962 ≠ iter k 268298657 ∧
    iter k 953986834 ≠ iter k 8585881505 ∧
    iter k 61046288146 ≠ iter k 549416593313 ∧
    iter k 488446914322 ≠ iter k 4396022228897 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3234
