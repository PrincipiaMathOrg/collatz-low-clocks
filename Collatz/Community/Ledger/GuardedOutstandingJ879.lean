set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 879.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 879, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 879 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 879.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ879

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










/-- Cell 0 at j = 879: u = 0 + 879*2 = 1758, B = 1012690, arrivals 93/128. -/
theorem cell0_arrivals :
    iter 93 1012690 = 1 ∧ iter 128 9114209 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1012690 ↔ P 9114209 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1012690 ≠ iter k 9114209 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 879: u = 1 + 879*4 = 3517, B = 2025874, arrivals 59/121. -/
theorem cell1_arrivals :
    iter 59 2025874 = 1 ∧ iter 121 18232865 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2025874 ↔ P 18232865 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 120, value 2. -/
theorem cell1_meet : iter 120 2025874 = iter 120 18232865 := by
  decide +kernel
/-- Cell 2 at j = 879: u = 7 + 879*8 = 7039, B = 4054546, arrivals 176/60. -/
theorem cell2_arrivals :
    iter 176 4054546 = 1 ∧ iter 60 36490913 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4054546 ↔ P 36490913 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 175, value 2. -/
theorem cell2_meet : iter 175 4054546 = iter 175 36490913 := by
  decide +kernel
/-- Cell 3 at j = 879: u = 11 + 879*16 = 14075, B = 8107282, arrivals 77/93. -/
theorem cell3_arrivals :
    iter 77 8107282 = 1 ∧ iter 93 72965537 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8107282 ↔ P 72965537 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 92, value 2. -/
theorem cell3_meet : iter 92 8107282 = iter 92 72965537 := by
  decide +kernel
/-- Cell 4 at j = 879: u = 19 + 879*32 = 28147, B = 16212754, arrivals 151/162. -/
theorem cell4_arrivals :
    iter 151 16212754 = 1 ∧ iter 162 145914785 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16212754 ↔ P 145914785 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 16212754 ≠ iter k 145914785 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 879: u = 3 + 879*64 = 56259, B = 32405266, arrivals 114/171. -/
theorem cell5_arrivals :
    iter 114 32405266 = 1 ∧ iter 171 291647393 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32405266 ↔ P 291647393 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 32405266 ≠ iter k 291647393 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 879: u = 99 + 879*128 = 112611, B = 64864018, arrivals 180/64. -/
theorem cell6_arrivals :
    iter 180 64864018 = 1 ∧ iter 64 583776161 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64864018 ↔ P 583776161 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 179, value 2. -/
theorem cell6_meet : iter 179 64864018 = iter 179 583776161 := by
  decide +kernel
/-- Cell 7 at j = 879: u = 35 + 879*256 = 225059, B = 129634066, arrivals 146/146. -/
theorem cell7_arrivals :
    iter 146 129634066 = 1 ∧ iter 146 1166706593 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129634066 ↔ P 1166706593 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 29200601. -/
theorem cell7_meet : iter 18 129634066 = iter 18 1166706593 := by
  decide +kernel
/-- Cell 8 at j = 879: u = 419 + 879*512 = 450467, B = 259469074, arrivals 136/150. -/
theorem cell8_arrivals :
    iter 136 259469074 = 1 ∧ iter 150 2335221665 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259469074 ↔ P 2335221665 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 149, value 2. -/
theorem cell8_meet : iter 149 259469074 = iter 149 2335221665 := by
  decide +kernel
/-- Cell 9 at j = 879: u = 675 + 879*1024 = 900771, B = 518844178, arrivals 99/118. -/
theorem cell9_arrivals :
    iter 99 518844178 = 1 ∧ iter 118 4669597601 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 518844178 ↔ P 4669597601 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 518844178 ≠ iter k 4669597601 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 879: u = 163 + 879*2048 = 1800355, B = 1037004562, arrivals 130/138. -/
theorem cell10_arrivals :
    iter 130 1037004562 = 1 ∧ iter 138 9333041057 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1037004562 ↔ P 9333041057 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 137, value 2. -/
theorem cell10_meet : iter 137 1037004562 = iter 137 9333041057 := by
  decide +kernel
/-- Cell 11 at j = 879: u = 1187 + 879*4096 = 3601571, B = 2074504978, arrivals 104/139. -/
theorem cell11_arrivals :
    iter 104 2074504978 = 1 ∧ iter 139 18670544801 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2074504978 ↔ P 18670544801 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2074504978 ≠ iter k 18670544801 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 879: u = 7331 + 879*8192 = 7208099, B = 4151865106, arrivals 170/105. -/
theorem cell12_arrivals :
    iter 170 4151865106 = 1 ∧ iter 105 37366785953 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4151865106 ↔ P 37366785953 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4151865106 ≠ iter k 37366785953 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 879: u = 3235 + 879*16384 = 14404771, B = 8297148178, arrivals 198/103. -/
theorem cell13_arrivals :
    iter 198 8297148178 = 1 ∧ iter 103 74674333601 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8297148178 ↔ P 74674333601 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 8297148178 ≠ iter k 74674333601 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 879: u = 11427 + 879*32768 = 28814499, B = 16597151506, arrivals 88/291. -/
theorem cell14_arrivals :
    iter 88 16597151506 = 1 ∧ iter 291 149374363553 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16597151506 ↔ P 149374363553 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 16597151506 ≠ iter k 149374363553 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 879: u = 27811 + 879*131072 = 115240099, B = 66378297106, arrivals 144/144. -/
theorem cell16_arrivals :
    iter 144 66378297106 = 1 ∧ iter 144 597404673953 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66378297106 ↔ P 597404673953 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 44, value 13156229. -/
theorem cell16_meet : iter 44 66378297106 = iter 44 597404673953 := by
  decide +kernel
/-- Cell 17 at j = 879: u = 224419 + 879*262144 = 230648995, B = 132853821202, arrivals 164/145. -/
theorem cell17_arrivals :
    iter 164 132853821202 = 1 ∧ iter 145 1195684390817 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132853821202 ↔ P 1195684390817 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 132853821202 ≠ iter k 1195684390817 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 879: u = 93347 + 879*524288 = 460942499, B = 265502879506, arrivals 138/149. -/
theorem cell18_arrivals :
    iter 138 265502879506 = 1 ∧ iter 149 2389525915553 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265502879506 ↔ P 2389525915553 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 265502879506 ≠ iter k 2389525915553 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 879: u = 409824419 + 879*452984832 = 398583491747, B = 229584091246354, arrivals 281/181. -/
theorem cell28_arrivals :
    iter 281 229584091246354 = 1 ∧ iter 181 2066256821217185 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229584091246354 ↔ P 2066256821217185 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 280, value 2. -/
theorem cell28_meet : iter 280 229584091246354 = iter 280 2066256821217185 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 879: [0, 4, 5, 9, 11, 12, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1012690 ≠ iter k 9114209 ∧
    iter k 16212754 ≠ iter k 145914785 ∧
    iter k 32405266 ≠ iter k 291647393 ∧
    iter k 518844178 ≠ iter k 4669597601 ∧
    iter k 2074504978 ≠ iter k 18670544801 ∧
    iter k 4151865106 ≠ iter k 37366785953 ∧
    iter k 8297148178 ≠ iter k 74674333601 ∧
    iter k 16597151506 ≠ iter k 149374363553 ∧
    iter k 132853821202 ≠ iter k 1195684390817 ∧
    iter k 265502879506 ≠ iter k 2389525915553 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ879
