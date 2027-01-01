set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3524.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3524, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3524 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3524.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3524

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










/-- Cell 0 at j = 3524: u = 0 + 3524*2 = 7048, B = 4059730, arrivals 149/111. -/
theorem cell0_arrivals :
    iter 149 4059730 = 1 ∧ iter 111 36537569 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4059730 ↔ P 36537569 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 148, value 2. -/
theorem cell0_meet : iter 148 4059730 = iter 148 36537569 := by
  decide +kernel
/-- Cell 1 at j = 3524: u = 1 + 3524*4 = 14097, B = 8119954, arrivals 93/112. -/
theorem cell1_arrivals :
    iter 93 8119954 = 1 ∧ iter 112 73079585 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8119954 ↔ P 73079585 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8119954 ≠ iter k 73079585 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3524: u = 7 + 3524*8 = 28199, B = 16242706, arrivals 113/197. -/
theorem cell2_arrivals :
    iter 113 16242706 = 1 ∧ iter 197 146184353 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16242706 ↔ P 146184353 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 196, value 2. -/
theorem cell2_meet : iter 196 16242706 = iter 196 146184353 := by
  decide +kernel
/-- Cell 3 at j = 3524: u = 11 + 3524*16 = 56395, B = 32483602, arrivals 160/114. -/
theorem cell3_arrivals :
    iter 160 32483602 = 1 ∧ iter 114 292352417 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32483602 ↔ P 292352417 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 159, value 2. -/
theorem cell3_meet : iter 159 32483602 = iter 159 292352417 := by
  decide +kernel
/-- Cell 4 at j = 3524: u = 19 + 3524*32 = 112787, B = 64965394, arrivals 53/88. -/
theorem cell4_arrivals :
    iter 53 64965394 = 1 ∧ iter 88 584688545 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64965394 ↔ P 584688545 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 64965394 ≠ iter k 584688545 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3524: u = 3 + 3524*64 = 225539, B = 129910546, arrivals 181/116. -/
theorem cell5_arrivals :
    iter 181 129910546 = 1 ∧ iter 116 1169194913 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129910546 ↔ P 1169194913 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 129910546 ≠ iter k 1169194913 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3524: u = 99 + 3524*128 = 451171, B = 259874578, arrivals 98/117. -/
theorem cell6_arrivals :
    iter 98 259874578 = 1 ∧ iter 117 2338871201 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259874578 ↔ P 2338871201 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 259874578 ≠ iter k 2338871201 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3524: u = 35 + 3524*256 = 902179, B = 519655186, arrivals 164/164. -/
theorem cell7_arrivals :
    iter 164 519655186 = 1 ∧ iter 164 4676896673 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 519655186 ↔ P 4676896673 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 52024196. -/
theorem cell7_meet : iter 16 519655186 = iter 16 4676896673 := by
  decide +kernel
/-- Cell 8 at j = 3524: u = 419 + 3524*512 = 1804707, B = 1039511314, arrivals 157/157. -/
theorem cell8_arrivals :
    iter 157 1039511314 = 1 ∧ iter 157 9355601825 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1039511314 ↔ P 9355601825 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 61, value 835373. -/
theorem cell8_meet : iter 61 1039511314 = iter 61 9355601825 := by
  decide +kernel
/-- Cell 9 at j = 3524: u = 675 + 3524*1024 = 3609251, B = 2078928658, arrivals 120/93. -/
theorem cell9_arrivals :
    iter 120 2078928658 = 1 ∧ iter 93 18710357921 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2078928658 ↔ P 18710357921 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2078928658 ≠ iter k 18710357921 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3524: u = 163 + 3524*2048 = 7217315, B = 4157173522, arrivals 178/178. -/
theorem cell10_arrivals :
    iter 178 4157173522 = 1 ∧ iter 178 37414561697 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4157173522 ↔ P 37414561697 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 61, value 123734. -/
theorem cell10_meet : iter 61 4157173522 = iter 61 37414561697 := by
  decide +kernel
/-- Cell 11 at j = 3524: u = 1187 + 3524*4096 = 14435491, B = 8314842898, arrivals 141/122. -/
theorem cell11_arrivals :
    iter 141 8314842898 = 1 ∧ iter 122 74833586081 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8314842898 ↔ P 74833586081 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8314842898 ≠ iter k 74833586081 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3524: u = 7331 + 3524*8192 = 28875939, B = 16632540946, arrivals 123/218. -/
theorem cell12_arrivals :
    iter 123 16632540946 = 1 ∧ iter 218 149692868513 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16632540946 ↔ P 149692868513 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16632540946 ≠ iter k 149692868513 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3524: u = 3235 + 3524*16384 = 57740451, B = 33258499858, arrivals 189/189. -/
theorem cell13_arrivals :
    iter 189 33258499858 = 1 ∧ iter 189 299326498721 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33258499858 ↔ P 299326498721 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 165, value 692. -/
theorem cell13_meet : iter 165 33258499858 = iter 165 299326498721 := by
  decide +kernel
/-- Cell 14 at j = 3524: u = 11427 + 3524*32768 = 115485859, B = 66519854866, arrivals 182/247. -/
theorem cell14_arrivals :
    iter 182 66519854866 = 1 ∧ iter 247 598678693793 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66519854866 ↔ P 598678693793 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 66519854866 ≠ iter k 598678693793 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3524: u = 27811 + 3524*131072 = 461925539, B = 266069110546, arrivals 192/192. -/
theorem cell16_arrivals :
    iter 192 266069110546 = 1 ∧ iter 192 2394621994913 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266069110546 ↔ P 2394621994913 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 52, value 150171428. -/
theorem cell16_meet : iter 52 266069110546 = iter 52 2394621994913 := by
  decide +kernel
/-- Cell 17 at j = 3524: u = 224419 + 3524*262144 = 924019875, B = 532235448082, arrivals 128/147. -/
theorem cell17_arrivals :
    iter 128 532235448082 = 1 ∧ iter 147 4790119032737 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 532235448082 ↔ P 4790119032737 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 532235448082 ≠ iter k 4790119032737 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3524: u = 93347 + 3524*524288 = 1847684259, B = 1064266133266, arrivals 186/194. -/
theorem cell18_arrivals :
    iter 186 1064266133266 = 1 ∧ iter 194 9578395199393 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1064266133266 ↔ P 9578395199393 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 193, value 2. -/
theorem cell18_meet : iter 193 1064266133266 = iter 193 9578395199393 := by
  decide +kernel
/-- Cell 28 at j = 3524: u = 409824419 + 3524*452984832 = 1596728372387, B = 919715542494994, arrivals 229/275. -/
theorem cell28_arrivals :
    iter 229 919715542494994 = 1 ∧ iter 275 8277439882454945 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 919715542494994 ↔ P 8277439882454945 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 274, value 2. -/
theorem cell28_meet : iter 274 919715542494994 = iter 274 8277439882454945 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3524: [1, 4, 5, 6, 9, 11, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8119954 ≠ iter k 73079585 ∧
    iter k 64965394 ≠ iter k 584688545 ∧
    iter k 129910546 ≠ iter k 1169194913 ∧
    iter k 259874578 ≠ iter k 2338871201 ∧
    iter k 2078928658 ≠ iter k 18710357921 ∧
    iter k 8314842898 ≠ iter k 74833586081 ∧
    iter k 16632540946 ≠ iter k 149692868513 ∧
    iter k 66519854866 ≠ iter k 598678693793 ∧
    iter k 532235448082 ≠ iter k 4790119032737 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3524
