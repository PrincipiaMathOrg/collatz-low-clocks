set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3255.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3255, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3255 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3255.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3255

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










/-- Cell 0 at j = 3255: u = 0 + 3255*2 = 6510, B = 3749842, arrivals 106/106. -/
theorem cell0_arrivals :
    iter 106 3749842 = 1 ∧ iter 106 33748577 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3749842 ↔ P 33748577 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 32, value 9132716. -/
theorem cell0_meet : iter 32 3749842 = iter 32 33748577 := by
  decide +kernel
/-- Cell 1 at j = 3255: u = 1 + 3255*4 = 13021, B = 7500178, arrivals 91/180. -/
theorem cell1_arrivals :
    iter 91 7500178 = 1 ∧ iter 180 67501601 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7500178 ↔ P 67501601 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7500178 ≠ iter k 67501601 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3255: u = 7 + 3255*8 = 26047, B = 15003154, arrivals 143/78. -/
theorem cell2_arrivals :
    iter 143 15003154 = 1 ∧ iter 78 135028385 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15003154 ↔ P 135028385 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15003154 ≠ iter k 135028385 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3255: u = 11 + 3255*16 = 52091, B = 30004498, arrivals 190/136. -/
theorem cell3_arrivals :
    iter 190 30004498 = 1 ∧ iter 136 270040481 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30004498 ↔ P 270040481 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 189, value 2. -/
theorem cell3_meet : iter 189 30004498 = iter 189 270040481 := by
  decide +kernel
/-- Cell 4 at j = 3255: u = 19 + 3255*32 = 104179, B = 60007186, arrivals 145/145. -/
theorem cell4_arrivals :
    iter 145 60007186 = 1 ∧ iter 145 540064673 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60007186 ↔ P 540064673 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 60, value 868016. -/
theorem cell4_meet : iter 60 60007186 = iter 60 540064673 := by
  decide +kernel
/-- Cell 5 at j = 3255: u = 3 + 3255*64 = 208323, B = 119994130, arrivals 195/184. -/
theorem cell5_arrivals :
    iter 195 119994130 = 1 ∧ iter 184 1079947169 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119994130 ↔ P 1079947169 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 119994130 ≠ iter k 1079947169 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3255: u = 99 + 3255*128 = 416739, B = 240041746, arrivals 185/128. -/
theorem cell6_arrivals :
    iter 185 240041746 = 1 ∧ iter 128 2160375713 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240041746 ↔ P 2160375713 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 240041746 ≠ iter k 2160375713 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3255: u = 35 + 3255*256 = 833315, B = 479989522, arrivals 129/148. -/
theorem cell7_arrivals :
    iter 129 479989522 = 1 ∧ iter 148 4319905697 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 479989522 ↔ P 4319905697 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 479989522 ≠ iter k 4319905697 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3255: u = 419 + 3255*512 = 1666979, B = 960179986, arrivals 87/87. -/
theorem cell8_arrivals :
    iter 87 960179986 = 1 ∧ iter 87 8641619873 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 960179986 ↔ P 8641619873 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 50, value 240860. -/
theorem cell8_meet : iter 50 960179986 = iter 50 8641619873 := by
  decide +kernel
/-- Cell 9 at j = 3255: u = 675 + 3255*1024 = 3333795, B = 1920266002, arrivals 88/88. -/
theorem cell9_arrivals :
    iter 88 1920266002 = 1 ∧ iter 88 17282394017 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1920266002 ↔ P 17282394017 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 31, value 4276901. -/
theorem cell9_meet : iter 31 1920266002 = iter 31 17282394017 := by
  decide +kernel
/-- Cell 10 at j = 3255: u = 163 + 3255*2048 = 6666403, B = 3839848210, arrivals 132/154. -/
theorem cell10_arrivals :
    iter 132 3839848210 = 1 ∧ iter 154 34558633889 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3839848210 ↔ P 34558633889 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 153, value 2. -/
theorem cell10_meet : iter 153 3839848210 = iter 153 34558633889 := by
  decide +kernel
/-- Cell 11 at j = 3255: u = 1187 + 3255*4096 = 13333667, B = 7680192274, arrivals 171/190. -/
theorem cell11_arrivals :
    iter 171 7680192274 = 1 ∧ iter 190 69121730465 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7680192274 ↔ P 69121730465 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7680192274 ≠ iter k 69121730465 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3255: u = 7331 + 3255*8192 = 26672291, B = 15363239698, arrivals 88/191. -/
theorem cell12_arrivals :
    iter 88 15363239698 = 1 ∧ iter 191 138269157281 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15363239698 ↔ P 138269157281 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15363239698 ≠ iter k 138269157281 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3255: u = 3235 + 3255*16384 = 53333155, B = 30719897362, arrivals 89/135. -/
theorem cell13_arrivals :
    iter 89 30719897362 = 1 ∧ iter 135 276479076257 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30719897362 ↔ P 276479076257 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 134, value 2. -/
theorem cell13_meet : iter 134 30719897362 = iter 134 276479076257 := by
  decide +kernel
/-- Cell 14 at j = 3255: u = 11427 + 3255*32768 = 106671267, B = 61442649874, arrivals 120/155. -/
theorem cell14_arrivals :
    iter 120 61442649874 = 1 ∧ iter 155 552983848865 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61442649874 ↔ P 552983848865 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 61442649874 ≠ iter k 552983848865 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3255: u = 27811 + 3255*131072 = 426667171, B = 245760290578, arrivals 195/195. -/
theorem cell16_arrivals :
    iter 195 245760290578 = 1 ∧ iter 195 2211842615201 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245760290578 ↔ P 2211842615201 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 923683520. -/
theorem cell16_meet : iter 35 245760290578 = iter 35 2211842615201 := by
  decide +kernel
/-- Cell 17 at j = 3255: u = 224419 + 3255*262144 = 853503139, B = 491617808146, arrivals 196/261. -/
theorem cell17_arrivals :
    iter 196 491617808146 = 1 ∧ iter 261 4424560273313 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 491617808146 ↔ P 4424560273313 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 491617808146 ≠ iter k 4424560273313 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3255: u = 93347 + 3255*524288 = 1706650787, B = 983030853394, arrivals 140/197. -/
theorem cell18_arrivals :
    iter 140 983030853394 = 1 ∧ iter 197 8847277680545 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 983030853394 ↔ P 8847277680545 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 983030853394 ≠ iter k 8847277680545 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3255: u = 409824419 + 3255*452984832 = 1474875452579, B = 849528260685586, arrivals 148/148. -/
theorem cell28_arrivals :
    iter 148 849528260685586 = 1 ∧ iter 148 7645754346170273 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 849528260685586 ↔ P 7645754346170273 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 112251423449. -/
theorem cell28_meet : iter 43 849528260685586 = iter 43 7645754346170273 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 3255: [1, 2, 5, 6, 7, 11, 12, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7500178 ≠ iter k 67501601 ∧
    iter k 15003154 ≠ iter k 135028385 ∧
    iter k 119994130 ≠ iter k 1079947169 ∧
    iter k 240041746 ≠ iter k 2160375713 ∧
    iter k 479989522 ≠ iter k 4319905697 ∧
    iter k 7680192274 ≠ iter k 69121730465 ∧
    iter k 15363239698 ≠ iter k 138269157281 ∧
    iter k 61442649874 ≠ iter k 552983848865 ∧
    iter k 491617808146 ≠ iter k 4424560273313 ∧
    iter k 983030853394 ≠ iter k 8847277680545 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3255
