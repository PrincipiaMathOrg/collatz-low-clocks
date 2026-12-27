set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3356.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3356, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3356 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3356.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3356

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










/-- Cell 0 at j = 3356: u = 0 + 3356*2 = 6712, B = 3866194, arrivals 141/125. -/
theorem cell0_arrivals :
    iter 141 3866194 = 1 ∧ iter 125 34795745 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3866194 ↔ P 34795745 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 140, value 2. -/
theorem cell0_meet : iter 140 3866194 = iter 140 34795745 := by
  decide +kernel
/-- Cell 1 at j = 3356: u = 1 + 3356*4 = 13425, B = 7732882, arrivals 85/142. -/
theorem cell1_arrivals :
    iter 85 7732882 = 1 ∧ iter 142 69595937 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7732882 ↔ P 69595937 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7732882 ≠ iter k 69595937 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3356: u = 7 + 3356*8 = 26855, B = 15468562, arrivals 105/124. -/
theorem cell2_arrivals :
    iter 105 15468562 = 1 ∧ iter 124 139217057 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15468562 ↔ P 139217057 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15468562 ≠ iter k 139217057 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3356: u = 11 + 3356*16 = 53707, B = 30935314, arrivals 136/106. -/
theorem cell3_arrivals :
    iter 136 30935314 = 1 ∧ iter 106 278417825 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30935314 ↔ P 278417825 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 135, value 2. -/
theorem cell3_meet : iter 135 30935314 = iter 135 278417825 := by
  decide +kernel
/-- Cell 4 at j = 3356: u = 19 + 3356*32 = 107411, B = 61868818, arrivals 88/107. -/
theorem cell4_arrivals :
    iter 88 61868818 = 1 ∧ iter 107 556819361 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61868818 ↔ P 556819361 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 61868818 ≠ iter k 556819361 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3356: u = 3 + 3356*64 = 214787, B = 123717394, arrivals 127/146. -/
theorem cell5_arrivals :
    iter 127 123717394 = 1 ∧ iter 146 1113456545 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123717394 ↔ P 1113456545 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 123717394 ≠ iter k 1113456545 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3356: u = 99 + 3356*128 = 429667, B = 247488274, arrivals 139/128. -/
theorem cell6_arrivals :
    iter 139 247488274 = 1 ∧ iter 128 2227394465 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247488274 ↔ P 2227394465 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 247488274 ≠ iter k 2227394465 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3356: u = 35 + 3356*256 = 859171, B = 494882578, arrivals 148/148. -/
theorem cell7_arrivals :
    iter 148 494882578 = 1 ∧ iter 148 4453943201 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 494882578 ↔ P 4453943201 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 49544138. -/
theorem cell7_meet : iter 16 494882578 = iter 16 4453943201 := by
  decide +kernel
/-- Cell 8 at j = 3356: u = 419 + 3356*512 = 1718691, B = 989966098, arrivals 130/141. -/
theorem cell8_arrivals :
    iter 130 989966098 = 1 ∧ iter 141 8909694881 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 989966098 ↔ P 8909694881 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 989966098 ≠ iter k 8909694881 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3356: u = 675 + 3356*1024 = 3437219, B = 1979838226, arrivals 112/112. -/
theorem cell9_arrivals :
    iter 112 1979838226 = 1 ∧ iter 112 17818544033 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1979838226 ↔ P 17818544033 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 17638328. -/
theorem cell9_meet : iter 29 1979838226 = iter 29 17818544033 := by
  decide +kernel
/-- Cell 10 at j = 3356: u = 163 + 3356*2048 = 6873251, B = 3958992658, arrivals 94/135. -/
theorem cell10_arrivals :
    iter 94 3958992658 = 1 ∧ iter 135 35630933921 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3958992658 ↔ P 35630933921 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3958992658 ≠ iter k 35630933921 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3356: u = 1187 + 3356*4096 = 13747363, B = 7918481170, arrivals 247/133. -/
theorem cell11_arrivals :
    iter 247 7918481170 = 1 ∧ iter 133 71266330529 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7918481170 ↔ P 71266330529 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 246, value 2. -/
theorem cell11_meet : iter 246 7918481170 = iter 246 71266330529 := by
  decide +kernel
/-- Cell 12 at j = 3356: u = 7331 + 3356*8192 = 27499683, B = 15839817490, arrivals 191/134. -/
theorem cell12_arrivals :
    iter 191 15839817490 = 1 ∧ iter 134 142558357409 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15839817490 ↔ P 142558357409 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15839817490 ≠ iter k 142558357409 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3356: u = 3235 + 3356*16384 = 54987939, B = 31673052946, arrivals 138/138. -/
theorem cell13_arrivals :
    iter 138 31673052946 = 1 ∧ iter 138 285057476513 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31673052946 ↔ P 285057476513 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 81, value 4300058. -/
theorem cell13_meet : iter 81 31673052946 = iter 81 285057476513 := by
  decide +kernel
/-- Cell 14 at j = 3356: u = 11427 + 3356*32768 = 109980835, B = 63348961042, arrivals 239/239. -/
theorem cell14_arrivals :
    iter 239 63348961042 = 1 ∧ iter 239 570140649377 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63348961042 ↔ P 570140649377 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 74, value 1510103. -/
theorem cell14_meet : iter 74 63348961042 = iter 74 570140649377 := by
  decide +kernel
/-- Cell 16 at j = 3356: u = 27811 + 3356*131072 = 439905443, B = 253385535250, arrivals 141/138. -/
theorem cell16_arrivals :
    iter 141 253385535250 = 1 ∧ iter 138 2280469817249 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253385535250 ↔ P 2280469817249 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 253385535250 ≠ iter k 2280469817249 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3356: u = 224419 + 3356*262144 = 879979683, B = 506868297490, arrivals 150/215. -/
theorem cell17_arrivals :
    iter 150 506868297490 = 1 ∧ iter 215 4561814677409 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 506868297490 ↔ P 4561814677409 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 506868297490 ≠ iter k 4561814677409 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3356: u = 93347 + 3356*524288 = 1759603875, B = 1013531832082, arrivals 140/197. -/
theorem cell18_arrivals :
    iter 140 1013531832082 = 1 ∧ iter 197 9121786488737 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1013531832082 ↔ P 9121786488737 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1013531832082 ≠ iter k 9121786488737 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3356: u = 409824419 + 3356*452984832 = 1520626920611, B = 875881106272018, arrivals 221/148. -/
theorem cell28_arrivals :
    iter 221 875881106272018 = 1 ∧ iter 148 7882929956448161 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 875881106272018 ↔ P 7882929956448161 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 875881106272018 ≠ iter k 7882929956448161 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 12 opposite-parity cells at j = 3356: [1, 2, 4, 5, 6, 8, 10, 12, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7732882 ≠ iter k 69595937 ∧
    iter k 15468562 ≠ iter k 139217057 ∧
    iter k 61868818 ≠ iter k 556819361 ∧
    iter k 123717394 ≠ iter k 1113456545 ∧
    iter k 247488274 ≠ iter k 2227394465 ∧
    iter k 989966098 ≠ iter k 8909694881 ∧
    iter k 3958992658 ≠ iter k 35630933921 ∧
    iter k 15839817490 ≠ iter k 142558357409 ∧
    iter k 253385535250 ≠ iter k 2280469817249 ∧
    iter k 506868297490 ≠ iter k 4561814677409 ∧
    iter k 1013531832082 ≠ iter k 9121786488737 ∧
    iter k 875881106272018 ≠ iter k 7882929956448161 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3356
