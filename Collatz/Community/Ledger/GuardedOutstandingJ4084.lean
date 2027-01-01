set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4084.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4084, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4084 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4084.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4084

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










/-- Cell 0 at j = 4084: u = 0 + 4084*2 = 8168, B = 4704850, arrivals 116/173. -/
theorem cell0_arrivals :
    iter 116 4704850 = 1 ∧ iter 173 42343649 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4704850 ↔ P 42343649 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4704850 ≠ iter k 42343649 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4084: u = 1 + 4084*4 = 16337, B = 9410194, arrivals 117/117. -/
theorem cell1_arrivals :
    iter 117 9410194 = 1 ∧ iter 117 84691745 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9410194 ↔ P 84691745 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 72, value 2693. -/
theorem cell1_meet : iter 72 9410194 = iter 72 84691745 := by
  decide +kernel
/-- Cell 2 at j = 4084: u = 7 + 4084*8 = 32679, B = 18823186, arrivals 129/194. -/
theorem cell2_arrivals :
    iter 129 18823186 = 1 ∧ iter 194 169408673 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18823186 ↔ P 169408673 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18823186 ≠ iter k 169408673 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4084: u = 11 + 4084*16 = 65355, B = 37644562, arrivals 92/149. -/
theorem cell3_arrivals :
    iter 92 37644562 = 1 ∧ iter 149 338801057 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37644562 ↔ P 338801057 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37644562 ≠ iter k 338801057 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4084: u = 19 + 4084*32 = 130707, B = 75287314, arrivals 196/120. -/
theorem cell4_arrivals :
    iter 196 75287314 = 1 ∧ iter 120 677585825 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75287314 ↔ P 677585825 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 195, value 2. -/
theorem cell4_meet : iter 195 75287314 = iter 195 677585825 := by
  decide +kernel
/-- Cell 5 at j = 4084: u = 3 + 4084*64 = 261379, B = 150554386, arrivals 143/132. -/
theorem cell5_arrivals :
    iter 143 150554386 = 1 ∧ iter 132 1354989473 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150554386 ↔ P 1354989473 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 150554386 ≠ iter k 1354989473 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4084: u = 99 + 4084*128 = 522851, B = 301162258, arrivals 95/198. -/
theorem cell6_arrivals :
    iter 95 301162258 = 1 ∧ iter 198 2710460321 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301162258 ↔ P 2710460321 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 301162258 ≠ iter k 2710460321 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4084: u = 35 + 4084*256 = 1045539, B = 602230546, arrivals 134/134. -/
theorem cell7_arrivals :
    iter 134 602230546 = 1 ∧ iter 134 5420074913 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 602230546 ↔ P 5420074913 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 60291056. -/
theorem cell7_meet : iter 16 602230546 = iter 16 5420074913 := by
  decide +kernel
/-- Cell 8 at j = 4084: u = 419 + 4084*512 = 2091427, B = 1204662034, arrivals 127/97. -/
theorem cell8_arrivals :
    iter 127 1204662034 = 1 ∧ iter 97 10841958305 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1204662034 ↔ P 10841958305 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 126, value 2. -/
theorem cell8_meet : iter 126 1204662034 = iter 126 10841958305 := by
  decide +kernel
/-- Cell 9 at j = 4084: u = 675 + 4084*1024 = 4182691, B = 2409230098, arrivals 201/239. -/
theorem cell9_arrivals :
    iter 201 2409230098 = 1 ∧ iter 239 21683070881 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2409230098 ↔ P 21683070881 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 238, value 2. -/
theorem cell9_meet : iter 238 2409230098 = iter 238 21683070881 := by
  decide +kernel
/-- Cell 10 at j = 4084: u = 163 + 4084*2048 = 8364195, B = 4817776402, arrivals 99/126. -/
theorem cell10_arrivals :
    iter 99 4817776402 = 1 ∧ iter 126 43359987617 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4817776402 ↔ P 43359987617 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4817776402 ≠ iter k 43359987617 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4084: u = 1187 + 4084*4096 = 16729251, B = 9636048658, arrivals 184/184. -/
theorem cell11_arrivals :
    iter 184 9636048658 = 1 ∧ iter 184 86724437921 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9636048658 ↔ P 86724437921 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 101744957. -/
theorem cell11_meet : iter 24 9636048658 = iter 24 86724437921 := by
  decide +kernel
/-- Cell 12 at j = 4084: u = 7331 + 4084*8192 = 33463459, B = 19274952466, arrivals 128/158. -/
theorem cell12_arrivals :
    iter 128 19274952466 = 1 ∧ iter 158 173474572193 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19274952466 ↔ P 173474572193 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 157, value 2. -/
theorem cell12_meet : iter 157 19274952466 = iter 157 173474572193 := by
  decide +kernel
/-- Cell 13 at j = 4084: u = 3235 + 4084*16384 = 66915491, B = 38543322898, arrivals 186/186. -/
theorem cell13_arrivals :
    iter 186 38543322898 = 1 ∧ iter 186 346889906081 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38543322898 ↔ P 346889906081 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 36, value 651888245. -/
theorem cell13_meet : iter 36 38543322898 = iter 36 346889906081 := by
  decide +kernel
/-- Cell 14 at j = 4084: u = 11427 + 4084*32768 = 133835939, B = 77089500946, arrivals 149/149. -/
theorem cell14_arrivals :
    iter 149 77089500946 = 1 ∧ iter 149 693805508513 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77089500946 ↔ P 693805508513 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 111, value 46622. -/
theorem cell14_meet : iter 111 77089500946 = iter 111 693805508513 := by
  decide +kernel
/-- Cell 16 at j = 4084: u = 27811 + 4084*131072 = 535325859, B = 308347694866, arrivals 154/189. -/
theorem cell16_arrivals :
    iter 154 308347694866 = 1 ∧ iter 189 2775129253793 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308347694866 ↔ P 2775129253793 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 308347694866 ≠ iter k 2775129253793 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4084: u = 224419 + 4084*262144 = 1070820515, B = 616792616722, arrivals 136/155. -/
theorem cell17_arrivals :
    iter 136 616792616722 = 1 ∧ iter 155 5551133550497 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 616792616722 ↔ P 5551133550497 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 616792616722 ≠ iter k 5551133550497 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4084: u = 93347 + 4084*524288 = 2141285539, B = 1233380470546, arrivals 137/191. -/
theorem cell18_arrivals :
    iter 137 1233380470546 = 1 ∧ iter 191 11100424234913 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1233380470546 ↔ P 11100424234913 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 190, value 2. -/
theorem cell18_meet : iter 190 1233380470546 = iter 190 11100424234913 := by
  decide +kernel
/-- Cell 28 at j = 4084: u = 409824419 + 4084*452984832 = 1850399878307, B = 1065830329904914, arrivals 253/280. -/
theorem cell28_arrivals :
    iter 253 1065830329904914 = 1 ∧ iter 280 9592472969144225 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1065830329904914 ↔ P 9592472969144225 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1065830329904914 ≠ iter k 9592472969144225 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 4084: [0, 2, 3, 5, 6, 10, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4704850 ≠ iter k 42343649 ∧
    iter k 18823186 ≠ iter k 169408673 ∧
    iter k 37644562 ≠ iter k 338801057 ∧
    iter k 150554386 ≠ iter k 1354989473 ∧
    iter k 301162258 ≠ iter k 2710460321 ∧
    iter k 4817776402 ≠ iter k 43359987617 ∧
    iter k 308347694866 ≠ iter k 2775129253793 ∧
    iter k 616792616722 ≠ iter k 5551133550497 ∧
    iter k 1065830329904914 ≠ iter k 9592472969144225 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4084
