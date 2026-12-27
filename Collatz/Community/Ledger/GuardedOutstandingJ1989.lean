set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1989.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1989, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1989 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1989.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1989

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










/-- Cell 0 at j = 1989: u = 0 + 1989*2 = 3978, B = 2291410, arrivals 88/129. -/
theorem cell0_arrivals :
    iter 88 2291410 = 1 ∧ iter 129 20622689 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2291410 ↔ P 20622689 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2291410 ≠ iter k 20622689 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1989: u = 1 + 1989*4 = 7957, B = 4583314, arrivals 108/127. -/
theorem cell1_arrivals :
    iter 108 4583314 = 1 ∧ iter 127 41249825 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4583314 ↔ P 41249825 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4583314 ≠ iter k 41249825 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1989: u = 7 + 1989*8 = 15919, B = 9169426, arrivals 90/128. -/
theorem cell2_arrivals :
    iter 90 9169426 = 1 ∧ iter 128 82524833 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9169426 ↔ P 82524833 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 127, value 2. -/
theorem cell2_meet : iter 127 9169426 = iter 127 82524833 := by
  decide +kernel
/-- Cell 3 at j = 1989: u = 11 + 1989*16 = 31835, B = 18337042, arrivals 140/140. -/
theorem cell3_arrivals :
    iter 140 18337042 = 1 ∧ iter 140 165033377 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18337042 ↔ P 165033377 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 74, value 3935. -/
theorem cell3_meet : iter 74 18337042 = iter 74 165033377 := by
  decide +kernel
/-- Cell 4 at j = 1989: u = 19 + 1989*32 = 63667, B = 36672274, arrivals 92/141. -/
theorem cell4_arrivals :
    iter 92 36672274 = 1 ∧ iter 141 330050465 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36672274 ↔ P 330050465 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 36672274 ≠ iter k 330050465 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1989: u = 3 + 1989*64 = 127299, B = 73324306, arrivals 134/134. -/
theorem cell5_arrivals :
    iter 134 73324306 = 1 ∧ iter 134 659918753 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73324306 ↔ P 659918753 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 65, value 2684765. -/
theorem cell5_meet : iter 65 73324306 = iter 65 659918753 := by
  decide +kernel
/-- Cell 6 at j = 1989: u = 99 + 1989*128 = 254691, B = 146702098, arrivals 78/189. -/
theorem cell6_arrivals :
    iter 78 146702098 = 1 ∧ iter 189 1320318881 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146702098 ↔ P 1320318881 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 146702098 ≠ iter k 1320318881 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1989: u = 35 + 1989*256 = 509219, B = 293310226, arrivals 95/190. -/
theorem cell7_arrivals :
    iter 95 293310226 = 1 ∧ iter 190 2639792033 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293310226 ↔ P 2639792033 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 293310226 ≠ iter k 2639792033 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1989: u = 419 + 1989*512 = 1018787, B = 586821394, arrivals 96/96. -/
theorem cell8_arrivals :
    iter 96 586821394 = 1 ∧ iter 96 5281392545 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 586821394 ↔ P 5281392545 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 44, value 116309. -/
theorem cell8_meet : iter 44 586821394 = iter 44 5281392545 := by
  decide +kernel
/-- Cell 9 at j = 1989: u = 675 + 1989*1024 = 2037411, B = 1173548818, arrivals 135/135. -/
theorem cell9_arrivals :
    iter 135 1173548818 = 1 ∧ iter 135 10561939361 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1173548818 ↔ P 10561939361 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 45, value 1046693. -/
theorem cell9_meet : iter 45 1173548818 = iter 45 10561939361 := by
  decide +kernel
/-- Cell 10 at j = 1989: u = 163 + 1989*2048 = 4073635, B = 2346413842, arrivals 247/220. -/
theorem cell10_arrivals :
    iter 247 2346413842 = 1 ∧ iter 220 21117724577 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2346413842 ↔ P 21117724577 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2346413842 ≠ iter k 21117724577 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1989: u = 1187 + 1989*4096 = 8148131, B = 4693323538, arrivals 202/148. -/
theorem cell11_arrivals :
    iter 202 4693323538 = 1 ∧ iter 148 42239911841 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4693323538 ↔ P 42239911841 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 201, value 2. -/
theorem cell11_meet : iter 201 4693323538 = iter 201 42239911841 := by
  decide +kernel
/-- Cell 12 at j = 1989: u = 7331 + 1989*8192 = 16301219, B = 9389502226, arrivals 203/287. -/
theorem cell12_arrivals :
    iter 203 9389502226 = 1 ∧ iter 287 84505520033 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9389502226 ↔ P 84505520033 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 286, value 2. -/
theorem cell12_meet : iter 286 9389502226 = iter 286 84505520033 := by
  decide +kernel
/-- Cell 13 at j = 1989: u = 3235 + 1989*16384 = 32591011, B = 18772422418, arrivals 158/158. -/
theorem cell13_arrivals :
    iter 158 18772422418 = 1 ∧ iter 158 168951801761 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18772422418 ↔ P 168951801761 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 36, value 11759276. -/
theorem cell13_meet : iter 36 18772422418 = iter 36 168951801761 := by
  decide +kernel
/-- Cell 14 at j = 1989: u = 11427 + 1989*32768 = 65186979, B = 37547699986, arrivals 197/151. -/
theorem cell14_arrivals :
    iter 197 37547699986 = 1 ∧ iter 151 337929299873 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37547699986 ↔ P 337929299873 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 196, value 2. -/
theorem cell14_meet : iter 196 37547699986 = iter 196 337929299873 := by
  decide +kernel
/-- Cell 16 at j = 1989: u = 27811 + 1989*131072 = 260730019, B = 150180491026, arrivals 123/123. -/
theorem cell16_arrivals :
    iter 123 150180491026 = 1 ∧ iter 123 1351624419233 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150180491026 ↔ P 1351624419233 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 63, value 10057331. -/
theorem cell16_meet : iter 63 150180491026 = iter 63 1351624419233 := by
  decide +kernel
/-- Cell 17 at j = 1989: u = 224419 + 1989*262144 = 521628835, B = 300458209042, arrivals 108/306. -/
theorem cell17_arrivals :
    iter 108 300458209042 = 1 ∧ iter 306 2704123881377 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300458209042 ↔ P 2704123881377 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 305, value 2. -/
theorem cell17_meet : iter 305 300458209042 = iter 305 2704123881377 := by
  decide +kernel
/-- Cell 18 at j = 1989: u = 93347 + 1989*524288 = 1042902179, B = 600711655186, arrivals 182/182. -/
theorem cell18_arrivals :
    iter 182 600711655186 = 1 ∧ iter 182 5406404896673 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 600711655186 ↔ P 5406404896673 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 123, value 64658. -/
theorem cell18_meet : iter 123 600711655186 = iter 123 5406404896673 := by
  decide +kernel
/-- Cell 28 at j = 1989: u = 409824419 + 1989*452984832 = 901396655267, B = 519204473433874, arrivals 214/214. -/
theorem cell28_arrivals :
    iter 214 519204473433874 = 1 ∧ iter 214 4672840260904865 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 519204473433874 ↔ P 4672840260904865 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 48, value 173655079976. -/
theorem cell28_meet : iter 48 519204473433874 = iter 48 4672840260904865 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1989: [0, 1, 4, 6, 7, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2291410 ≠ iter k 20622689 ∧
    iter k 4583314 ≠ iter k 41249825 ∧
    iter k 36672274 ≠ iter k 330050465 ∧
    iter k 146702098 ≠ iter k 1320318881 ∧
    iter k 293310226 ≠ iter k 2639792033 ∧
    iter k 2346413842 ≠ iter k 21117724577 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ1989
