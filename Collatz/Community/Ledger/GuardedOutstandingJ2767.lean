set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2767.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2767, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2767 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2767.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2767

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










/-- Cell 0 at j = 2767: u = 0 + 2767*2 = 5534, B = 3187666, arrivals 98/155. -/
theorem cell0_arrivals :
    iter 98 3187666 = 1 ∧ iter 155 28688993 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3187666 ↔ P 28688993 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3187666 ≠ iter k 28688993 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2767: u = 1 + 2767*4 = 11069, B = 6375826, arrivals 99/156. -/
theorem cell1_arrivals :
    iter 99 6375826 = 1 ∧ iter 156 57382433 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6375826 ↔ P 57382433 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6375826 ≠ iter k 57382433 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2767: u = 7 + 2767*8 = 22143, B = 12754450, arrivals 100/176. -/
theorem cell2_arrivals :
    iter 100 12754450 = 1 ∧ iter 176 114790049 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12754450 ↔ P 114790049 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 175, value 2. -/
theorem cell2_meet : iter 175 12754450 = iter 175 114790049 := by
  decide +kernel
/-- Cell 3 at j = 2767: u = 11 + 2767*16 = 44283, B = 25507090, arrivals 177/101. -/
theorem cell3_arrivals :
    iter 177 25507090 = 1 ∧ iter 101 229563809 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25507090 ↔ P 229563809 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 176, value 2. -/
theorem cell3_meet : iter 176 25507090 = iter 176 229563809 := by
  decide +kernel
/-- Cell 4 at j = 2767: u = 19 + 2767*32 = 88563, B = 51012370, arrivals 159/151. -/
theorem cell4_arrivals :
    iter 159 51012370 = 1 ∧ iter 151 459111329 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51012370 ↔ P 459111329 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 158, value 2. -/
theorem cell4_meet : iter 158 51012370 = iter 158 459111329 := by
  decide +kernel
/-- Cell 5 at j = 2767: u = 3 + 2767*64 = 177091, B = 102004498, arrivals 255/95. -/
theorem cell5_arrivals :
    iter 255 102004498 = 1 ∧ iter 95 918040481 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102004498 ↔ P 918040481 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 254, value 2. -/
theorem cell5_meet : iter 254 102004498 = iter 254 918040481 := by
  decide +kernel
/-- Cell 6 at j = 2767: u = 99 + 2767*128 = 354275, B = 204062482, arrivals 264/104. -/
theorem cell6_arrivals :
    iter 264 204062482 = 1 ∧ iter 104 1836562337 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204062482 ↔ P 1836562337 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 263, value 2. -/
theorem cell6_meet : iter 263 204062482 = iter 263 1836562337 := by
  decide +kernel
/-- Cell 7 at j = 2767: u = 35 + 2767*256 = 708387, B = 408030994, arrivals 143/143. -/
theorem cell7_arrivals :
    iter 143 408030994 = 1 ∧ iter 143 3672278945 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 408030994 ↔ P 3672278945 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 91910639. -/
theorem cell7_meet : iter 18 408030994 = iter 18 3672278945 := by
  decide +kernel
/-- Cell 8 at j = 2767: u = 419 + 2767*512 = 1417123, B = 816262930, arrivals 158/158. -/
theorem cell8_arrivals :
    iter 158 816262930 = 1 ∧ iter 158 7346366369 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 816262930 ↔ P 7346366369 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 32, value 8181074. -/
theorem cell8_meet : iter 32 816262930 = iter 32 7346366369 := by
  decide +kernel
/-- Cell 9 at j = 2767: u = 675 + 2767*1024 = 2834083, B = 1632431890, arrivals 137/229. -/
theorem cell9_arrivals :
    iter 137 1632431890 = 1 ∧ iter 229 14691887009 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1632431890 ↔ P 14691887009 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 228, value 2. -/
theorem cell9_meet : iter 228 1632431890 = iter 228 14691887009 := by
  decide +kernel
/-- Cell 10 at j = 2767: u = 163 + 2767*2048 = 5666979, B = 3264179986, arrivals 108/127. -/
theorem cell10_arrivals :
    iter 108 3264179986 = 1 ∧ iter 127 29377619873 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3264179986 ↔ P 29377619873 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3264179986 ≠ iter k 29377619873 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2767: u = 1187 + 2767*4096 = 11334819, B = 6528855826, arrivals 109/250. -/
theorem cell11_arrivals :
    iter 109 6528855826 = 1 ∧ iter 250 58759702433 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6528855826 ↔ P 58759702433 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6528855826 ≠ iter k 58759702433 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2767: u = 7331 + 2767*8192 = 22674595, B = 13060566802, arrivals 186/140. -/
theorem cell12_arrivals :
    iter 186 13060566802 = 1 ∧ iter 140 117545101217 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13060566802 ↔ P 117545101217 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 185, value 2. -/
theorem cell12_meet : iter 185 13060566802 = iter 185 117545101217 := by
  decide +kernel
/-- Cell 13 at j = 2767: u = 3235 + 2767*16384 = 45337763, B = 26114551570, arrivals 187/130. -/
theorem cell13_arrivals :
    iter 187 26114551570 = 1 ∧ iter 130 235030964129 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26114551570 ↔ P 235030964129 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26114551570 ≠ iter k 235030964129 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2767: u = 11427 + 2767*32768 = 90680483, B = 52231958290, arrivals 112/142. -/
theorem cell14_arrivals :
    iter 112 52231958290 = 1 ∧ iter 142 470087624609 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52231958290 ↔ P 470087624609 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 141, value 2. -/
theorem cell14_meet : iter 141 52231958290 = iter 141 470087624609 := by
  decide +kernel
/-- Cell 16 at j = 2767: u = 27811 + 2767*131072 = 362704035, B = 208917524242, arrivals 171/152. -/
theorem cell16_arrivals :
    iter 171 208917524242 = 1 ∧ iter 152 1880257718177 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208917524242 ↔ P 1880257718177 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 208917524242 ≠ iter k 1880257718177 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2767: u = 224419 + 2767*262144 = 725576867, B = 417932275474, arrivals 153/153. -/
theorem cell17_arrivals :
    iter 153 417932275474 = 1 ∧ iter 153 3761390479265 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 417932275474 ↔ P 3761390479265 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 45, value 124251734. -/
theorem cell17_meet : iter 45 417932275474 = iter 45 3761390479265 := by
  decide +kernel
/-- Cell 18 at j = 2767: u = 93347 + 2767*524288 = 1450798243, B = 835659788050, arrivals 154/135. -/
theorem cell18_arrivals :
    iter 154 835659788050 = 1 ∧ iter 135 7520938092449 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 835659788050 ↔ P 7520938092449 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 835659788050 ≠ iter k 7520938092449 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2767: u = 409824419 + 2767*452984832 = 1253818854563, B = 722199660228370, arrivals 173/173. -/
theorem cell28_arrivals :
    iter 173 722199660228370 = 1 ∧ iter 173 6499796942055329 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 722199660228370 ↔ P 6499796942055329 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 154, value 713. -/
theorem cell28_meet : iter 154 722199660228370 = iter 154 6499796942055329 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2767: [0, 1, 10, 11, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3187666 ≠ iter k 28688993 ∧
    iter k 6375826 ≠ iter k 57382433 ∧
    iter k 3264179986 ≠ iter k 29377619873 ∧
    iter k 6528855826 ≠ iter k 58759702433 ∧
    iter k 26114551570 ≠ iter k 235030964129 ∧
    iter k 208917524242 ≠ iter k 1880257718177 ∧
    iter k 835659788050 ≠ iter k 7520938092449 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2767
