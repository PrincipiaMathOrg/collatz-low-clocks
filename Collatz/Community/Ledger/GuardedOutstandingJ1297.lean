set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1297.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1297, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1297 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1297.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1297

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










/-- Cell 0 at j = 1297: u = 0 + 1297*2 = 2594, B = 1494226, arrivals 119/81. -/
theorem cell0_arrivals :
    iter 119 1494226 = 1 ∧ iter 81 13448033 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1494226 ↔ P 13448033 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 118, value 2. -/
theorem cell0_meet : iter 118 1494226 = iter 118 13448033 := by
  decide +kernel
/-- Cell 1 at j = 1297: u = 1 + 1297*4 = 5189, B = 2988946, arrivals 63/166. -/
theorem cell1_arrivals :
    iter 63 2988946 = 1 ∧ iter 166 26900513 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2988946 ↔ P 26900513 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2988946 ≠ iter k 26900513 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1297: u = 7 + 1297*8 = 10383, B = 5980690, arrivals 140/102. -/
theorem cell2_arrivals :
    iter 140 5980690 = 1 ∧ iter 102 53826209 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5980690 ↔ P 53826209 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 139, value 2. -/
theorem cell2_meet : iter 139 5980690 = iter 139 53826209 := by
  decide +kernel
/-- Cell 3 at j = 1297: u = 11 + 1297*16 = 20763, B = 11959570, arrivals 141/187. -/
theorem cell3_arrivals :
    iter 141 11959570 = 1 ∧ iter 187 107636129 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11959570 ↔ P 107636129 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 186, value 2. -/
theorem cell3_meet : iter 186 11959570 = iter 186 107636129 := by
  decide +kernel
/-- Cell 4 at j = 1297: u = 19 + 1297*32 = 41523, B = 23917330, arrivals 142/142. -/
theorem cell4_arrivals :
    iter 142 23917330 = 1 ∧ iter 142 215255969 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23917330 ↔ P 215255969 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 21, value 2020304. -/
theorem cell4_meet : iter 21 23917330 = iter 21 215255969 := by
  decide +kernel
/-- Cell 5 at j = 1297: u = 3 + 1297*64 = 83011, B = 47814418, arrivals 227/116. -/
theorem cell5_arrivals :
    iter 227 47814418 = 1 ∧ iter 116 430329761 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47814418 ↔ P 430329761 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 47814418 ≠ iter k 430329761 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1297: u = 99 + 1297*128 = 166115, B = 95682322, arrivals 171/190. -/
theorem cell6_arrivals :
    iter 171 95682322 = 1 ∧ iter 190 861140897 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95682322 ↔ P 861140897 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 95682322 ≠ iter k 861140897 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1297: u = 35 + 1297*256 = 332067, B = 191270674, arrivals 172/172. -/
theorem cell7_arrivals :
    iter 172 191270674 = 1 ∧ iter 172 1721436065 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191270674 ↔ P 1721436065 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 28722998. -/
theorem cell7_meet : iter 17 191270674 = iter 17 1721436065 := by
  decide +kernel
/-- Cell 8 at j = 1297: u = 419 + 1297*512 = 664483, B = 382742290, arrivals 165/192. -/
theorem cell8_arrivals :
    iter 165 382742290 = 1 ∧ iter 192 3444680609 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 382742290 ↔ P 3444680609 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 382742290 ≠ iter k 3444680609 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1297: u = 675 + 1297*1024 = 1328803, B = 765390610, arrivals 117/128. -/
theorem cell9_arrivals :
    iter 117 765390610 = 1 ∧ iter 128 6888515489 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 765390610 ↔ P 6888515489 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 765390610 ≠ iter k 6888515489 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1297: u = 163 + 1297*2048 = 2656419, B = 1530097426, arrivals 175/91. -/
theorem cell10_arrivals :
    iter 175 1530097426 = 1 ∧ iter 91 13770876833 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1530097426 ↔ P 13770876833 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 174, value 2. -/
theorem cell10_meet : iter 174 1530097426 = iter 174 13770876833 := by
  decide +kernel
/-- Cell 11 at j = 1297: u = 1187 + 1297*4096 = 5313699, B = 3060690706, arrivals 92/92. -/
theorem cell11_arrivals :
    iter 92 3060690706 = 1 ∧ iter 92 27546216353 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3060690706 ↔ P 27546216353 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 36, value 17255288. -/
theorem cell11_meet : iter 36 3060690706 = iter 36 27546216353 := by
  decide +kernel
/-- Cell 12 at j = 1297: u = 7331 + 1297*8192 = 10632355, B = 6124236562, arrivals 169/150. -/
theorem cell12_arrivals :
    iter 169 6124236562 = 1 ∧ iter 150 55118129057 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6124236562 ↔ P 55118129057 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6124236562 ≠ iter k 55118129057 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1297: u = 3235 + 1297*16384 = 21253283, B = 12241891090, arrivals 159/197. -/
theorem cell13_arrivals :
    iter 159 12241891090 = 1 ∧ iter 197 110177019809 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12241891090 ↔ P 110177019809 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 196, value 2. -/
theorem cell13_meet : iter 196 12241891090 = iter 196 110177019809 := by
  decide +kernel
/-- Cell 14 at j = 1297: u = 11427 + 1297*32768 = 42511523, B = 24486637330, arrivals 122/225. -/
theorem cell14_arrivals :
    iter 122 24486637330 = 1 ∧ iter 225 220379735969 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24486637330 ↔ P 220379735969 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 24486637330 ≠ iter k 220379735969 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1297: u = 27811 + 1297*131072 = 170028195, B = 97936240402, arrivals 181/284. -/
theorem cell16_arrivals :
    iter 181 97936240402 = 1 ∧ iter 284 881426163617 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97936240402 ↔ P 881426163617 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 97936240402 ≠ iter k 881426163617 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1297: u = 224419 + 1297*262144 = 340225187, B = 195969707794, arrivals 220/209. -/
theorem cell17_arrivals :
    iter 220 195969707794 = 1 ∧ iter 209 1763727370145 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195969707794 ↔ P 1763727370145 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 195969707794 ≠ iter k 1763727370145 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1297: u = 93347 + 1297*524288 = 680094883, B = 391734652690, arrivals 202/202. -/
theorem cell18_arrivals :
    iter 202 391734652690 = 1 ∧ iter 202 3525611874209 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 391734652690 ↔ P 3525611874209 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 43, value 155284202. -/
theorem cell18_meet : iter 43 391734652690 = iter 43 3525611874209 := by
  decide +kernel
/-- Cell 28 at j = 1297: u = 409824419 + 1297*452984832 = 587931151523, B = 338648343277330, arrivals 183/183. -/
theorem cell28_arrivals :
    iter 183 338648343277330 = 1 ∧ iter 183 3047835089495969 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 338648343277330 ↔ P 3047835089495969 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 52, value 2359699958. -/
theorem cell28_meet : iter 52 338648343277330 = iter 52 3047835089495969 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1297: [1, 5, 6, 8, 9, 12, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2988946 ≠ iter k 26900513 ∧
    iter k 47814418 ≠ iter k 430329761 ∧
    iter k 95682322 ≠ iter k 861140897 ∧
    iter k 382742290 ≠ iter k 3444680609 ∧
    iter k 765390610 ≠ iter k 6888515489 ∧
    iter k 6124236562 ≠ iter k 55118129057 ∧
    iter k 24486637330 ≠ iter k 220379735969 ∧
    iter k 97936240402 ≠ iter k 881426163617 ∧
    iter k 195969707794 ≠ iter k 1763727370145 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1297
