set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2209.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2209, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2209 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2209.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2209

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










/-- Cell 0 at j = 2209: u = 0 + 2209*2 = 4418, B = 2544850, arrivals 115/161. -/
theorem cell0_arrivals :
    iter 115 2544850 = 1 ∧ iter 161 22903649 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2544850 ↔ P 22903649 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 160, value 2. -/
theorem cell0_meet : iter 160 2544850 = iter 160 22903649 := by
  decide +kernel
/-- Cell 1 at j = 2209: u = 1 + 2209*4 = 8837, B = 5090194, arrivals 89/89. -/
theorem cell1_arrivals :
    iter 89 5090194 = 1 ∧ iter 89 45811745 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5090194 ↔ P 45811745 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 48, value 1703. -/
theorem cell1_meet : iter 48 5090194 = iter 48 45811745 := by
  decide +kernel
/-- Cell 2 at j = 2209: u = 7 + 2209*8 = 17679, B = 10183186, arrivals 106/106. -/
theorem cell2_arrivals :
    iter 106 10183186 = 1 ∧ iter 106 91648673 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10183186 ↔ P 91648673 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 38, value 43058. -/
theorem cell2_meet : iter 38 10183186 = iter 38 91648673 := by
  decide +kernel
/-- Cell 3 at j = 2209: u = 11 + 2209*16 = 35355, B = 20364562, arrivals 145/110. -/
theorem cell3_arrivals :
    iter 145 20364562 = 1 ∧ iter 110 183281057 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20364562 ↔ P 183281057 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20364562 ≠ iter k 183281057 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2209: u = 19 + 2209*32 = 70707, B = 40727314, arrivals 146/146. -/
theorem cell4_arrivals :
    iter 146 40727314 = 1 ∧ iter 146 366545825 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40727314 ↔ P 366545825 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 54, value 155162. -/
theorem cell4_meet : iter 54 40727314 = iter 54 366545825 := by
  decide +kernel
/-- Cell 5 at j = 2209: u = 3 + 2209*64 = 141379, B = 81434386, arrivals 166/223. -/
theorem cell5_arrivals :
    iter 166 81434386 = 1 ∧ iter 223 732909473 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81434386 ↔ P 732909473 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 81434386 ≠ iter k 732909473 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2209: u = 99 + 2209*128 = 282851, B = 162922258, arrivals 94/243. -/
theorem cell6_arrivals :
    iter 94 162922258 = 1 ∧ iter 243 1466300321 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162922258 ↔ P 1466300321 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 162922258 ≠ iter k 1466300321 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2209: u = 35 + 2209*256 = 565539, B = 325750546, arrivals 168/168. -/
theorem cell7_arrivals :
    iter 168 325750546 = 1 ∧ iter 168 2931754913 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 325750546 ↔ P 2931754913 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 48917756. -/
theorem cell7_meet : iter 17 325750546 = iter 17 2931754913 := by
  decide +kernel
/-- Cell 8 at j = 2209: u = 419 + 2209*512 = 1131427, B = 651702034, arrivals 150/150. -/
theorem cell8_arrivals :
    iter 150 651702034 = 1 ∧ iter 150 5865318305 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 651702034 ↔ P 5865318305 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 82574174. -/
theorem cell8_meet : iter 22 651702034 = iter 22 5865318305 := by
  decide +kernel
/-- Cell 9 at j = 2209: u = 675 + 2209*1024 = 2262691, B = 1303310098, arrivals 170/97. -/
theorem cell9_arrivals :
    iter 170 1303310098 = 1 ∧ iter 97 11729790881 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1303310098 ↔ P 11729790881 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1303310098 ≠ iter k 11729790881 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2209: u = 163 + 2209*2048 = 4524195, B = 2605936402, arrivals 125/171. -/
theorem cell10_arrivals :
    iter 125 2605936402 = 1 ∧ iter 171 23453427617 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2605936402 ↔ P 23453427617 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 170, value 2. -/
theorem cell10_meet : iter 170 2605936402 = iter 170 23453427617 := by
  decide +kernel
/-- Cell 11 at j = 2209: u = 1187 + 2209*4096 = 9049251, B = 5212368658, arrivals 153/153. -/
theorem cell11_arrivals :
    iter 153 5212368658 = 1 ∧ iter 153 46911317921 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5212368658 ↔ P 46911317921 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 69655286. -/
theorem cell11_meet : iter 30 5212368658 = iter 30 46911317921 := by
  decide +kernel
/-- Cell 12 at j = 2209: u = 7331 + 2209*8192 = 18103459, B = 10427592466, arrivals 192/295. -/
theorem cell12_arrivals :
    iter 192 10427592466 = 1 ∧ iter 295 93848332193 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10427592466 ↔ P 93848332193 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10427592466 ≠ iter k 93848332193 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2209: u = 3235 + 2209*16384 = 36195491, B = 20848602898, arrivals 174/174. -/
theorem cell13_arrivals :
    iter 174 20848602898 = 1 ∧ iter 174 187637426081 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20848602898 ↔ P 187637426081 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 108, value 47. -/
theorem cell13_meet : iter 108 20848602898 = iter 108 187637426081 := by
  decide +kernel
/-- Cell 14 at j = 2209: u = 11427 + 2209*32768 = 72395939, B = 41700060946, arrivals 175/156. -/
theorem cell14_arrivals :
    iter 175 41700060946 = 1 ∧ iter 156 375300548513 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41700060946 ↔ P 375300548513 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 41700060946 ≠ iter k 375300548513 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2209: u = 27811 + 2209*131072 = 289565859, B = 166789934866, arrivals 123/158. -/
theorem cell16_arrivals :
    iter 123 166789934866 = 1 ∧ iter 158 1501109413793 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166789934866 ↔ P 1501109413793 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 166789934866 ≠ iter k 1501109413793 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2209: u = 224419 + 2209*262144 = 579300515, B = 333677096722, arrivals 121/197. -/
theorem cell17_arrivals :
    iter 121 333677096722 = 1 ∧ iter 197 3003093870497 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 333677096722 ↔ P 3003093870497 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 196, value 2. -/
theorem cell17_meet : iter 196 333677096722 = iter 196 3003093870497 := by
  decide +kernel
/-- Cell 18 at j = 2209: u = 93347 + 2209*524288 = 1158245539, B = 667149430546, arrivals 125/160. -/
theorem cell18_arrivals :
    iter 125 667149430546 = 1 ∧ iter 160 6004344874913 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 667149430546 ↔ P 6004344874913 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 667149430546 ≠ iter k 6004344874913 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2209: u = 409824419 + 2209*452984832 = 1001053318307, B = 576606711344914, arrivals 165/352. -/
theorem cell28_arrivals :
    iter 165 576606711344914 = 1 ∧ iter 352 5189460402104225 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 576606711344914 ↔ P 5189460402104225 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 576606711344914 ≠ iter k 5189460402104225 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2209: [3, 5, 6, 9, 12, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 20364562 ≠ iter k 183281057 ∧
    iter k 81434386 ≠ iter k 732909473 ∧
    iter k 162922258 ≠ iter k 1466300321 ∧
    iter k 1303310098 ≠ iter k 11729790881 ∧
    iter k 10427592466 ≠ iter k 93848332193 ∧
    iter k 41700060946 ≠ iter k 375300548513 ∧
    iter k 166789934866 ≠ iter k 1501109413793 ∧
    iter k 667149430546 ≠ iter k 6004344874913 ∧
    iter k 576606711344914 ≠ iter k 5189460402104225 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2209
