set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 944.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 944, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 944 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 944.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ944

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










/-- Cell 0 at j = 944: u = 0 + 944*2 = 1888, B = 1087570, arrivals 79/98. -/
theorem cell0_arrivals :
    iter 79 1087570 = 1 ∧ iter 98 9788129 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1087570 ↔ P 9788129 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1087570 ≠ iter k 9788129 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 944: u = 1 + 944*4 = 3777, B = 2175634, arrivals 80/83. -/
theorem cell1_arrivals :
    iter 80 2175634 = 1 ∧ iter 83 19580705 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2175634 ↔ P 19580705 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2175634 ≠ iter k 19580705 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 944: u = 7 + 944*8 = 7559, B = 4354066, arrivals 119/73. -/
theorem cell2_arrivals :
    iter 119 4354066 = 1 ∧ iter 73 39186593 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4354066 ↔ P 39186593 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 118, value 2. -/
theorem cell2_meet : iter 118 4354066 = iter 118 39186593 := by
  decide +kernel
/-- Cell 3 at j = 944: u = 11 + 944*16 = 15115, B = 8706322, arrivals 120/139. -/
theorem cell3_arrivals :
    iter 120 8706322 = 1 ∧ iter 139 78356897 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8706322 ↔ P 78356897 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8706322 ≠ iter k 78356897 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 944: u = 19 + 944*32 = 30227, B = 17410834, arrivals 140/140. -/
theorem cell4_arrivals :
    iter 140 17410834 = 1 ∧ iter 140 156697505 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17410834 ↔ P 156697505 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 31, value 116336. -/
theorem cell4_meet : iter 31 17410834 = iter 31 156697505 := by
  decide +kernel
/-- Cell 5 at j = 944: u = 3 + 944*64 = 60419, B = 34801426, arrivals 133/187. -/
theorem cell5_arrivals :
    iter 133 34801426 = 1 ∧ iter 187 313212833 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34801426 ↔ P 313212833 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 186, value 2. -/
theorem cell5_meet : iter 186 34801426 = iter 186 313212833 := by
  decide +kernel
/-- Cell 6 at j = 944: u = 99 + 944*128 = 120931, B = 69656338, arrivals 199/199. -/
theorem cell6_arrivals :
    iter 199 69656338 = 1 ∧ iter 199 626907041 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69656338 ↔ P 626907041 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 4412918. -/
theorem cell6_meet : iter 23 69656338 = iter 23 626907041 := by
  decide +kernel
/-- Cell 7 at j = 944: u = 35 + 944*256 = 241699, B = 139218706, arrivals 105/105. -/
theorem cell7_arrivals :
    iter 105 139218706 = 1 ∧ iter 105 1252968353 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139218706 ↔ P 1252968353 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 13937591. -/
theorem cell7_meet : iter 16 139218706 = iter 16 1252968353 := by
  decide +kernel
/-- Cell 8 at j = 944: u = 419 + 944*512 = 483747, B = 278638354, arrivals 125/125. -/
theorem cell8_arrivals :
    iter 125 278638354 = 1 ∧ iter 125 2507745185 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278638354 ↔ P 2507745185 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 20921474. -/
theorem cell8_meet : iter 18 278638354 = iter 18 2507745185 := by
  decide +kernel
/-- Cell 9 at j = 944: u = 675 + 944*1024 = 967331, B = 557182738, arrivals 88/145. -/
theorem cell9_arrivals :
    iter 88 557182738 = 1 ∧ iter 145 5014644641 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 557182738 ↔ P 5014644641 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 557182738 ≠ iter k 5014644641 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 944: u = 163 + 944*2048 = 1933475, B = 1113681682, arrivals 89/230. -/
theorem cell10_arrivals :
    iter 89 1113681682 = 1 ∧ iter 230 10023135137 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1113681682 ↔ P 10023135137 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1113681682 ≠ iter k 10023135137 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 944: u = 1187 + 944*4096 = 3867811, B = 2227859218, arrivals 90/128. -/
theorem cell11_arrivals :
    iter 90 2227859218 = 1 ∧ iter 128 20050732961 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2227859218 ↔ P 20050732961 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 127, value 2. -/
theorem cell11_meet : iter 127 2227859218 = iter 127 20050732961 := by
  decide +kernel
/-- Cell 12 at j = 944: u = 7331 + 944*8192 = 7740579, B = 4458573586, arrivals 148/232. -/
theorem cell12_arrivals :
    iter 148 4458573586 = 1 ∧ iter 232 40127162273 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4458573586 ↔ P 40127162273 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 231, value 2. -/
theorem cell12_meet : iter 231 4458573586 = iter 231 40127162273 := by
  decide +kernel
/-- Cell 13 at j = 944: u = 3235 + 944*16384 = 15469731, B = 8910565138, arrivals 195/141. -/
theorem cell13_arrivals :
    iter 195 8910565138 = 1 ∧ iter 141 80195086241 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8910565138 ↔ P 80195086241 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 194, value 2. -/
theorem cell13_meet : iter 194 8910565138 = iter 194 80195086241 := by
  decide +kernel
/-- Cell 14 at j = 944: u = 11427 + 944*32768 = 30944419, B = 17823985426, arrivals 188/169. -/
theorem cell14_arrivals :
    iter 188 17823985426 = 1 ∧ iter 169 160415868833 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17823985426 ↔ P 160415868833 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 17823985426 ≠ iter k 160415868833 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 944: u = 27811 + 944*131072 = 123759779, B = 71285632786, arrivals 160/190. -/
theorem cell16_arrivals :
    iter 160 71285632786 = 1 ∧ iter 190 641570695073 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71285632786 ↔ P 641570695073 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 189, value 2. -/
theorem cell16_meet : iter 189 71285632786 = iter 189 641570695073 := by
  decide +kernel
/-- Cell 17 at j = 944: u = 224419 + 944*262144 = 247688355, B = 142668492562, arrivals 229/153. -/
theorem cell17_arrivals :
    iter 229 142668492562 = 1 ∧ iter 153 1284016433057 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142668492562 ↔ P 1284016433057 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 228, value 2. -/
theorem cell17_meet : iter 228 142668492562 = iter 228 1284016433057 := by
  decide +kernel
/-- Cell 18 at j = 944: u = 93347 + 944*524288 = 495021219, B = 285132222226, arrivals 116/146. -/
theorem cell18_arrivals :
    iter 116 285132222226 = 1 ∧ iter 146 2566190000033 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285132222226 ↔ P 2566190000033 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 145, value 2. -/
theorem cell18_meet : iter 145 285132222226 = iter 145 2566190000033 := by
  decide +kernel
/-- Cell 28 at j = 944: u = 409824419 + 944*452984832 = 428027505827, B = 246543843356434, arrivals 167/308. -/
theorem cell28_arrivals :
    iter 167 246543843356434 = 1 ∧ iter 308 2218894590207905 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246543843356434 ↔ P 2218894590207905 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 246543843356434 ≠ iter k 2218894590207905 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 944: [0, 1, 3, 9, 10, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1087570 ≠ iter k 9788129 ∧
    iter k 2175634 ≠ iter k 19580705 ∧
    iter k 8706322 ≠ iter k 78356897 ∧
    iter k 557182738 ≠ iter k 5014644641 ∧
    iter k 1113681682 ≠ iter k 10023135137 ∧
    iter k 17823985426 ≠ iter k 160415868833 ∧
    iter k 246543843356434 ≠ iter k 2218894590207905 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ944
