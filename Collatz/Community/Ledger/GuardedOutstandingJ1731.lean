set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1731.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1731, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1731 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1731.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1731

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










/-- Cell 0 at j = 1731: u = 0 + 1731*2 = 3462, B = 1994194, arrivals 83/83. -/
theorem cell0_arrivals :
    iter 83 1994194 = 1 ∧ iter 83 17947745 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1994194 ↔ P 17947745 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 47, value 12008. -/
theorem cell0_meet : iter 47 1994194 = iter 47 17947745 := by
  decide +kernel
/-- Cell 1 at j = 1731: u = 1 + 1731*4 = 6925, B = 3988882, arrivals 79/95. -/
theorem cell1_arrivals :
    iter 79 3988882 = 1 ∧ iter 95 35899937 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3988882 ↔ P 35899937 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 94, value 2. -/
theorem cell1_meet : iter 94 3988882 = iter 94 35899937 := by
  decide +kernel
/-- Cell 2 at j = 1731: u = 7 + 1731*8 = 13855, B = 7980562, arrivals 80/169. -/
theorem cell2_arrivals :
    iter 80 7980562 = 1 ∧ iter 169 71825057 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7980562 ↔ P 71825057 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7980562 ≠ iter k 71825057 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1731: u = 11 + 1731*16 = 27707, B = 15959314, arrivals 97/197. -/
theorem cell3_arrivals :
    iter 97 15959314 = 1 ∧ iter 197 143633825 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15959314 ↔ P 143633825 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 196, value 2. -/
theorem cell3_meet : iter 196 15959314 = iter 196 143633825 := by
  decide +kernel
/-- Cell 4 at j = 1731: u = 19 + 1731*32 = 55411, B = 31916818, arrivals 82/82. -/
theorem cell4_arrivals :
    iter 82 31916818 = 1 ∧ iter 82 287251361 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31916818 ↔ P 287251361 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 52, value 162128. -/
theorem cell4_meet : iter 52 31916818 = iter 52 287251361 := by
  decide +kernel
/-- Cell 5 at j = 1731: u = 3 + 1731*64 = 110787, B = 63813394, arrivals 69/172. -/
theorem cell5_arrivals :
    iter 69 63813394 = 1 ∧ iter 172 574320545 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63813394 ↔ P 574320545 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 63813394 ≠ iter k 574320545 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1731: u = 99 + 1731*128 = 221667, B = 127680274, arrivals 192/116. -/
theorem cell6_arrivals :
    iter 192 127680274 = 1 ∧ iter 116 1149122465 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127680274 ↔ P 1149122465 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 191, value 2. -/
theorem cell6_meet : iter 191 127680274 = iter 191 1149122465 := by
  decide +kernel
/-- Cell 7 at j = 1731: u = 35 + 1731*256 = 443171, B = 255266578, arrivals 169/90. -/
theorem cell7_arrivals :
    iter 169 255266578 = 1 ∧ iter 90 2297399201 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255266578 ↔ P 2297399201 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 255266578 ≠ iter k 2297399201 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1731: u = 419 + 1731*512 = 886691, B = 510734098, arrivals 86/175. -/
theorem cell8_arrivals :
    iter 86 510734098 = 1 ∧ iter 175 4596606881 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 510734098 ↔ P 4596606881 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 510734098 ≠ iter k 4596606881 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1731: u = 675 + 1731*1024 = 1773219, B = 1021374226, arrivals 157/168. -/
theorem cell9_arrivals :
    iter 157 1021374226 = 1 ∧ iter 168 9192368033 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1021374226 ↔ P 9192368033 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1021374226 ≠ iter k 9192368033 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1731: u = 163 + 1731*2048 = 3545251, B = 2042064658, arrivals 93/112. -/
theorem cell10_arrivals :
    iter 93 2042064658 = 1 ∧ iter 112 18378581921 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2042064658 ↔ P 18378581921 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2042064658 ≠ iter k 18378581921 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1731: u = 1187 + 1731*4096 = 7091363, B = 4084625170, arrivals 105/151. -/
theorem cell11_arrivals :
    iter 105 4084625170 = 1 ∧ iter 151 36761626529 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4084625170 ↔ P 36761626529 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 150, value 2. -/
theorem cell11_meet : iter 150 4084625170 = iter 150 36761626529 := by
  decide +kernel
/-- Cell 12 at j = 1731: u = 7331 + 1731*8192 = 14187683, B = 8172105490, arrivals 90/190. -/
theorem cell12_arrivals :
    iter 90 8172105490 = 1 ∧ iter 190 73548949409 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8172105490 ↔ P 73548949409 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 189, value 2. -/
theorem cell12_meet : iter 189 8172105490 = iter 189 73548949409 := by
  decide +kernel
/-- Cell 13 at j = 1731: u = 3235 + 1731*16384 = 28363939, B = 16337628946, arrivals 218/348. -/
theorem cell13_arrivals :
    iter 218 16337628946 = 1 ∧ iter 348 147038660513 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16337628946 ↔ P 147038660513 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 347, value 2. -/
theorem cell13_meet : iter 347 16337628946 = iter 347 147038660513 := by
  decide +kernel
/-- Cell 14 at j = 1731: u = 11427 + 1731*32768 = 56732835, B = 32678113042, arrivals 97/173. -/
theorem cell14_arrivals :
    iter 97 32678113042 = 1 ∧ iter 173 294103017377 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32678113042 ↔ P 294103017377 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 172, value 2. -/
theorem cell14_meet : iter 172 32678113042 = iter 172 294103017377 := by
  decide +kernel
/-- Cell 16 at j = 1731: u = 27811 + 1731*131072 = 226913443, B = 130702143250, arrivals 221/194. -/
theorem cell16_arrivals :
    iter 221 130702143250 = 1 ∧ iter 194 1176319289249 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130702143250 ↔ P 1176319289249 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 130702143250 ≠ iter k 1176319289249 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1731: u = 224419 + 1731*262144 = 453995683, B = 261501513490, arrivals 203/184. -/
theorem cell17_arrivals :
    iter 203 261501513490 = 1 ∧ iter 184 2353513621409 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261501513490 ↔ P 2353513621409 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 261501513490 ≠ iter k 2353513621409 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1731: u = 93347 + 1731*524288 = 907635875, B = 522798264082, arrivals 185/223. -/
theorem cell18_arrivals :
    iter 185 522798264082 = 1 ∧ iter 223 4705184376737 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 522798264082 ↔ P 4705184376737 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 222, value 2. -/
theorem cell18_meet : iter 222 522798264082 = iter 222 4705184376737 := by
  decide +kernel
/-- Cell 28 at j = 1731: u = 409824419 + 1731*452984832 = 784526568611, B = 451887303520018, arrivals 320/209. -/
theorem cell28_arrivals :
    iter 320 451887303520018 = 1 ∧ iter 209 4066985731680161 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 451887303520018 ↔ P 4066985731680161 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 451887303520018 ≠ iter k 4066985731680161 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1731: [2, 5, 7, 8, 9, 10, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7980562 ≠ iter k 71825057 ∧
    iter k 63813394 ≠ iter k 574320545 ∧
    iter k 255266578 ≠ iter k 2297399201 ∧
    iter k 510734098 ≠ iter k 4596606881 ∧
    iter k 1021374226 ≠ iter k 9192368033 ∧
    iter k 2042064658 ≠ iter k 18378581921 ∧
    iter k 130702143250 ≠ iter k 1176319289249 ∧
    iter k 261501513490 ≠ iter k 2353513621409 ∧
    iter k 451887303520018 ≠ iter k 4066985731680161 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1731
