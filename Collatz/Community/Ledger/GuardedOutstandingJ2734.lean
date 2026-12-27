set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2734.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2734, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2734 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2734.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2734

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










/-- Cell 0 at j = 2734: u = 0 + 2734*2 = 5468, B = 3149650, arrivals 117/147. -/
theorem cell0_arrivals :
    iter 117 3149650 = 1 ∧ iter 147 28346849 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3149650 ↔ P 28346849 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 146, value 2. -/
theorem cell0_meet : iter 146 3149650 = iter 146 28346849 := by
  decide +kernel
/-- Cell 1 at j = 2734: u = 1 + 2734*4 = 10937, B = 6299794, arrivals 148/148. -/
theorem cell1_arrivals :
    iter 148 6299794 = 1 ∧ iter 148 56698145 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6299794 ↔ P 56698145 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 88, value 182. -/
theorem cell1_meet : iter 88 6299794 = iter 88 56698145 := by
  decide +kernel
/-- Cell 2 at j = 2734: u = 7 + 2734*8 = 21879, B = 12602386, arrivals 171/171. -/
theorem cell2_arrivals :
    iter 171 12602386 = 1 ∧ iter 171 113421473 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12602386 ↔ P 113421473 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 138, value 5348. -/
theorem cell2_meet : iter 138 12602386 = iter 138 113421473 := by
  decide +kernel
/-- Cell 3 at j = 2734: u = 11 + 2734*16 = 43755, B = 25202962, arrivals 169/104. -/
theorem cell3_arrivals :
    iter 169 25202962 = 1 ∧ iter 104 226826657 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25202962 ↔ P 226826657 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25202962 ≠ iter k 226826657 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2734: u = 19 + 2734*32 = 87507, B = 50404114, arrivals 151/170. -/
theorem cell4_arrivals :
    iter 151 50404114 = 1 ∧ iter 170 453637025 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50404114 ↔ P 453637025 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 50404114 ≠ iter k 453637025 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2734: u = 3 + 2734*64 = 174979, B = 100787986, arrivals 152/152. -/
theorem cell5_arrivals :
    iter 152 100787986 = 1 ∧ iter 152 907091873 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100787986 ↔ P 907091873 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 92, value 182. -/
theorem cell5_meet : iter 92 100787986 = iter 92 907091873 := by
  decide +kernel
/-- Cell 6 at j = 2734: u = 99 + 2734*128 = 350051, B = 201629458, arrivals 107/91. -/
theorem cell6_arrivals :
    iter 107 201629458 = 1 ∧ iter 91 1814665121 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201629458 ↔ P 1814665121 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 106, value 2. -/
theorem cell6_meet : iter 106 201629458 = iter 106 1814665121 := by
  decide +kernel
/-- Cell 7 at j = 2734: u = 35 + 2734*256 = 699939, B = 403164946, arrivals 124/124. -/
theorem cell7_arrivals :
    iter 124 403164946 = 1 ∧ iter 124 3628484513 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 403164946 ↔ P 3628484513 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 48, value 404534. -/
theorem cell7_meet : iter 48 403164946 = iter 48 3628484513 := by
  decide +kernel
/-- Cell 8 at j = 2734: u = 419 + 2734*512 = 1400227, B = 806530834, arrivals 109/109. -/
theorem cell8_arrivals :
    iter 109 806530834 = 1 ∧ iter 109 7258777505 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 806530834 ↔ P 7258777505 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 90837173. -/
theorem cell8_meet : iter 19 806530834 = iter 19 7258777505 := by
  decide +kernel
/-- Cell 9 at j = 2734: u = 675 + 2734*1024 = 2800291, B = 1612967698, arrivals 221/202. -/
theorem cell9_arrivals :
    iter 221 1612967698 = 1 ∧ iter 202 14516709281 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1612967698 ↔ P 14516709281 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1612967698 ≠ iter k 14516709281 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2734: u = 163 + 2734*2048 = 5599395, B = 3225251602, arrivals 157/130. -/
theorem cell10_arrivals :
    iter 157 3225251602 = 1 ∧ iter 130 29027264417 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3225251602 ↔ P 29027264417 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3225251602 ≠ iter k 29027264417 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2734: u = 1187 + 2734*4096 = 11199651, B = 6450999058, arrivals 158/223. -/
theorem cell11_arrivals :
    iter 158 6450999058 = 1 ∧ iter 223 58058991521 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6450999058 ↔ P 58058991521 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6450999058 ≠ iter k 58058991521 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2734: u = 7331 + 2734*8192 = 22404259, B = 12904853266, arrivals 159/159. -/
theorem cell12_arrivals :
    iter 159 12904853266 = 1 ∧ iter 159 116143679393 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12904853266 ↔ P 116143679393 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 48, value 159860. -/
theorem cell12_meet : iter 48 12904853266 = iter 48 116143679393 := by
  decide +kernel
/-- Cell 13 at j = 2734: u = 3235 + 2734*16384 = 44797091, B = 25803124498, arrivals 187/187. -/
theorem cell13_arrivals :
    iter 187 25803124498 = 1 ∧ iter 187 232228120481 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25803124498 ↔ P 232228120481 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 112, value 290. -/
theorem cell13_meet : iter 112 25803124498 = iter 112 232228120481 := by
  decide +kernel
/-- Cell 14 at j = 2734: u = 11427 + 2734*32768 = 89599139, B = 51609104146, arrivals 226/226. -/
theorem cell14_arrivals :
    iter 226 51609104146 = 1 ∧ iter 226 464481937313 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51609104146 ↔ P 464481937313 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 114, value 105338. -/
theorem cell14_meet : iter 114 51609104146 = iter 114 464481937313 := by
  decide +kernel
/-- Cell 16 at j = 2734: u = 27811 + 2734*131072 = 358378659, B = 206426107666, arrivals 136/228. -/
theorem cell16_arrivals :
    iter 136 206426107666 = 1 ∧ iter 228 1857834968993 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206426107666 ↔ P 1857834968993 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 227, value 2. -/
theorem cell16_meet : iter 227 206426107666 = iter 227 1857834968993 := by
  decide +kernel
/-- Cell 17 at j = 2734: u = 224419 + 2734*262144 = 716926115, B = 412949442322, arrivals 172/229. -/
theorem cell17_arrivals :
    iter 172 412949442322 = 1 ∧ iter 229 3716544980897 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 412949442322 ↔ P 3716544980897 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 412949442322 ≠ iter k 3716544980897 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2734: u = 93347 + 2734*524288 = 1433496739, B = 825694121746, arrivals 146/187. -/
theorem cell18_arrivals :
    iter 146 825694121746 = 1 ∧ iter 187 7431247095713 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 825694121746 ↔ P 7431247095713 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 825694121746 ≠ iter k 7431247095713 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2734: u = 409824419 + 2734*452984832 = 1238870355107, B = 713589324541714, arrivals 208/208. -/
theorem cell28_arrivals :
    iter 208 713589324541714 = 1 ∧ iter 208 6422303920875425 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 713589324541714 ↔ P 6422303920875425 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 85, value 2018326448. -/
theorem cell28_meet : iter 85 713589324541714 = iter 85 6422303920875425 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2734: [3, 4, 9, 10, 11, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 25202962 ≠ iter k 226826657 ∧
    iter k 50404114 ≠ iter k 453637025 ∧
    iter k 1612967698 ≠ iter k 14516709281 ∧
    iter k 3225251602 ≠ iter k 29027264417 ∧
    iter k 6450999058 ≠ iter k 58058991521 ∧
    iter k 412949442322 ≠ iter k 3716544980897 ∧
    iter k 825694121746 ≠ iter k 7431247095713 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2734
