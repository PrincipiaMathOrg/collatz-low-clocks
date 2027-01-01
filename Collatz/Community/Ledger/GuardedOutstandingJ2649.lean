set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2649.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2649, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2649 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2649.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2649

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










/-- Cell 0 at j = 2649: u = 0 + 2649*2 = 5298, B = 3051730, arrivals 120/120. -/
theorem cell0_arrivals :
    iter 120 3051730 = 1 ∧ iter 120 27465569 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3051730 ↔ P 27465569 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 52, value 5168. -/
theorem cell0_meet : iter 52 3051730 = iter 52 27465569 := by
  decide +kernel
/-- Cell 1 at j = 2649: u = 1 + 2649*4 = 10597, B = 6103954, arrivals 91/121. -/
theorem cell1_arrivals :
    iter 91 6103954 = 1 ∧ iter 121 54935585 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6103954 ↔ P 54935585 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 120, value 2. -/
theorem cell1_meet : iter 120 6103954 = iter 120 54935585 := by
  decide +kernel
/-- Cell 2 at j = 2649: u = 7 + 2649*8 = 21199, B = 12210706, arrivals 111/157. -/
theorem cell2_arrivals :
    iter 111 12210706 = 1 ∧ iter 157 109896353 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12210706 ↔ P 109896353 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 156, value 2. -/
theorem cell2_meet : iter 156 12210706 = iter 156 109896353 := by
  decide +kernel
/-- Cell 3 at j = 2649: u = 11 + 2649*16 = 42395, B = 24419602, arrivals 142/112. -/
theorem cell3_arrivals :
    iter 142 24419602 = 1 ∧ iter 112 219776417 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24419602 ↔ P 219776417 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 141, value 2. -/
theorem cell3_meet : iter 141 24419602 = iter 141 219776417 := by
  decide +kernel
/-- Cell 4 at j = 2649: u = 19 + 2649*32 = 84787, B = 48837394, arrivals 151/132. -/
theorem cell4_arrivals :
    iter 151 48837394 = 1 ∧ iter 132 439536545 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48837394 ↔ P 439536545 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 48837394 ≠ iter k 439536545 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2649: u = 3 + 2649*64 = 169539, B = 97654546, arrivals 255/125. -/
theorem cell5_arrivals :
    iter 255 97654546 = 1 ∧ iter 125 878890913 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97654546 ↔ P 878890913 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 254, value 2. -/
theorem cell5_meet : iter 254 97654546 = iter 254 878890913 := by
  decide +kernel
/-- Cell 6 at j = 2649: u = 99 + 2649*128 = 339171, B = 195362578, arrivals 153/161. -/
theorem cell6_arrivals :
    iter 153 195362578 = 1 ∧ iter 161 1758263201 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195362578 ↔ P 1758263201 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 160, value 2. -/
theorem cell6_meet : iter 160 195362578 = iter 160 1758263201 := by
  decide +kernel
/-- Cell 7 at j = 2649: u = 35 + 2649*256 = 678179, B = 390631186, arrivals 238/238. -/
theorem cell7_arrivals :
    iter 238 390631186 = 1 ∧ iter 238 3515680673 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 390631186 ↔ P 3515680673 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 58660841. -/
theorem cell7_meet : iter 17 390631186 = iter 17 3515680673 := by
  decide +kernel
/-- Cell 8 at j = 2649: u = 419 + 2649*512 = 1356707, B = 781463314, arrivals 174/90. -/
theorem cell8_arrivals :
    iter 174 781463314 = 1 ∧ iter 90 7033169825 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 781463314 ↔ P 7033169825 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 173, value 2. -/
theorem cell8_meet : iter 173 781463314 = iter 173 7033169825 := by
  decide +kernel
/-- Cell 9 at j = 2649: u = 675 + 2649*1024 = 2713251, B = 1562832658, arrivals 156/67. -/
theorem cell9_arrivals :
    iter 156 1562832658 = 1 ∧ iter 67 14065493921 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1562832658 ↔ P 14065493921 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1562832658 ≠ iter k 14065493921 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2649: u = 163 + 2649*2048 = 5425315, B = 3124981522, arrivals 138/130. -/
theorem cell10_arrivals :
    iter 138 3124981522 = 1 ∧ iter 130 28124833697 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3124981522 ↔ P 28124833697 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 137, value 2. -/
theorem cell10_meet : iter 137 3124981522 = iter 137 28124833697 := by
  decide +kernel
/-- Cell 11 at j = 2649: u = 1187 + 2649*4096 = 10851491, B = 6250458898, arrivals 169/169. -/
theorem cell11_arrivals :
    iter 169 6250458898 = 1 ∧ iter 169 56254130081 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6250458898 ↔ P 56254130081 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 222740705. -/
theorem cell11_meet : iter 27 6250458898 = iter 27 56254130081 := by
  decide +kernel
/-- Cell 12 at j = 2649: u = 7331 + 2649*8192 = 21707939, B = 12503772946, arrivals 102/167. -/
theorem cell12_arrivals :
    iter 102 12503772946 = 1 ∧ iter 167 112533956513 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12503772946 ↔ P 112533956513 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12503772946 ≠ iter k 112533956513 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2649: u = 3235 + 2649*16384 = 43404451, B = 25000963858, arrivals 152/168. -/
theorem cell13_arrivals :
    iter 152 25000963858 = 1 ∧ iter 168 225008674721 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25000963858 ↔ P 225008674721 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 167, value 2. -/
theorem cell13_meet : iter 167 25000963858 = iter 167 225008674721 := by
  decide +kernel
/-- Cell 14 at j = 2649: u = 11427 + 2649*32768 = 86813859, B = 50004782866, arrivals 172/172. -/
theorem cell14_arrivals :
    iter 172 50004782866 = 1 ∧ iter 172 450043045793 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50004782866 ↔ P 450043045793 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 116, value 25517. -/
theorem cell14_meet : iter 116 50004782866 = iter 116 450043045793 := by
  decide +kernel
/-- Cell 16 at j = 2649: u = 27811 + 2649*131072 = 347237539, B = 200008822546, arrivals 155/182. -/
theorem cell16_arrivals :
    iter 155 200008822546 = 1 ∧ iter 182 1800079402913 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200008822546 ↔ P 1800079402913 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 200008822546 ≠ iter k 1800079402913 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2649: u = 224419 + 2649*262144 = 694643875, B = 400114872082, arrivals 229/229. -/
theorem cell17_arrivals :
    iter 229 400114872082 = 1 ∧ iter 229 3601033848737 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 400114872082 ↔ P 3601033848737 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 94, value 14501999. -/
theorem cell17_meet : iter 94 400114872082 = iter 94 3601033848737 := by
  decide +kernel
/-- Cell 18 at j = 2649: u = 93347 + 2649*524288 = 1388932259, B = 800024981266, arrivals 146/184. -/
theorem cell18_arrivals :
    iter 146 800024981266 = 1 ∧ iter 184 7200224831393 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 800024981266 ↔ P 7200224831393 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 183, value 2. -/
theorem cell18_meet : iter 183 800024981266 = iter 183 7200224831393 := by
  decide +kernel
/-- Cell 28 at j = 2649: u = 409824419 + 2649*452984832 = 1200366644387, B = 691411187166994, arrivals 178/178. -/
theorem cell28_arrivals :
    iter 178 691411187166994 = 1 ∧ iter 178 6222700684502945 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 691411187166994 ↔ P 6222700684502945 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 144369475652. -/
theorem cell28_meet : iter 36 691411187166994 = iter 36 6222700684502945 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2649: [4, 9, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 48837394 ≠ iter k 439536545 ∧
    iter k 1562832658 ≠ iter k 14065493921 ∧
    iter k 12503772946 ≠ iter k 112533956513 ∧
    iter k 200008822546 ≠ iter k 1800079402913 :=
  ⟨cell4_never_meet k, cell9_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2649
