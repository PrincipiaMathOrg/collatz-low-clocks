set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2268.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2268, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2268 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2268.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2268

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










/-- Cell 0 at j = 2268: u = 0 + 2268*2 = 4536, B = 2612818, arrivals 96/104. -/
theorem cell0_arrivals :
    iter 96 2612818 = 1 ∧ iter 104 23515361 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2612818 ↔ P 23515361 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 103, value 2. -/
theorem cell0_meet : iter 103 2612818 = iter 103 23515361 := by
  decide +kernel
/-- Cell 1 at j = 2268: u = 1 + 2268*4 = 9073, B = 5226130, arrivals 124/170. -/
theorem cell1_arrivals :
    iter 124 5226130 = 1 ∧ iter 170 47035169 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5226130 ↔ P 47035169 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 169, value 2. -/
theorem cell1_meet : iter 169 5226130 = iter 169 47035169 := by
  decide +kernel
/-- Cell 2 at j = 2268: u = 7 + 2268*8 = 18151, B = 10455058, arrivals 106/163. -/
theorem cell2_arrivals :
    iter 106 10455058 = 1 ∧ iter 163 94095521 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10455058 ↔ P 94095521 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10455058 ≠ iter k 94095521 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2268: u = 11 + 2268*16 = 36299, B = 20908306, arrivals 134/164. -/
theorem cell3_arrivals :
    iter 134 20908306 = 1 ∧ iter 164 188174753 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20908306 ↔ P 188174753 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 163, value 2. -/
theorem cell3_meet : iter 163 20908306 = iter 163 188174753 := by
  decide +kernel
/-- Cell 4 at j = 2268: u = 19 + 2268*32 = 72595, B = 41814802, arrivals 127/138. -/
theorem cell4_arrivals :
    iter 127 41814802 = 1 ∧ iter 138 376333217 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41814802 ↔ P 376333217 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 41814802 ≠ iter k 376333217 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2268: u = 3 + 2268*64 = 145155, B = 83609362, arrivals 112/112. -/
theorem cell5_arrivals :
    iter 112 83609362 = 1 ∧ iter 112 752484257 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83609362 ↔ P 752484257 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 5296880. -/
theorem cell5_meet : iter 23 83609362 = iter 23 752484257 := by
  decide +kernel
/-- Cell 6 at j = 2268: u = 99 + 2268*128 = 290403, B = 167272210, arrivals 121/137. -/
theorem cell6_arrivals :
    iter 121 167272210 = 1 ∧ iter 137 1505449889 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167272210 ↔ P 1505449889 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 136, value 2. -/
theorem cell6_meet : iter 136 167272210 = iter 136 1505449889 := by
  decide +kernel
/-- Cell 7 at j = 2268: u = 35 + 2268*256 = 580643, B = 334450450, arrivals 195/195. -/
theorem cell7_arrivals :
    iter 195 334450450 = 1 ∧ iter 195 3010054049 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 334450450 ↔ P 3010054049 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 33482810. -/
theorem cell7_meet : iter 16 334450450 = iter 16 3010054049 := by
  decide +kernel
/-- Cell 8 at j = 2268: u = 419 + 2268*512 = 1161635, B = 669101842, arrivals 123/93. -/
theorem cell8_arrivals :
    iter 123 669101842 = 1 ∧ iter 93 6021916577 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 669101842 ↔ P 6021916577 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 122, value 2. -/
theorem cell8_meet : iter 122 669101842 = iter 122 6021916577 := by
  decide +kernel
/-- Cell 9 at j = 2268: u = 675 + 2268*1024 = 2323107, B = 1338109714, arrivals 113/113. -/
theorem cell9_arrivals :
    iter 113 1338109714 = 1 ∧ iter 113 12042987425 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1338109714 ↔ P 12042987425 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 37, value 3771938. -/
theorem cell9_meet : iter 37 1338109714 = iter 37 12042987425 := by
  decide +kernel
/-- Cell 10 at j = 2268: u = 163 + 2268*2048 = 4645027, B = 2675535634, arrivals 125/171. -/
theorem cell10_arrivals :
    iter 125 2675535634 = 1 ∧ iter 171 24079820705 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2675535634 ↔ P 24079820705 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 170, value 2. -/
theorem cell10_meet : iter 170 2675535634 = iter 170 24079820705 := by
  decide +kernel
/-- Cell 11 at j = 2268: u = 1187 + 2268*4096 = 9290915, B = 5351567122, arrivals 118/172. -/
theorem cell11_arrivals :
    iter 118 5351567122 = 1 ∧ iter 172 48164104097 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5351567122 ↔ P 48164104097 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 171, value 2. -/
theorem cell11_meet : iter 171 5351567122 = iter 171 48164104097 := by
  decide +kernel
/-- Cell 12 at j = 2268: u = 7331 + 2268*8192 = 18586787, B = 10705989394, arrivals 116/146. -/
theorem cell12_arrivals :
    iter 116 10705989394 = 1 ∧ iter 146 96353904545 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10705989394 ↔ P 96353904545 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 145, value 2. -/
theorem cell12_meet : iter 145 10705989394 = iter 145 96353904545 := by
  decide +kernel
/-- Cell 13 at j = 2268: u = 3235 + 2268*16384 = 37162147, B = 21405396754, arrivals 117/193. -/
theorem cell13_arrivals :
    iter 117 21405396754 = 1 ∧ iter 193 192648570785 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21405396754 ↔ P 192648570785 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 192, value 2. -/
theorem cell13_meet : iter 192 21405396754 = iter 192 192648570785 := by
  decide +kernel
/-- Cell 14 at j = 2268: u = 11427 + 2268*32768 = 74329251, B = 42813648658, arrivals 194/156. -/
theorem cell14_arrivals :
    iter 194 42813648658 = 1 ∧ iter 156 385322837921 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42813648658 ↔ P 385322837921 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 193, value 2. -/
theorem cell14_meet : iter 193 42813648658 = iter 193 385322837921 := by
  decide +kernel
/-- Cell 16 at j = 2268: u = 27811 + 2268*131072 = 297299107, B = 171244285714, arrivals 131/134. -/
theorem cell16_arrivals :
    iter 131 171244285714 = 1 ∧ iter 134 1541198571425 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171244285714 ↔ P 1541198571425 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 171244285714 ≠ iter k 1541198571425 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2268: u = 224419 + 2268*262144 = 594767011, B = 342585798418, arrivals 121/151. -/
theorem cell17_arrivals :
    iter 121 342585798418 = 1 ∧ iter 151 3083272185761 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 342585798418 ↔ P 3083272185761 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 150, value 2. -/
theorem cell17_meet : iter 150 342585798418 = iter 150 3083272185761 := by
  decide +kernel
/-- Cell 18 at j = 2268: u = 93347 + 2268*524288 = 1189178531, B = 684966833938, arrivals 133/290. -/
theorem cell18_arrivals :
    iter 133 684966833938 = 1 ∧ iter 290 6164701505441 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 684966833938 ↔ P 6164701505441 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 684966833938 ≠ iter k 6164701505441 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2268: u = 409824419 + 2268*452984832 = 1027779423395, B = 592000947875602, arrivals 314/211. -/
theorem cell28_arrivals :
    iter 314 592000947875602 = 1 ∧ iter 211 5328008530880417 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 592000947875602 ↔ P 5328008530880417 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 592000947875602 ≠ iter k 5328008530880417 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 2268: [2, 4, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10455058 ≠ iter k 94095521 ∧
    iter k 41814802 ≠ iter k 376333217 ∧
    iter k 171244285714 ≠ iter k 1541198571425 ∧
    iter k 684966833938 ≠ iter k 6164701505441 ∧
    iter k 592000947875602 ≠ iter k 5328008530880417 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2268
