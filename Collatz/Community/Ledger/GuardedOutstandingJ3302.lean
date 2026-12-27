set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3302.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3302, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3302 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3302.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3302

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










/-- Cell 0 at j = 3302: u = 0 + 3302*2 = 6604, B = 3803986, arrivals 87/133. -/
theorem cell0_arrivals :
    iter 87 3803986 = 1 ∧ iter 133 34235873 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3803986 ↔ P 34235873 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 132, value 2. -/
theorem cell0_meet : iter 132 3803986 = iter 132 34235873 := by
  decide +kernel
/-- Cell 1 at j = 3302: u = 1 + 3302*4 = 13209, B = 7608466, arrivals 134/72. -/
theorem cell1_arrivals :
    iter 134 7608466 = 1 ∧ iter 72 68476193 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7608466 ↔ P 68476193 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 133, value 2. -/
theorem cell1_meet : iter 133 7608466 = iter 133 68476193 := by
  decide +kernel
/-- Cell 2 at j = 3302: u = 7 + 3302*8 = 26423, B = 15219730, arrivals 105/73. -/
theorem cell2_arrivals :
    iter 105 15219730 = 1 ∧ iter 73 136977569 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15219730 ↔ P 136977569 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 104, value 2. -/
theorem cell2_meet : iter 104 15219730 = iter 104 136977569 := by
  decide +kernel
/-- Cell 3 at j = 3302: u = 11 + 3302*16 = 52843, B = 30437650, arrivals 182/171. -/
theorem cell3_arrivals :
    iter 182 30437650 = 1 ∧ iter 171 273938849 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30437650 ↔ P 273938849 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30437650 ≠ iter k 273938849 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3302: u = 19 + 3302*32 = 105683, B = 60873490, arrivals 80/80. -/
theorem cell4_arrivals :
    iter 80 60873490 = 1 ∧ iter 80 547861409 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60873490 ↔ P 547861409 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 36, value 3088685. -/
theorem cell4_meet : iter 36 60873490 = iter 36 547861409 := by
  decide +kernel
/-- Cell 5 at j = 3302: u = 3 + 3302*64 = 211331, B = 121726738, arrivals 138/138. -/
theorem cell5_arrivals :
    iter 138 121726738 = 1 ∧ iter 138 1095540641 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121726738 ↔ P 1095540641 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 6854861. -/
theorem cell5_meet : iter 20 121726738 = iter 20 1095540641 := by
  decide +kernel
/-- Cell 6 at j = 3302: u = 99 + 3302*128 = 422755, B = 243506962, arrivals 204/204. -/
theorem cell6_arrivals :
    iter 204 243506962 = 1 ∧ iter 204 2191562657 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243506962 ↔ P 2191562657 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 90, value 47072. -/
theorem cell6_meet : iter 90 243506962 = iter 90 2191562657 := by
  decide +kernel
/-- Cell 7 at j = 3302: u = 35 + 3302*256 = 845347, B = 486919954, arrivals 175/167. -/
theorem cell7_arrivals :
    iter 175 486919954 = 1 ∧ iter 167 4382279585 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 486919954 ↔ P 4382279585 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 174, value 2. -/
theorem cell7_meet : iter 174 486919954 = iter 174 4382279585 := by
  decide +kernel
/-- Cell 8 at j = 3302: u = 419 + 3302*512 = 1691043, B = 974040850, arrivals 179/111. -/
theorem cell8_arrivals :
    iter 179 974040850 = 1 ∧ iter 111 8766367649 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 974040850 ↔ P 8766367649 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 178, value 2. -/
theorem cell8_meet : iter 178 974040850 = iter 178 8766367649 := by
  decide +kernel
/-- Cell 9 at j = 3302: u = 675 + 3302*1024 = 3381923, B = 1947987730, arrivals 180/196. -/
theorem cell9_arrivals :
    iter 180 1947987730 = 1 ∧ iter 196 17531889569 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1947987730 ↔ P 17531889569 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 195, value 2. -/
theorem cell9_meet : iter 195 1947987730 = iter 195 17531889569 := by
  decide +kernel
/-- Cell 10 at j = 3302: u = 163 + 3302*2048 = 6762659, B = 3895291666, arrivals 189/151. -/
theorem cell10_arrivals :
    iter 189 3895291666 = 1 ∧ iter 151 35057624993 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3895291666 ↔ P 35057624993 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 188, value 2. -/
theorem cell10_meet : iter 188 3895291666 = iter 188 35057624993 := by
  decide +kernel
/-- Cell 11 at j = 3302: u = 1187 + 3302*4096 = 13526179, B = 7791079186, arrivals 144/255. -/
theorem cell11_arrivals :
    iter 144 7791079186 = 1 ∧ iter 255 70119712673 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7791079186 ↔ P 70119712673 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7791079186 ≠ iter k 70119712673 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3302: u = 7331 + 3302*8192 = 27057315, B = 15585013522, arrivals 83/134. -/
theorem cell12_arrivals :
    iter 83 15585013522 = 1 ∧ iter 134 140265121697 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15585013522 ↔ P 140265121697 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15585013522 ≠ iter k 140265121697 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3302: u = 3235 + 3302*16384 = 54103203, B = 31163445010, arrivals 146/200. -/
theorem cell13_arrivals :
    iter 146 31163445010 = 1 ∧ iter 200 280471005089 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31163445010 ↔ P 280471005089 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 199, value 2. -/
theorem cell13_meet : iter 199 31163445010 = iter 199 280471005089 := by
  decide +kernel
/-- Cell 14 at j = 3302: u = 11427 + 3302*32768 = 108211363, B = 62329745170, arrivals 174/201. -/
theorem cell14_arrivals :
    iter 174 62329745170 = 1 ∧ iter 201 560967706529 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62329745170 ↔ P 560967706529 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 62329745170 ≠ iter k 560967706529 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3302: u = 27811 + 3302*131072 = 432827555, B = 249308671762, arrivals 195/214. -/
theorem cell16_arrivals :
    iter 195 249308671762 = 1 ∧ iter 214 2243778045857 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249308671762 ↔ P 2243778045857 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 249308671762 ≠ iter k 2243778045857 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3302: u = 224419 + 3302*262144 = 865823907, B = 498714570514, arrivals 204/204. -/
theorem cell17_arrivals :
    iter 204 498714570514 = 1 ∧ iter 204 4488431134625 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 498714570514 ↔ P 4488431134625 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 149, value 34445. -/
theorem cell17_meet : iter 149 498714570514 = iter 149 4488431134625 := by
  decide +kernel
/-- Cell 18 at j = 3302: u = 93347 + 3302*524288 = 1731292323, B = 997224378130, arrivals 151/151. -/
theorem cell18_arrivals :
    iter 151 997224378130 = 1 ∧ iter 151 8975019403169 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 997224378130 ↔ P 8975019403169 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 47, value 8235443. -/
theorem cell18_meet : iter 47 997224378130 = iter 47 8975019403169 := by
  decide +kernel
/-- Cell 28 at j = 3302: u = 409824419 + 3302*452984832 = 1496165739683, B = 861791466057490, arrivals 202/210. -/
theorem cell28_arrivals :
    iter 202 861791466057490 = 1 ∧ iter 210 7756123194517409 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 861791466057490 ↔ P 7756123194517409 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 209, value 2. -/
theorem cell28_meet : iter 209 861791466057490 = iter 209 7756123194517409 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3302: [3, 11, 12, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 30437650 ≠ iter k 273938849 ∧
    iter k 7791079186 ≠ iter k 70119712673 ∧
    iter k 15585013522 ≠ iter k 140265121697 ∧
    iter k 62329745170 ≠ iter k 560967706529 ∧
    iter k 249308671762 ≠ iter k 2243778045857 :=
  ⟨cell3_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3302
