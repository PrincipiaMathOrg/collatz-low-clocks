set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3855.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3855, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3855 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3855.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3855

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










/-- Cell 0 at j = 3855: u = 0 + 3855*2 = 7710, B = 4441042, arrivals 92/111. -/
theorem cell0_arrivals :
    iter 92 4441042 = 1 ∧ iter 111 39969377 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4441042 ↔ P 39969377 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4441042 ≠ iter k 39969377 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3855: u = 1 + 3855*4 = 15421, B = 8882578, arrivals 120/112. -/
theorem cell1_arrivals :
    iter 120 8882578 = 1 ∧ iter 112 79943201 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8882578 ↔ P 79943201 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 8882578 = iter 119 79943201 := by
  decide +kernel
/-- Cell 2 at j = 3855: u = 7 + 3855*8 = 30847, B = 17767954, arrivals 113/167. -/
theorem cell2_arrivals :
    iter 113 17767954 = 1 ∧ iter 167 159911585 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17767954 ↔ P 159911585 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 166, value 2. -/
theorem cell2_meet : iter 166 17767954 = iter 166 159911585 := by
  decide +kernel
/-- Cell 3 at j = 3855: u = 11 + 3855*16 = 61691, B = 35534098, arrivals 122/114. -/
theorem cell3_arrivals :
    iter 122 35534098 = 1 ∧ iter 114 319806881 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35534098 ↔ P 319806881 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 121, value 2. -/
theorem cell3_meet : iter 121 35534098 = iter 121 319806881 := by
  decide +kernel
/-- Cell 4 at j = 3855: u = 19 + 3855*32 = 123379, B = 71066386, arrivals 85/115. -/
theorem cell4_arrivals :
    iter 85 71066386 = 1 ∧ iter 115 639597473 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71066386 ↔ P 639597473 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 114, value 2. -/
theorem cell4_meet : iter 114 71066386 = iter 114 639597473 := by
  decide +kernel
/-- Cell 5 at j = 3855: u = 3 + 3855*64 = 246723, B = 142112530, arrivals 227/100. -/
theorem cell5_arrivals :
    iter 227 142112530 = 1 ∧ iter 100 1279012769 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142112530 ↔ P 1279012769 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 142112530 ≠ iter k 1279012769 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3855: u = 99 + 3855*128 = 493539, B = 284278546, arrivals 255/90. -/
theorem cell6_arrivals :
    iter 255 284278546 = 1 ∧ iter 90 2558506913 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284278546 ↔ P 2558506913 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 284278546 ≠ iter k 2558506913 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3855: u = 35 + 3855*256 = 986915, B = 568463122, arrivals 229/229. -/
theorem cell7_arrivals :
    iter 229 568463122 = 1 ∧ iter 229 5116168097 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 568463122 ↔ P 5116168097 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 128048627. -/
theorem cell7_meet : iter 18 568463122 = iter 18 5116168097 := by
  decide +kernel
/-- Cell 8 at j = 3855: u = 419 + 3855*512 = 1974179, B = 1137127186, arrivals 230/92. -/
theorem cell8_arrivals :
    iter 230 1137127186 = 1 ∧ iter 92 10234144673 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1137127186 ↔ P 10234144673 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 229, value 2. -/
theorem cell8_meet : iter 229 1137127186 = iter 229 10234144673 := by
  decide +kernel
/-- Cell 9 at j = 3855: u = 675 + 3855*1024 = 3948195, B = 2274160402, arrivals 104/139. -/
theorem cell9_arrivals :
    iter 104 2274160402 = 1 ∧ iter 139 20467443617 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2274160402 ↔ P 20467443617 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2274160402 ≠ iter k 20467443617 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3855: u = 163 + 3855*2048 = 7895203, B = 4547637010, arrivals 140/121. -/
theorem cell10_arrivals :
    iter 140 4547637010 = 1 ∧ iter 121 40928733089 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4547637010 ↔ P 40928733089 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4547637010 ≠ iter k 40928733089 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3855: u = 1187 + 3855*4096 = 15791267, B = 9095769874, arrivals 160/130. -/
theorem cell11_arrivals :
    iter 160 9095769874 = 1 ∧ iter 130 81861928865 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9095769874 ↔ P 81861928865 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 159, value 2. -/
theorem cell11_meet : iter 159 9095769874 = iter 159 81861928865 := by
  decide +kernel
/-- Cell 12 at j = 3855: u = 7331 + 3855*8192 = 31587491, B = 18194394898, arrivals 215/223. -/
theorem cell12_arrivals :
    iter 215 18194394898 = 1 ∧ iter 223 163749554081 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18194394898 ↔ P 163749554081 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 222, value 2. -/
theorem cell12_meet : iter 222 18194394898 = iter 222 163749554081 := by
  decide +kernel
/-- Cell 13 at j = 3855: u = 3235 + 3855*16384 = 63163555, B = 36382207762, arrivals 162/162. -/
theorem cell13_arrivals :
    iter 162 36382207762 = 1 ∧ iter 162 327439869857 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36382207762 ↔ P 327439869857 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 80, value 121961. -/
theorem cell13_meet : iter 80 36382207762 = iter 80 327439869857 := by
  decide +kernel
/-- Cell 14 at j = 3855: u = 11427 + 3855*32768 = 126332067, B = 72767270674, arrivals 144/144. -/
theorem cell14_arrivals :
    iter 144 72767270674 = 1 ∧ iter 144 654905436065 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72767270674 ↔ P 654905436065 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 86, value 926174. -/
theorem cell14_meet : iter 86 72767270674 = iter 86 654905436065 := by
  decide +kernel
/-- Cell 16 at j = 3855: u = 27811 + 3855*131072 = 505310371, B = 291058773778, arrivals 238/238. -/
theorem cell16_arrivals :
    iter 238 291058773778 = 1 ∧ iter 238 2619528964001 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291058773778 ↔ P 2619528964001 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 48, value 32449538. -/
theorem cell16_meet : iter 48 291058773778 = iter 48 2619528964001 := by
  decide +kernel
/-- Cell 17 at j = 3855: u = 224419 + 3855*262144 = 1010789539, B = 582214774546, arrivals 239/239. -/
theorem cell17_arrivals :
    iter 239 582214774546 = 1 ∧ iter 239 5239932970913 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 582214774546 ↔ P 5239932970913 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 54, value 246454832. -/
theorem cell17_meet : iter 54 582214774546 = iter 54 5239932970913 := by
  decide +kernel
/-- Cell 18 at j = 3855: u = 93347 + 3855*524288 = 2021223587, B = 1164224786194, arrivals 183/167. -/
theorem cell18_arrivals :
    iter 183 1164224786194 = 1 ∧ iter 167 10478023075745 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1164224786194 ↔ P 10478023075745 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 182, value 2. -/
theorem cell18_meet : iter 182 1164224786194 = iter 182 10478023075745 := by
  decide +kernel
/-- Cell 28 at j = 3855: u = 409824419 + 3855*452984832 = 1746666351779, B = 1006079818624786, arrivals 299/299. -/
theorem cell28_arrivals :
    iter 299 1006079818624786 = 1 ∧ iter 299 9054718367623073 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1006079818624786 ↔ P 9054718367623073 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 59, value 39926185976. -/
theorem cell28_meet : iter 59 1006079818624786 = iter 59 9054718367623073 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3855: [0, 5, 6, 9, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4441042 ≠ iter k 39969377 ∧
    iter k 142112530 ≠ iter k 1279012769 ∧
    iter k 284278546 ≠ iter k 2558506913 ∧
    iter k 2274160402 ≠ iter k 20467443617 ∧
    iter k 4547637010 ≠ iter k 40928733089 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ3855
