set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3057.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3057, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3057 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3057.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3057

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










/-- Cell 0 at j = 3057: u = 0 + 3057*2 = 6114, B = 3521746, arrivals 125/133. -/
theorem cell0_arrivals :
    iter 125 3521746 = 1 ∧ iter 133 31695713 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3521746 ↔ P 31695713 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 132, value 2. -/
theorem cell0_meet : iter 132 3521746 = iter 132 31695713 := by
  decide +kernel
/-- Cell 1 at j = 3057: u = 1 + 3057*4 = 12229, B = 7043986, arrivals 145/126. -/
theorem cell1_arrivals :
    iter 145 7043986 = 1 ∧ iter 126 63395873 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7043986 ↔ P 63395873 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7043986 ≠ iter k 63395873 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3057: u = 7 + 3057*8 = 24463, B = 14090770, arrivals 89/295. -/
theorem cell2_arrivals :
    iter 89 14090770 = 1 ∧ iter 295 126816929 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14090770 ↔ P 126816929 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 294, value 2. -/
theorem cell2_meet : iter 294 14090770 = iter 294 126816929 := by
  decide +kernel
/-- Cell 3 at j = 3057: u = 11 + 3057*16 = 48923, B = 28179730, arrivals 71/136. -/
theorem cell3_arrivals :
    iter 71 28179730 = 1 ∧ iter 136 253617569 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28179730 ↔ P 253617569 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28179730 ≠ iter k 253617569 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3057: u = 19 + 3057*32 = 97843, B = 56357650, arrivals 137/137. -/
theorem cell4_arrivals :
    iter 137 56357650 = 1 ∧ iter 137 507218849 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56357650 ↔ P 507218849 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 94, value 2045. -/
theorem cell4_meet : iter 94 56357650 = iter 94 507218849 := by
  decide +kernel
/-- Cell 5 at j = 3057: u = 3 + 3057*64 = 195651, B = 112695058, arrivals 138/92. -/
theorem cell5_arrivals :
    iter 138 112695058 = 1 ∧ iter 92 1014255521 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112695058 ↔ P 1014255521 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 137, value 2. -/
theorem cell5_meet : iter 137 112695058 = iter 137 1014255521 := by
  decide +kernel
/-- Cell 6 at j = 3057: u = 99 + 3057*128 = 391395, B = 225443602, arrivals 139/150. -/
theorem cell6_arrivals :
    iter 139 225443602 = 1 ∧ iter 150 2028992417 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225443602 ↔ P 2028992417 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 225443602 ≠ iter k 2028992417 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3057: u = 35 + 3057*256 = 782627, B = 450793234, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 450793234 = 1 ∧ iter 151 4057139105 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 450793234 ↔ P 4057139105 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 67695338. -/
theorem cell7_meet : iter 17 450793234 = iter 17 4057139105 := by
  decide +kernel
/-- Cell 8 at j = 3057: u = 419 + 3057*512 = 1565603, B = 901787410, arrivals 152/152. -/
theorem cell8_arrivals :
    iter 152 901787410 = 1 ∧ iter 152 8116086689 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 901787410 ↔ P 8116086689 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 76174229. -/
theorem cell8_meet : iter 21 901787410 = iter 21 8116086689 := by
  decide +kernel
/-- Cell 9 at j = 3057: u = 675 + 3057*1024 = 3131043, B = 1803480850, arrivals 126/126. -/
theorem cell9_arrivals :
    iter 126 1803480850 = 1 ∧ iter 126 16231327649 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1803480850 ↔ P 16231327649 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 76170260. -/
theorem cell9_meet : iter 22 1803480850 = iter 22 16231327649 := by
  decide +kernel
/-- Cell 10 at j = 3057: u = 163 + 3057*2048 = 6260899, B = 3606277906, arrivals 162/143. -/
theorem cell10_arrivals :
    iter 162 3606277906 = 1 ∧ iter 143 32456501153 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3606277906 ↔ P 32456501153 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3606277906 ≠ iter k 32456501153 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3057: u = 1187 + 3057*4096 = 12522659, B = 7213051666, arrivals 212/201. -/
theorem cell11_arrivals :
    iter 212 7213051666 = 1 ∧ iter 201 64917464993 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7213051666 ↔ P 64917464993 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7213051666 ≠ iter k 64917464993 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3057: u = 7331 + 3057*8192 = 25050275, B = 14428958482, arrivals 202/113. -/
theorem cell12_arrivals :
    iter 202 14428958482 = 1 ∧ iter 113 129860626337 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14428958482 ↔ P 129860626337 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14428958482 ≠ iter k 129860626337 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3057: u = 3235 + 3057*16384 = 50089123, B = 28851334930, arrivals 119/203. -/
theorem cell13_arrivals :
    iter 119 28851334930 = 1 ∧ iter 203 259662014369 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28851334930 ↔ P 259662014369 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 202, value 2. -/
theorem cell13_meet : iter 202 28851334930 = iter 202 259662014369 := by
  decide +kernel
/-- Cell 14 at j = 3057: u = 11427 + 3057*32768 = 100183203, B = 57705525010, arrivals 139/139. -/
theorem cell14_arrivals :
    iter 139 57705525010 = 1 ∧ iter 139 519349725089 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57705525010 ↔ P 519349725089 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 54, value 73281233. -/
theorem cell14_meet : iter 54 57705525010 = iter 54 519349725089 := by
  decide +kernel
/-- Cell 16 at j = 3057: u = 27811 + 3057*131072 = 400714915, B = 230811791122, arrivals 84/290. -/
theorem cell16_arrivals :
    iter 84 230811791122 = 1 ∧ iter 290 2077306120097 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230811791122 ↔ P 2077306120097 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 289, value 2. -/
theorem cell16_meet : iter 289 230811791122 = iter 289 2077306120097 := by
  decide +kernel
/-- Cell 17 at j = 3057: u = 224419 + 3057*262144 = 801598627, B = 461720809234, arrivals 150/150. -/
theorem cell17_arrivals :
    iter 150 461720809234 = 1 ∧ iter 150 4155487283105 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 461720809234 ↔ P 4155487283105 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 95, value 34445. -/
theorem cell17_meet : iter 95 461720809234 = iter 95 4155487283105 := by
  decide +kernel
/-- Cell 18 at j = 3057: u = 93347 + 3057*524288 = 1602841763, B = 923236855570, arrivals 124/208. -/
theorem cell18_arrivals :
    iter 124 923236855570 = 1 ∧ iter 208 8309131700129 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 923236855570 ↔ P 8309131700129 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 207, value 2. -/
theorem cell18_meet : iter 207 923236855570 = iter 207 8309131700129 := by
  decide +kernel
/-- Cell 28 at j = 3057: u = 409824419 + 3057*452984832 = 1385184455843, B = 797866246565650, arrivals 194/194. -/
theorem cell28_arrivals :
    iter 194 797866246565650 = 1 ∧ iter 194 7180796219090849 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 797866246565650 ↔ P 7180796219090849 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 96, value 3305711. -/
theorem cell28_meet : iter 96 797866246565650 = iter 96 7180796219090849 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3057: [1, 3, 6, 10, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7043986 ≠ iter k 63395873 ∧
    iter k 28179730 ≠ iter k 253617569 ∧
    iter k 225443602 ≠ iter k 2028992417 ∧
    iter k 3606277906 ≠ iter k 32456501153 ∧
    iter k 7213051666 ≠ iter k 64917464993 ∧
    iter k 14428958482 ≠ iter k 129860626337 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ3057
