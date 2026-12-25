set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 914.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 914, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 914 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 914.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ914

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










/-- Cell 0 at j = 914: u = 0 + 914*2 = 1828, B = 1053010, arrivals 128/128. -/
theorem cell0_arrivals :
    iter 128 1053010 = 1 ∧ iter 128 9477089 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1053010 ↔ P 9477089 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 28, value 56288. -/
theorem cell0_meet : iter 28 1053010 = iter 28 9477089 := by
  decide +kernel
/-- Cell 1 at j = 914: u = 1 + 914*4 = 3657, B = 2106514, arrivals 110/175. -/
theorem cell1_arrivals :
    iter 110 2106514 = 1 ∧ iter 175 18958625 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2106514 ↔ P 18958625 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2106514 ≠ iter k 18958625 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 914: u = 7 + 914*8 = 7319, B = 4215826, arrivals 111/336. -/
theorem cell2_arrivals :
    iter 111 4215826 = 1 ∧ iter 336 37942433 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4215826 ↔ P 37942433 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4215826 ≠ iter k 37942433 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 914: u = 11 + 914*16 = 14635, B = 8429842, arrivals 93/93. -/
theorem cell3_arrivals :
    iter 93 8429842 = 1 ∧ iter 93 75868577 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8429842 ↔ P 75868577 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 44, value 1218017. -/
theorem cell3_meet : iter 44 8429842 = iter 44 75868577 := by
  decide +kernel
/-- Cell 4 at j = 914: u = 19 + 914*32 = 29267, B = 16857874, arrivals 105/178. -/
theorem cell4_arrivals :
    iter 105 16857874 = 1 ∧ iter 178 151720865 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16857874 ↔ P 151720865 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 16857874 ≠ iter k 151720865 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 914: u = 3 + 914*64 = 58499, B = 33695506, arrivals 179/198. -/
theorem cell5_arrivals :
    iter 179 33695506 = 1 ∧ iter 198 303259553 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33695506 ↔ P 303259553 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 33695506 ≠ iter k 303259553 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 914: u = 99 + 914*128 = 117091, B = 67444498, arrivals 126/126. -/
theorem cell6_arrivals :
    iter 126 67444498 = 1 ∧ iter 126 607000481 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67444498 ↔ P 607000481 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 32446514. -/
theorem cell6_meet : iter 28 67444498 = iter 28 607000481 := by
  decide +kernel
/-- Cell 7 at j = 914: u = 35 + 914*256 = 234019, B = 134795026, arrivals 181/92. -/
theorem cell7_arrivals :
    iter 181 134795026 = 1 ∧ iter 92 1213155233 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134795026 ↔ P 1213155233 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 134795026 ≠ iter k 1213155233 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 914: u = 419 + 914*512 = 468387, B = 269790994, arrivals 93/93. -/
theorem cell8_arrivals :
    iter 93 269790994 = 1 ∧ iter 93 2428118945 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269790994 ↔ P 2428118945 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 45578639. -/
theorem cell8_meet : iter 20 269790994 = iter 20 2428118945 := by
  decide +kernel
/-- Cell 9 at j = 914: u = 675 + 914*1024 = 936611, B = 539488018, arrivals 99/99. -/
theorem cell9_arrivals :
    iter 99 539488018 = 1 ∧ iter 99 4855392161 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 539488018 ↔ P 4855392161 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 17089013. -/
theorem cell9_meet : iter 24 539488018 = iter 24 4855392161 := by
  decide +kernel
/-- Cell 10 at j = 914: u = 163 + 914*2048 = 1872035, B = 1078292242, arrivals 138/211. -/
theorem cell10_arrivals :
    iter 138 1078292242 = 1 ∧ iter 211 9704630177 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1078292242 ↔ P 9704630177 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1078292242 ≠ iter k 9704630177 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 914: u = 1187 + 914*4096 = 3744931, B = 2157080338, arrivals 180/131. -/
theorem cell11_arrivals :
    iter 180 2157080338 = 1 ∧ iter 131 19413723041 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2157080338 ↔ P 19413723041 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2157080338 ≠ iter k 19413723041 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 914: u = 7331 + 914*8192 = 7494819, B = 4317015826, arrivals 159/159. -/
theorem cell12_arrivals :
    iter 159 4317015826 = 1 ∧ iter 159 38853142433 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4317015826 ↔ P 38853142433 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 63, value 2601929. -/
theorem cell12_meet : iter 63 4317015826 = iter 63 38853142433 := by
  decide +kernel
/-- Cell 13 at j = 914: u = 3235 + 914*16384 = 14978211, B = 8627449618, arrivals 149/225. -/
theorem cell13_arrivals :
    iter 149 8627449618 = 1 ∧ iter 225 77647046561 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8627449618 ↔ P 77647046561 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 224, value 2. -/
theorem cell13_meet : iter 224 8627449618 = iter 224 77647046561 := by
  decide +kernel
/-- Cell 14 at j = 914: u = 11427 + 914*32768 = 29961379, B = 17257754386, arrivals 134/134. -/
theorem cell14_arrivals :
    iter 134 17257754386 = 1 ∧ iter 134 155319789473 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17257754386 ↔ P 155319789473 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 91, value 185348. -/
theorem cell14_meet : iter 91 17257754386 = iter 91 155319789473 := by
  decide +kernel
/-- Cell 16 at j = 914: u = 27811 + 914*131072 = 119827619, B = 69020708626, arrivals 101/101. -/
theorem cell16_arrivals :
    iter 101 69020708626 = 1 ∧ iter 101 621186377633 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69020708626 ↔ P 621186377633 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 76862963. -/
theorem cell16_meet : iter 32 69020708626 = iter 32 621186377633 := by
  decide +kernel
/-- Cell 17 at j = 914: u = 224419 + 914*262144 = 239824035, B = 138138644242, arrivals 156/229. -/
theorem cell17_arrivals :
    iter 156 138138644242 = 1 ∧ iter 229 1243247798177 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138138644242 ↔ P 1243247798177 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 138138644242 ≠ iter k 1243247798177 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 914: u = 93347 + 914*524288 = 479292579, B = 276072525586, arrivals 192/192. -/
theorem cell18_arrivals :
    iter 192 276072525586 = 1 ∧ iter 192 2484652730273 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276072525586 ↔ P 2484652730273 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 97, value 1250768. -/
theorem cell18_meet : iter 97 276072525586 = iter 97 2484652730273 := by
  decide +kernel
/-- Cell 28 at j = 914: u = 409824419 + 914*452984832 = 414437960867, B = 238716265459474, arrivals 162/208. -/
theorem cell28_arrivals :
    iter 162 238716265459474 = 1 ∧ iter 208 2148446389135265 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238716265459474 ↔ P 2148446389135265 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 207, value 2. -/
theorem cell28_meet : iter 207 238716265459474 = iter 207 2148446389135265 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 914: [1, 2, 4, 5, 7, 10, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2106514 ≠ iter k 18958625 ∧
    iter k 4215826 ≠ iter k 37942433 ∧
    iter k 16857874 ≠ iter k 151720865 ∧
    iter k 33695506 ≠ iter k 303259553 ∧
    iter k 134795026 ≠ iter k 1213155233 ∧
    iter k 1078292242 ≠ iter k 9704630177 ∧
    iter k 2157080338 ≠ iter k 19413723041 ∧
    iter k 138138644242 ≠ iter k 1243247798177 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ914
