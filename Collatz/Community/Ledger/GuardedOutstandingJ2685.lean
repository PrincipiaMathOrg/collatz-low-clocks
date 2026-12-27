set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2685.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2685, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2685 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2685.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2685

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










/-- Cell 0 at j = 2685: u = 0 + 2685*2 = 5370, B = 3093202, arrivals 39/109. -/
theorem cell0_arrivals :
    iter 39 3093202 = 1 ∧ iter 109 27838817 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3093202 ↔ P 27838817 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 108, value 2. -/
theorem cell0_meet : iter 108 3093202 = iter 108 27838817 := by
  decide +kernel
/-- Cell 1 at j = 2685: u = 1 + 2685*4 = 10741, B = 6186898, arrivals 40/232. -/
theorem cell1_arrivals :
    iter 40 6186898 = 1 ∧ iter 232 55682081 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6186898 ↔ P 55682081 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 231, value 2. -/
theorem cell1_meet : iter 231 6186898 = iter 231 55682081 := by
  decide +kernel
/-- Cell 2 at j = 2685: u = 7 + 2685*8 = 21487, B = 12376594, arrivals 130/111. -/
theorem cell2_arrivals :
    iter 130 12376594 = 1 ∧ iter 111 111389345 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12376594 ↔ P 111389345 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12376594 ≠ iter k 111389345 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2685: u = 11 + 2685*16 = 42971, B = 24751378, arrivals 123/123. -/
theorem cell3_arrivals :
    iter 123 24751378 = 1 ∧ iter 123 222762401 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24751378 ↔ P 222762401 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 26, value 588026. -/
theorem cell3_meet : iter 26 24751378 = iter 26 222762401 := by
  decide +kernel
/-- Cell 4 at j = 2685: u = 19 + 2685*32 = 85939, B = 49500946, arrivals 124/113. -/
theorem cell4_arrivals :
    iter 124 49500946 = 1 ∧ iter 113 445508513 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49500946 ↔ P 445508513 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 49500946 ≠ iter k 445508513 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2685: u = 3 + 2685*64 = 171843, B = 98981650, arrivals 217/217. -/
theorem cell5_arrivals :
    iter 217 98981650 = 1 ∧ iter 217 890834849 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98981650 ↔ P 890834849 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 171, value 5690. -/
theorem cell5_meet : iter 171 98981650 = iter 171 890834849 := by
  decide +kernel
/-- Cell 6 at j = 2685: u = 99 + 2685*128 = 343779, B = 198016786, arrivals 126/115. -/
theorem cell6_arrivals :
    iter 126 198016786 = 1 ∧ iter 115 1782151073 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198016786 ↔ P 1782151073 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 198016786 ≠ iter k 1782151073 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2685: u = 35 + 2685*256 = 687395, B = 395939602, arrivals 116/116. -/
theorem cell7_arrivals :
    iter 116 395939602 = 1 ∧ iter 116 3563456417 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 395939602 ↔ P 3563456417 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 80, value 443. -/
theorem cell7_meet : iter 80 395939602 = iter 80 3563456417 := by
  decide +kernel
/-- Cell 8 at j = 2685: u = 419 + 2685*512 = 1375139, B = 792080146, arrivals 117/117. -/
theorem cell8_arrivals :
    iter 117 792080146 = 1 ∧ iter 117 7128721313 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 792080146 ↔ P 7128721313 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 28, value 14113244. -/
theorem cell8_meet : iter 28 792080146 = iter 28 7128721313 := by
  decide +kernel
/-- Cell 9 at j = 2685: u = 675 + 2685*1024 = 2750115, B = 1584066322, arrivals 118/118. -/
theorem cell9_arrivals :
    iter 118 1584066322 = 1 ∧ iter 118 14256596897 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1584066322 ↔ P 14256596897 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 34, value 11907344. -/
theorem cell9_meet : iter 34 1584066322 = iter 34 14256596897 := by
  decide +kernel
/-- Cell 10 at j = 2685: u = 163 + 2685*2048 = 5499043, B = 3167448850, arrivals 119/119. -/
theorem cell10_arrivals :
    iter 119 3167448850 = 1 ∧ iter 119 28507039649 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3167448850 ↔ P 28507039649 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 83, value 443. -/
theorem cell10_meet : iter 83 3167448850 = iter 83 28507039649 := by
  decide +kernel
/-- Cell 11 at j = 2685: u = 1187 + 2685*4096 = 10998947, B = 6335393554, arrivals 204/150. -/
theorem cell11_arrivals :
    iter 204 6335393554 = 1 ∧ iter 150 57018541985 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6335393554 ↔ P 57018541985 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 203, value 2. -/
theorem cell11_meet : iter 203 6335393554 = iter 203 57018541985 := by
  decide +kernel
/-- Cell 12 at j = 2685: u = 7331 + 2685*8192 = 22002851, B = 12673642258, arrivals 132/148. -/
theorem cell12_arrivals :
    iter 132 12673642258 = 1 ∧ iter 148 114062780321 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12673642258 ↔ P 114062780321 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 147, value 2. -/
theorem cell12_meet : iter 147 12673642258 = iter 147 114062780321 := by
  decide +kernel
/-- Cell 13 at j = 2685: u = 3235 + 2685*16384 = 43994275, B = 25340702482, arrivals 122/152. -/
theorem cell13_arrivals :
    iter 122 25340702482 = 1 ∧ iter 152 228066322337 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25340702482 ↔ P 228066322337 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 151, value 2. -/
theorem cell13_meet : iter 151 25340702482 = iter 151 228066322337 := by
  decide +kernel
/-- Cell 14 at j = 2685: u = 11427 + 2685*32768 = 87993507, B = 50684260114, arrivals 245/123. -/
theorem cell14_arrivals :
    iter 245 50684260114 = 1 ∧ iter 123 456158341025 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50684260114 ↔ P 456158341025 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 244, value 2. -/
theorem cell14_meet : iter 244 50684260114 = iter 244 456158341025 := by
  decide +kernel
/-- Cell 16 at j = 2685: u = 27811 + 2685*131072 = 351956131, B = 202726731538, arrivals 139/125. -/
theorem cell16_arrivals :
    iter 139 202726731538 = 1 ∧ iter 125 1824540583841 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202726731538 ↔ P 1824540583841 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 138, value 2. -/
theorem cell16_meet : iter 138 202726731538 = iter 138 1824540583841 := by
  decide +kernel
/-- Cell 17 at j = 2685: u = 224419 + 2685*262144 = 704081059, B = 405550690066, arrivals 172/153. -/
theorem cell17_arrivals :
    iter 172 405550690066 = 1 ∧ iter 153 3649956210593 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 405550690066 ↔ P 3649956210593 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 405550690066 ≠ iter k 3649956210593 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2685: u = 93347 + 2685*524288 = 1407806627, B = 810896617234, arrivals 154/154. -/
theorem cell18_arrivals :
    iter 154 810896617234 = 1 ∧ iter 154 7298069555105 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 810896617234 ↔ P 7298069555105 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 92, value 17921. -/
theorem cell18_meet : iter 92 810896617234 = iter 92 7298069555105 := by
  decide +kernel
/-- Cell 28 at j = 2685: u = 409824419 + 2685*452984832 = 1216674098339, B = 700804280643346, arrivals 132/216. -/
theorem cell28_arrivals :
    iter 132 700804280643346 = 1 ∧ iter 216 6307238525790113 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 700804280643346 ↔ P 6307238525790113 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 215, value 2. -/
theorem cell28_meet : iter 215 700804280643346 = iter 215 6307238525790113 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2685: [2, 4, 6, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12376594 ≠ iter k 111389345 ∧
    iter k 49500946 ≠ iter k 445508513 ∧
    iter k 198016786 ≠ iter k 1782151073 ∧
    iter k 405550690066 ≠ iter k 3649956210593 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2685
