set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 377.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 377, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 377 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 377.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ377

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










/-- Cell 0 at j = 377: u = 0 + 377*2 = 754, B = 434386, arrivals 33/149. -/
theorem cell0_arrivals :
    iter 33 434386 = 1 ∧ iter 149 3909473 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 434386 ↔ P 3909473 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 148, value 2. -/
theorem cell0_meet : iter 148 434386 = iter 148 3909473 := by
  decide +kernel
/-- Cell 1 at j = 377: u = 1 + 377*4 = 1509, B = 869266, arrivals 66/104. -/
theorem cell1_arrivals :
    iter 66 869266 = 1 ∧ iter 104 7823393 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 869266 ↔ P 7823393 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 103, value 2. -/
theorem cell1_meet : iter 103 869266 = iter 103 7823393 := by
  decide +kernel
/-- Cell 2 at j = 377: u = 7 + 377*8 = 3023, B = 1741330, arrivals 35/135. -/
theorem cell2_arrivals :
    iter 35 1741330 = 1 ∧ iter 135 15671969 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1741330 ↔ P 15671969 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 134, value 2. -/
theorem cell2_meet : iter 134 1741330 = iter 134 15671969 := by
  decide +kernel
/-- Cell 3 at j = 377: u = 11 + 377*16 = 6043, B = 3480850, arrivals 117/117. -/
theorem cell3_arrivals :
    iter 117 3480850 = 1 ∧ iter 117 31327649 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3480850 ↔ P 31327649 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 54, value 4421. -/
theorem cell3_meet : iter 54 3480850 = iter 54 31327649 := by
  decide +kernel
/-- Cell 4 at j = 377: u = 19 + 377*32 = 12083, B = 6959890, arrivals 145/164. -/
theorem cell4_arrivals :
    iter 145 6959890 = 1 ∧ iter 164 62639009 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6959890 ↔ P 62639009 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 6959890 ≠ iter k 62639009 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 377: u = 3 + 377*64 = 24131, B = 13899538, arrivals 135/108. -/
theorem cell5_arrivals :
    iter 135 13899538 = 1 ∧ iter 108 125095841 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13899538 ↔ P 125095841 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 13899538 ≠ iter k 125095841 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 377: u = 99 + 377*128 = 48355, B = 27852562, arrivals 147/147. -/
theorem cell6_arrivals :
    iter 147 27852562 = 1 ∧ iter 147 250673057 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27852562 ↔ P 250673057 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 3136952. -/
theorem cell6_meet : iter 19 27852562 = iter 19 250673057 := by
  decide +kernel
/-- Cell 7 at j = 377: u = 35 + 377*256 = 96547, B = 55611154, arrivals 129/129. -/
theorem cell7_arrivals :
    iter 129 55611154 = 1 ∧ iter 129 500500385 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55611154 ↔ P 500500385 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 8351093. -/
theorem cell7_meet : iter 17 55611154 = iter 17 500500385 := by
  decide +kernel
/-- Cell 8 at j = 377: u = 419 + 377*512 = 193443, B = 111423250, arrivals 111/111. -/
theorem cell8_arrivals :
    iter 111 111423250 = 1 ∧ iter 111 1002809249 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111423250 ↔ P 1002809249 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 30, value 496334. -/
theorem cell8_meet : iter 30 111423250 = iter 30 1002809249 := by
  decide +kernel
/-- Cell 9 at j = 377: u = 675 + 377*1024 = 386723, B = 222752530, arrivals 112/123. -/
theorem cell9_arrivals :
    iter 112 222752530 = 1 ∧ iter 123 2004772769 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222752530 ↔ P 2004772769 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 222752530 ≠ iter k 2004772769 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 377: u = 163 + 377*2048 = 772259, B = 444821266, arrivals 216/216. -/
theorem cell10_arrivals :
    iter 216 444821266 = 1 ∧ iter 216 4003391393 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 444821266 ↔ P 4003391393 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 139, value 389. -/
theorem cell10_meet : iter 139 444821266 = iter 139 4003391393 := by
  decide +kernel
/-- Cell 11 at j = 377: u = 1187 + 377*4096 = 1545379, B = 890138386, arrivals 114/114. -/
theorem cell11_arrivals :
    iter 114 890138386 = 1 ∧ iter 114 8011245473 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 890138386 ↔ P 8011245473 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 14098169. -/
theorem cell11_meet : iter 25 890138386 = iter 25 8011245473 := by
  decide +kernel
/-- Cell 12 at j = 377: u = 7331 + 377*8192 = 3095715, B = 1783131922, arrivals 115/199. -/
theorem cell12_arrivals :
    iter 115 1783131922 = 1 ∧ iter 199 16048187297 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1783131922 ↔ P 16048187297 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 198, value 2. -/
theorem cell12_meet : iter 198 1783131922 = iter 198 16048187297 := by
  decide +kernel
/-- Cell 13 at j = 377: u = 3235 + 377*16384 = 6180003, B = 3559681810, arrivals 146/146. -/
theorem cell13_arrivals :
    iter 146 3559681810 = 1 ∧ iter 146 32037136289 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3559681810 ↔ P 32037136289 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 40, value 3762836. -/
theorem cell13_meet : iter 40 3559681810 = iter 40 32037136289 := by
  decide +kernel
/-- Cell 14 at j = 377: u = 11427 + 377*32768 = 12364963, B = 7122218770, arrivals 201/147. -/
theorem cell14_arrivals :
    iter 201 7122218770 = 1 ∧ iter 147 64099968929 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7122218770 ↔ P 64099968929 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 200, value 2. -/
theorem cell14_meet : iter 200 7122218770 = iter 200 64099968929 := by
  decide +kernel
/-- Cell 16 at j = 377: u = 27811 + 377*131072 = 49441955, B = 28478566162, arrivals 100/100. -/
theorem cell16_arrivals :
    iter 100 28478566162 = 1 ∧ iter 100 256307095457 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28478566162 ↔ P 256307095457 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 21142901. -/
theorem cell16_meet : iter 31 28478566162 = iter 31 256307095457 := by
  decide +kernel
/-- Cell 17 at j = 377: u = 224419 + 377*262144 = 99052707, B = 57054359314, arrivals 223/120. -/
theorem cell17_arrivals :
    iter 223 57054359314 = 1 ∧ iter 120 513489233825 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57054359314 ↔ P 513489233825 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 57054359314 ≠ iter k 513489233825 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 377: u = 93347 + 377*524288 = 197749923, B = 113903955730, arrivals 159/224. -/
theorem cell18_arrivals :
    iter 159 113903955730 = 1 ∧ iter 224 1025135601569 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113903955730 ↔ P 1025135601569 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 113903955730 ≠ iter k 1025135601569 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 377: u = 409824419 + 377*452984832 = 171185106083, B = 98602621103890, arrivals 294/126. -/
theorem cell28_arrivals :
    iter 294 98602621103890 = 1 ∧ iter 126 887423589935009 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98602621103890 ↔ P 887423589935009 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 293, value 2. -/
theorem cell28_meet : iter 293 98602621103890 = iter 293 887423589935009 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 377: [4, 5, 9, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6959890 ≠ iter k 62639009 ∧
    iter k 13899538 ≠ iter k 125095841 ∧
    iter k 222752530 ≠ iter k 2004772769 ∧
    iter k 57054359314 ≠ iter k 513489233825 ∧
    iter k 113903955730 ≠ iter k 1025135601569 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ377
