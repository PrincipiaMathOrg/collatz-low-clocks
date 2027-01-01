set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3365.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3365, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3365 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3365.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3365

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










/-- Cell 0 at j = 3365: u = 0 + 3365*2 = 6730, B = 3876562, arrivals 76/122. -/
theorem cell0_arrivals :
    iter 76 3876562 = 1 ∧ iter 122 34889057 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3876562 ↔ P 34889057 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 121, value 2. -/
theorem cell0_meet : iter 121 3876562 = iter 121 34889057 := by
  decide +kernel
/-- Cell 1 at j = 3365: u = 1 + 3365*4 = 13461, B = 7753618, arrivals 115/142. -/
theorem cell1_arrivals :
    iter 115 7753618 = 1 ∧ iter 142 69782561 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7753618 ↔ P 69782561 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7753618 ≠ iter k 69782561 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3365: u = 7 + 3365*8 = 26927, B = 15510034, arrivals 116/124. -/
theorem cell2_arrivals :
    iter 116 15510034 = 1 ∧ iter 124 139590305 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15510034 ↔ P 139590305 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 123, value 2. -/
theorem cell2_meet : iter 123 15510034 = iter 123 139590305 := by
  decide +kernel
/-- Cell 3 at j = 3365: u = 11 + 3365*16 = 53851, B = 31018258, arrivals 144/144. -/
theorem cell3_arrivals :
    iter 144 31018258 = 1 ∧ iter 144 279164321 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31018258 ↔ P 279164321 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 24, value 2947637. -/
theorem cell3_meet : iter 24 31018258 = iter 24 279164321 := by
  decide +kernel
/-- Cell 4 at j = 3365: u = 19 + 3365*32 = 107699, B = 62034706, arrivals 145/80. -/
theorem cell4_arrivals :
    iter 145 62034706 = 1 ∧ iter 80 558312353 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62034706 ↔ P 558312353 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 62034706 ≠ iter k 558312353 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3365: u = 3 + 3365*64 = 215363, B = 124049170, arrivals 157/157. -/
theorem cell5_arrivals :
    iter 157 124049170 = 1 ∧ iter 157 1116442529 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124049170 ↔ P 1116442529 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 23576552. -/
theorem cell5_meet : iter 23 124049170 = iter 23 1116442529 := by
  decide +kernel
/-- Cell 6 at j = 3365: u = 99 + 3365*128 = 430819, B = 248151826, arrivals 185/185. -/
theorem cell6_arrivals :
    iter 185 248151826 = 1 ∧ iter 185 2233366433 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248151826 ↔ P 2233366433 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 47163269. -/
theorem cell6_meet : iter 23 248151826 = iter 23 2233366433 := by
  decide +kernel
/-- Cell 7 at j = 3365: u = 35 + 3365*256 = 861475, B = 496209682, arrivals 148/186. -/
theorem cell7_arrivals :
    iter 148 496209682 = 1 ∧ iter 186 4465887137 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 496209682 ↔ P 4465887137 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 185, value 2. -/
theorem cell7_meet : iter 185 496209682 = iter 185 4465887137 := by
  decide +kernel
/-- Cell 8 at j = 3365: u = 419 + 3365*512 = 1723299, B = 992620306, arrivals 111/111. -/
theorem cell8_arrivals :
    iter 111 992620306 = 1 ∧ iter 111 8933582753 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 992620306 ↔ P 8933582753 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 31442591. -/
theorem cell8_meet : iter 24 992620306 = iter 24 8933582753 := by
  decide +kernel
/-- Cell 9 at j = 3365: u = 675 + 3365*1024 = 3446435, B = 1985146642, arrivals 112/112. -/
theorem cell9_arrivals :
    iter 112 1985146642 = 1 ∧ iter 112 17866319777 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1985146642 ↔ P 17866319777 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 41, value 9442982. -/
theorem cell9_meet : iter 41 1985146642 = iter 41 17866319777 := by
  decide +kernel
/-- Cell 10 at j = 3365: u = 163 + 3365*2048 = 6891683, B = 3969609490, arrivals 78/197. -/
theorem cell10_arrivals :
    iter 78 3969609490 = 1 ∧ iter 197 35726485409 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3969609490 ↔ P 35726485409 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3969609490 ≠ iter k 35726485409 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3365: u = 1187 + 3365*4096 = 13784227, B = 7939714834, arrivals 133/114. -/
theorem cell11_arrivals :
    iter 133 7939714834 = 1 ∧ iter 114 71457433505 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7939714834 ↔ P 71457433505 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7939714834 ≠ iter k 71457433505 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3365: u = 7331 + 3365*8192 = 27573411, B = 15882284818, arrivals 126/164. -/
theorem cell12_arrivals :
    iter 126 15882284818 = 1 ∧ iter 164 142940563361 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15882284818 ↔ P 142940563361 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 163, value 2. -/
theorem cell12_meet : iter 163 15882284818 = iter 163 142940563361 := by
  decide +kernel
/-- Cell 13 at j = 3365: u = 3235 + 3365*16384 = 55135395, B = 31757987602, arrivals 116/154. -/
theorem cell13_arrivals :
    iter 116 31757987602 = 1 ∧ iter 154 285821888417 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31757987602 ↔ P 285821888417 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 153, value 2. -/
theorem cell13_meet : iter 153 31757987602 = iter 153 285821888417 := by
  decide +kernel
/-- Cell 14 at j = 3365: u = 11427 + 3365*32768 = 110275747, B = 63518830354, arrivals 155/117. -/
theorem cell14_arrivals :
    iter 155 63518830354 = 1 ∧ iter 117 571669473185 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63518830354 ↔ P 571669473185 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 154, value 2. -/
theorem cell14_meet : iter 154 63518830354 = iter 154 571669473185 := by
  decide +kernel
/-- Cell 16 at j = 3365: u = 27811 + 3365*131072 = 441085091, B = 254065012498, arrivals 203/168. -/
theorem cell16_arrivals :
    iter 203 254065012498 = 1 ∧ iter 168 2286585112481 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254065012498 ↔ P 2286585112481 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 254065012498 ≠ iter k 2286585112481 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3365: u = 224419 + 3365*262144 = 882338979, B = 508227251986, arrivals 166/139. -/
theorem cell17_arrivals :
    iter 166 508227251986 = 1 ∧ iter 139 4574045267873 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 508227251986 ↔ P 4574045267873 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 508227251986 ≠ iter k 4574045267873 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3365: u = 93347 + 3365*524288 = 1764322467, B = 1016249741074, arrivals 197/205. -/
theorem cell18_arrivals :
    iter 197 1016249741074 = 1 ∧ iter 205 9146247669665 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1016249741074 ↔ P 9146247669665 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 204, value 2. -/
theorem cell18_meet : iter 204 1016249741074 = iter 204 9146247669665 := by
  decide +kernel
/-- Cell 28 at j = 3365: u = 409824419 + 3365*452984832 = 1524703784099, B = 878229379641106, arrivals 240/308. -/
theorem cell28_arrivals :
    iter 240 878229379641106 = 1 ∧ iter 308 7904064416769953 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 878229379641106 ↔ P 7904064416769953 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 307, value 2. -/
theorem cell28_meet : iter 307 878229379641106 = iter 307 7904064416769953 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3365: [1, 4, 10, 11, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7753618 ≠ iter k 69782561 ∧
    iter k 62034706 ≠ iter k 558312353 ∧
    iter k 3969609490 ≠ iter k 35726485409 ∧
    iter k 7939714834 ≠ iter k 71457433505 ∧
    iter k 254065012498 ≠ iter k 2286585112481 ∧
    iter k 508227251986 ≠ iter k 4574045267873 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3365
