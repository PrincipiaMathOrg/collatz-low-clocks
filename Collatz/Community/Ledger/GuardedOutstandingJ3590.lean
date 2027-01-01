set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3590.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3590, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3590 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3590.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3590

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










/-- Cell 0 at j = 3590: u = 0 + 3590*2 = 7180, B = 4135762, arrivals 130/111. -/
theorem cell0_arrivals :
    iter 130 4135762 = 1 ∧ iter 111 37221857 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4135762 ↔ P 37221857 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4135762 ≠ iter k 37221857 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3590: u = 1 + 3590*4 = 14361, B = 8272018, arrivals 112/131. -/
theorem cell1_arrivals :
    iter 112 8272018 = 1 ∧ iter 131 74448161 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8272018 ↔ P 74448161 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8272018 ≠ iter k 74448161 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3590: u = 7 + 3590*8 = 28727, B = 16546834, arrivals 132/132. -/
theorem cell2_arrivals :
    iter 132 16546834 = 1 ∧ iter 132 148921505 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16546834 ↔ P 148921505 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 119, value 29. -/
theorem cell2_meet : iter 119 16546834 = iter 119 148921505 := by
  decide +kernel
/-- Cell 3 at j = 3590: u = 11 + 3590*16 = 57451, B = 33091858, arrivals 171/141. -/
theorem cell3_arrivals :
    iter 171 33091858 = 1 ∧ iter 141 297826721 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33091858 ↔ P 297826721 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 170, value 2. -/
theorem cell3_meet : iter 170 33091858 = iter 170 297826721 := by
  decide +kernel
/-- Cell 4 at j = 3590: u = 19 + 3590*32 = 114899, B = 66181906, arrivals 115/172. -/
theorem cell4_arrivals :
    iter 115 66181906 = 1 ∧ iter 172 595637153 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66181906 ↔ P 595637153 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 66181906 ≠ iter k 595637153 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3590: u = 3 + 3590*64 = 229763, B = 132343570, arrivals 116/135. -/
theorem cell5_arrivals :
    iter 116 132343570 = 1 ∧ iter 135 1191092129 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132343570 ↔ P 1191092129 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 132343570 ≠ iter k 1191092129 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3590: u = 99 + 3590*128 = 459619, B = 264740626, arrivals 144/304. -/
theorem cell6_arrivals :
    iter 144 264740626 = 1 ∧ iter 304 2382665633 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264740626 ↔ P 2382665633 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 303, value 2. -/
theorem cell6_meet : iter 303 264740626 = iter 303 2382665633 := by
  decide +kernel
/-- Cell 7 at j = 3590: u = 35 + 3590*256 = 919075, B = 529387282, arrivals 118/118. -/
theorem cell7_arrivals :
    iter 118 529387282 = 1 ∧ iter 118 4764485537 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 529387282 ↔ P 4764485537 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 60, value 3503. -/
theorem cell7_meet : iter 60 529387282 = iter 60 4764485537 := by
  decide +kernel
/-- Cell 8 at j = 3590: u = 419 + 3590*512 = 1838499, B = 1058975506, arrivals 119/119. -/
theorem cell8_arrivals :
    iter 119 1058975506 = 1 ∧ iter 119 9530779553 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1058975506 ↔ P 9530779553 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 61, value 3503. -/
theorem cell8_meet : iter 61 1058975506 = iter 61 9530779553 := by
  decide +kernel
/-- Cell 9 at j = 3590: u = 675 + 3590*1024 = 3676835, B = 2117857042, arrivals 204/288. -/
theorem cell9_arrivals :
    iter 204 2117857042 = 1 ∧ iter 288 19060713377 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2117857042 ↔ P 19060713377 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 287, value 2. -/
theorem cell9_meet : iter 287 2117857042 = iter 287 19060713377 := by
  decide +kernel
/-- Cell 10 at j = 3590: u = 163 + 3590*2048 = 7352483, B = 4235030290, arrivals 205/121. -/
theorem cell10_arrivals :
    iter 205 4235030290 = 1 ∧ iter 121 38115272609 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4235030290 ↔ P 38115272609 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 204, value 2. -/
theorem cell10_meet : iter 204 4235030290 = iter 204 38115272609 := by
  decide +kernel
/-- Cell 11 at j = 3590: u = 1187 + 3590*4096 = 14705827, B = 8470556434, arrivals 187/187. -/
theorem cell11_arrivals :
    iter 187 8470556434 = 1 ∧ iter 187 76235007905 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8470556434 ↔ P 76235007905 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 46, value 305974172. -/
theorem cell11_meet : iter 46 8470556434 = iter 46 76235007905 := by
  decide +kernel
/-- Cell 12 at j = 3590: u = 7331 + 3590*8192 = 29416611, B = 16943968018, arrivals 142/142. -/
theorem cell12_arrivals :
    iter 142 16943968018 = 1 ∧ iter 142 152495712161 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16943968018 ↔ P 152495712161 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 129, value 29. -/
theorem cell12_meet : iter 129 16943968018 = iter 129 152495712161 := by
  decide +kernel
/-- Cell 13 at j = 3590: u = 3235 + 3590*16384 = 58821795, B = 33881354002, arrivals 189/189. -/
theorem cell13_arrivals :
    iter 189 33881354002 = 1 ∧ iter 189 304932186017 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33881354002 ↔ P 304932186017 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 89, value 1455428. -/
theorem cell13_meet : iter 89 33881354002 = iter 89 304932186017 := by
  decide +kernel
/-- Cell 14 at j = 3590: u = 11427 + 3590*32768 = 117648547, B = 67765563154, arrivals 209/125. -/
theorem cell14_arrivals :
    iter 209 67765563154 = 1 ∧ iter 125 609890068385 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67765563154 ↔ P 609890068385 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 208, value 2. -/
theorem cell14_meet : iter 208 67765563154 = iter 208 609890068385 := by
  decide +kernel
/-- Cell 16 at j = 3590: u = 27811 + 3590*131072 = 470576291, B = 271051943698, arrivals 211/184. -/
theorem cell16_arrivals :
    iter 211 271051943698 = 1 ∧ iter 184 2439467493281 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271051943698 ↔ P 2439467493281 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 271051943698 ≠ iter k 2439467493281 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3590: u = 224419 + 3590*262144 = 941321379, B = 542201114386, arrivals 212/212. -/
theorem cell17_arrivals :
    iter 212 542201114386 = 1 ∧ iter 212 4879810029473 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 542201114386 ↔ P 4879810029473 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 206, value 20. -/
theorem cell17_meet : iter 206 542201114386 = iter 206 4879810029473 := by
  decide +kernel
/-- Cell 18 at j = 3590: u = 93347 + 3590*524288 = 1882287267, B = 1084197465874, arrivals 129/129. -/
theorem cell18_arrivals :
    iter 129 1084197465874 = 1 ∧ iter 129 9757777192865 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1084197465874 ↔ P 9757777192865 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 111, value 101. -/
theorem cell18_meet : iter 111 1084197465874 = iter 111 9757777192865 := by
  decide +kernel
/-- Cell 28 at j = 3590: u = 409824419 + 3590*452984832 = 1626625371299, B = 936936213868306, arrivals 161/340. -/
theorem cell28_arrivals :
    iter 161 936936213868306 = 1 ∧ iter 340 8432425924814753 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 936936213868306 ↔ P 8432425924814753 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 936936213868306 ≠ iter k 8432425924814753 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3590: [0, 1, 4, 5, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4135762 ≠ iter k 37221857 ∧
    iter k 8272018 ≠ iter k 74448161 ∧
    iter k 66181906 ≠ iter k 595637153 ∧
    iter k 132343570 ≠ iter k 1191092129 ∧
    iter k 271051943698 ≠ iter k 2439467493281 ∧
    iter k 936936213868306 ≠ iter k 8432425924814753 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3590
