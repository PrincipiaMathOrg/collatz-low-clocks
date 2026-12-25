set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1542.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1542, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1542 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1542.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1542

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










/-- Cell 0 at j = 1542: u = 0 + 1542*2 = 3084, B = 1776466, arrivals 124/124. -/
theorem cell0_arrivals :
    iter 124 1776466 = 1 ∧ iter 124 15988193 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1776466 ↔ P 15988193 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 29, value 5276. -/
theorem cell0_meet : iter 29 1776466 = iter 29 15988193 := by
  decide +kernel
/-- Cell 1 at j = 1542: u = 1 + 1542*4 = 6169, B = 3553426, arrivals 133/125. -/
theorem cell1_arrivals :
    iter 133 3553426 = 1 ∧ iter 125 31980833 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3553426 ↔ P 31980833 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 132, value 2. -/
theorem cell1_meet : iter 132 3553426 = iter 132 31980833 := by
  decide +kernel
/-- Cell 2 at j = 1542: u = 7 + 1542*8 = 12343, B = 7109650, arrivals 99/115. -/
theorem cell2_arrivals :
    iter 99 7109650 = 1 ∧ iter 115 63986849 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7109650 ↔ P 63986849 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 114, value 2. -/
theorem cell2_meet : iter 114 7109650 = iter 114 63986849 := by
  decide +kernel
/-- Cell 3 at j = 1542: u = 11 + 1542*16 = 24683, B = 14217490, arrivals 184/116. -/
theorem cell3_arrivals :
    iter 184 14217490 = 1 ∧ iter 116 127957409 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14217490 ↔ P 127957409 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 183, value 2. -/
theorem cell3_meet : iter 183 14217490 = iter 183 127957409 := by
  decide +kernel
/-- Cell 4 at j = 1542: u = 19 + 1542*32 = 49363, B = 28433170, arrivals 155/101. -/
theorem cell4_arrivals :
    iter 155 28433170 = 1 ∧ iter 101 255898529 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28433170 ↔ P 255898529 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 154, value 2. -/
theorem cell4_meet : iter 154 28433170 = iter 154 255898529 := by
  decide +kernel
/-- Cell 5 at j = 1542: u = 3 + 1542*64 = 98691, B = 56846098, arrivals 86/86. -/
theorem cell5_arrivals :
    iter 86 56846098 = 1 ∧ iter 86 511614881 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56846098 ↔ P 511614881 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 53, value 5348. -/
theorem cell5_meet : iter 53 56846098 = iter 53 511614881 := by
  decide +kernel
/-- Cell 6 at j = 1542: u = 99 + 1542*128 = 197475, B = 113745682, arrivals 87/119. -/
theorem cell6_arrivals :
    iter 87 113745682 = 1 ∧ iter 119 1023711137 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113745682 ↔ P 1023711137 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 118, value 2. -/
theorem cell6_meet : iter 118 113745682 = iter 118 1023711137 := by
  decide +kernel
/-- Cell 7 at j = 1542: u = 35 + 1542*256 = 394787, B = 227397394, arrivals 104/88. -/
theorem cell7_arrivals :
    iter 104 227397394 = 1 ∧ iter 88 2046576545 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227397394 ↔ P 2046576545 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 103, value 2. -/
theorem cell7_meet : iter 103 227397394 = iter 103 2046576545 := by
  decide +kernel
/-- Cell 8 at j = 1542: u = 419 + 1542*512 = 789923, B = 454995730, arrivals 173/178. -/
theorem cell8_arrivals :
    iter 173 454995730 = 1 ∧ iter 178 4094961569 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 454995730 ↔ P 4094961569 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 454995730 ≠ iter k 4094961569 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1542: u = 675 + 1542*1024 = 1579683, B = 909897490, arrivals 90/190. -/
theorem cell9_arrivals :
    iter 90 909897490 = 1 ∧ iter 190 8189077409 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 909897490 ↔ P 8189077409 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 189, value 2. -/
theorem cell9_meet : iter 189 909897490 = iter 189 8189077409 := by
  decide +kernel
/-- Cell 10 at j = 1542: u = 163 + 1542*2048 = 3158179, B = 1819111186, arrivals 229/126. -/
theorem cell10_arrivals :
    iter 229 1819111186 = 1 ∧ iter 126 16372000673 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1819111186 ↔ P 16372000673 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1819111186 ≠ iter k 16372000673 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1542: u = 1187 + 1542*4096 = 6317219, B = 3638718226, arrivals 154/162. -/
theorem cell11_arrivals :
    iter 154 3638718226 = 1 ∧ iter 162 32748464033 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3638718226 ↔ P 32748464033 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 161, value 2. -/
theorem cell11_meet : iter 161 3638718226 = iter 161 32748464033 := by
  decide +kernel
/-- Cell 12 at j = 1542: u = 7331 + 1542*8192 = 12639395, B = 7280291602, arrivals 144/247. -/
theorem cell12_arrivals :
    iter 144 7280291602 = 1 ∧ iter 247 65522624417 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7280291602 ↔ P 65522624417 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7280291602 ≠ iter k 65522624417 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1542: u = 3235 + 1542*16384 = 25267363, B = 14554001170, arrivals 178/129. -/
theorem cell13_arrivals :
    iter 178 14554001170 = 1 ∧ iter 129 130986010529 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14554001170 ↔ P 130986010529 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14554001170 ≠ iter k 130986010529 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1542: u = 11427 + 1542*32768 = 50539683, B = 29110857490, arrivals 184/127. -/
theorem cell14_arrivals :
    iter 184 29110857490 = 1 ∧ iter 127 261997717409 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29110857490 ↔ P 261997717409 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 29110857490 ≠ iter k 261997717409 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1542: u = 27811 + 1542*131072 = 202140835, B = 116433121042, arrivals 148/148. -/
theorem cell16_arrivals :
    iter 148 116433121042 = 1 ∧ iter 148 1047898089377 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116433121042 ↔ P 1047898089377 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 61, value 1155161. -/
theorem cell16_meet : iter 61 116433121042 = iter 61 1047898089377 := by
  decide +kernel
/-- Cell 17 at j = 1542: u = 224419 + 1542*262144 = 404450467, B = 232963469074, arrivals 98/168. -/
theorem cell17_arrivals :
    iter 98 232963469074 = 1 ∧ iter 168 2096671221665 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232963469074 ↔ P 2096671221665 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 167, value 2. -/
theorem cell17_meet : iter 167 232963469074 = iter 167 2096671221665 := by
  decide +kernel
/-- Cell 18 at j = 1542: u = 93347 + 1542*524288 = 808545443, B = 465722175250, arrivals 150/226. -/
theorem cell18_arrivals :
    iter 150 465722175250 = 1 ∧ iter 226 4191499577249 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 465722175250 ↔ P 4191499577249 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 225, value 2. -/
theorem cell18_meet : iter 225 465722175250 = iter 225 4191499577249 := by
  decide +kernel
/-- Cell 28 at j = 1542: u = 409824419 + 1542*452984832 = 698912435363, B = 402573562769170, arrivals 174/250. -/
theorem cell28_arrivals :
    iter 174 402573562769170 = 1 ∧ iter 250 3623162064922529 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 402573562769170 ↔ P 3623162064922529 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 249, value 2. -/
theorem cell28_meet : iter 249 402573562769170 = iter 249 3623162064922529 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1542: [8, 10, 12, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 454995730 ≠ iter k 4094961569 ∧
    iter k 1819111186 ≠ iter k 16372000673 ∧
    iter k 7280291602 ≠ iter k 65522624417 ∧
    iter k 14554001170 ≠ iter k 130986010529 ∧
    iter k 29110857490 ≠ iter k 261997717409 :=
  ⟨cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1542
