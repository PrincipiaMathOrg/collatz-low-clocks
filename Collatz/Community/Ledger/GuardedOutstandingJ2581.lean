set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2581.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2581, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2581 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2581.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2581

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










/-- Cell 0 at j = 2581: u = 0 + 2581*2 = 5162, B = 2973394, arrivals 109/185. -/
theorem cell0_arrivals :
    iter 109 2973394 = 1 ∧ iter 185 26760545 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2973394 ↔ P 26760545 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 184, value 2. -/
theorem cell0_meet : iter 184 2973394 = iter 184 26760545 := by
  decide +kernel
/-- Cell 1 at j = 2581: u = 1 + 2581*4 = 10325, B = 5947282, arrivals 110/67. -/
theorem cell1_arrivals :
    iter 110 5947282 = 1 ∧ iter 67 53525537 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5947282 ↔ P 53525537 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5947282 ≠ iter k 53525537 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2581: u = 7 + 2581*8 = 20655, B = 11897362, arrivals 68/168. -/
theorem cell2_arrivals :
    iter 68 11897362 = 1 ∧ iter 168 107076257 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11897362 ↔ P 107076257 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 167, value 2. -/
theorem cell2_meet : iter 167 11897362 = iter 167 107076257 := by
  decide +kernel
/-- Cell 3 at j = 2581: u = 11 + 2581*16 = 41307, B = 23792914, arrivals 180/66. -/
theorem cell3_arrivals :
    iter 180 23792914 = 1 ∧ iter 66 214136225 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23792914 ↔ P 214136225 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 179, value 2. -/
theorem cell3_meet : iter 179 23792914 = iter 179 214136225 := by
  decide +kernel
/-- Cell 4 at j = 2581: u = 19 + 2581*32 = 82611, B = 47584018, arrivals 116/116. -/
theorem cell4_arrivals :
    iter 116 47584018 = 1 ∧ iter 116 428256161 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47584018 ↔ P 428256161 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 43, value 509285. -/
theorem cell4_meet : iter 43 47584018 = iter 43 428256161 := by
  decide +kernel
/-- Cell 5 at j = 2581: u = 3 + 2581*64 = 165187, B = 95147794, arrivals 117/117. -/
theorem cell5_arrivals :
    iter 117 95147794 = 1 ∧ iter 117 856330145 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95147794 ↔ P 856330145 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 36, value 130349027. -/
theorem cell5_meet : iter 36 95147794 = iter 36 856330145 := by
  decide +kernel
/-- Cell 6 at j = 2581: u = 99 + 2581*128 = 330467, B = 190349074, arrivals 126/126. -/
theorem cell6_arrivals :
    iter 126 190349074 = 1 ∧ iter 126 1713141665 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190349074 ↔ P 1713141665 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 77, value 137828. -/
theorem cell6_meet : iter 77 190349074 = iter 77 1713141665 := by
  decide +kernel
/-- Cell 7 at j = 2581: u = 35 + 2581*256 = 660771, B = 380604178, arrivals 119/119. -/
theorem cell7_arrivals :
    iter 119 380604178 = 1 ∧ iter 119 3425437601 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 380604178 ↔ P 3425437601 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 71, value 8066. -/
theorem cell7_meet : iter 71 380604178 = iter 71 3425437601 := by
  decide +kernel
/-- Cell 8 at j = 2581: u = 419 + 2581*512 = 1321891, B = 761409298, arrivals 231/231. -/
theorem cell8_arrivals :
    iter 231 761409298 = 1 ∧ iter 231 6852683681 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 761409298 ↔ P 6852683681 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 32158226. -/
theorem cell8_meet : iter 22 761409298 = iter 22 6852683681 := by
  decide +kernel
/-- Cell 9 at j = 2581: u = 675 + 2581*1024 = 2643619, B = 1522724626, arrivals 186/186. -/
theorem cell9_arrivals :
    iter 186 1522724626 = 1 ∧ iter 186 13704521633 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1522724626 ↔ P 13704521633 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 33, value 22892483. -/
theorem cell9_meet : iter 33 1522724626 = iter 33 13704521633 := by
  decide +kernel
/-- Cell 10 at j = 2581: u = 163 + 2581*2048 = 5286051, B = 3044765458, arrivals 195/195. -/
theorem cell10_arrivals :
    iter 195 3044765458 = 1 ∧ iter 195 27402889121 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3044765458 ↔ P 27402889121 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 42, value 21725093. -/
theorem cell10_meet : iter 42 3044765458 = iter 42 27402889121 := by
  decide +kernel
/-- Cell 11 at j = 2581: u = 1187 + 2581*4096 = 10572963, B = 6090026770, arrivals 139/77. -/
theorem cell11_arrivals :
    iter 139 6090026770 = 1 ∧ iter 77 54810240929 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6090026770 ↔ P 54810240929 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 138, value 2. -/
theorem cell11_meet : iter 138 6090026770 = iter 138 54810240929 := by
  decide +kernel
/-- Cell 12 at j = 2581: u = 7331 + 2581*8192 = 21150883, B = 12182908690, arrivals 178/189. -/
theorem cell12_arrivals :
    iter 178 12182908690 = 1 ∧ iter 189 109646178209 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12182908690 ↔ P 109646178209 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12182908690 ≠ iter k 109646178209 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2581: u = 3235 + 2581*16384 = 42290339, B = 24359235346, arrivals 125/160. -/
theorem cell13_arrivals :
    iter 125 24359235346 = 1 ∧ iter 160 219233118113 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24359235346 ↔ P 219233118113 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24359235346 ≠ iter k 219233118113 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2581: u = 11427 + 2581*32768 = 84585635, B = 48721325842, arrivals 191/126. -/
theorem cell14_arrivals :
    iter 191 48721325842 = 1 ∧ iter 126 438491932577 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48721325842 ↔ P 438491932577 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 48721325842 ≠ iter k 438491932577 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2581: u = 27811 + 2581*131072 = 338324643, B = 194874994450, arrivals 128/185. -/
theorem cell16_arrivals :
    iter 128 194874994450 = 1 ∧ iter 185 1753874950049 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194874994450 ↔ P 1753874950049 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 194874994450 ≠ iter k 1753874950049 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2581: u = 224419 + 2581*262144 = 676818083, B = 389847215890, arrivals 129/183. -/
theorem cell17_arrivals :
    iter 129 389847215890 = 1 ∧ iter 183 3508624943009 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 389847215890 ↔ P 3508624943009 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 182, value 2. -/
theorem cell17_meet : iter 182 389847215890 = iter 182 3508624943009 := by
  decide +kernel
/-- Cell 18 at j = 2581: u = 93347 + 2581*524288 = 1353280675, B = 779489668882, arrivals 187/249. -/
theorem cell18_arrivals :
    iter 187 779489668882 = 1 ∧ iter 249 7015407019937 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 779489668882 ↔ P 7015407019937 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 248, value 2. -/
theorem cell18_meet : iter 248 779489668882 = iter 248 7015407019937 := by
  decide +kernel
/-- Cell 28 at j = 2581: u = 409824419 + 2581*452984832 = 1169563675811, B = 673668677267218, arrivals 246/246. -/
theorem cell28_arrivals :
    iter 246 673668677267218 = 1 ∧ iter 246 6063018095404961 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 673668677267218 ↔ P 6063018095404961 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 135, value 1433909. -/
theorem cell28_meet : iter 135 673668677267218 = iter 135 6063018095404961 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2581: [1, 12, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5947282 ≠ iter k 53525537 ∧
    iter k 12182908690 ≠ iter k 109646178209 ∧
    iter k 24359235346 ≠ iter k 219233118113 ∧
    iter k 48721325842 ≠ iter k 438491932577 ∧
    iter k 194874994450 ≠ iter k 1753874950049 :=
  ⟨cell1_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2581
