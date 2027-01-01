set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3889.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3889, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3889 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3889.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3889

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










/-- Cell 0 at j = 3889: u = 0 + 3889*2 = 7778, B = 4480210, arrivals 119/184. -/
theorem cell0_arrivals :
    iter 119 4480210 = 1 ∧ iter 184 40321889 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4480210 ↔ P 40321889 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4480210 ≠ iter k 40321889 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3889: u = 1 + 3889*4 = 15557, B = 8960914, arrivals 139/120. -/
theorem cell1_arrivals :
    iter 139 8960914 = 1 ∧ iter 120 80648225 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8960914 ↔ P 80648225 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8960914 ≠ iter k 80648225 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3889: u = 7 + 3889*8 = 31119, B = 17924626, arrivals 102/102. -/
theorem cell2_arrivals :
    iter 102 17924626 = 1 ∧ iter 102 161321633 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17924626 ↔ P 161321633 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 44, value 95924. -/
theorem cell2_meet : iter 44 17924626 = iter 44 161321633 := by
  decide +kernel
/-- Cell 3 at j = 3889: u = 11 + 3889*16 = 62235, B = 35847442, arrivals 168/168. -/
theorem cell3_arrivals :
    iter 168 35847442 = 1 ∧ iter 168 322626977 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35847442 ↔ P 322626977 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 66, value 72920. -/
theorem cell3_meet : iter 66 35847442 = iter 66 322626977 := by
  decide +kernel
/-- Cell 4 at j = 3889: u = 19 + 3889*32 = 124467, B = 71693074, arrivals 150/50. -/
theorem cell4_arrivals :
    iter 150 71693074 = 1 ∧ iter 50 645237665 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71693074 ↔ P 645237665 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 149, value 2. -/
theorem cell4_meet : iter 149 71693074 = iter 149 645237665 := by
  decide +kernel
/-- Cell 5 at j = 3889: u = 3 + 3889*64 = 248899, B = 143365906, arrivals 165/67. -/
theorem cell5_arrivals :
    iter 165 143365906 = 1 ∧ iter 67 1290293153 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143365906 ↔ P 1290293153 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 164, value 2. -/
theorem cell5_meet : iter 164 143365906 = iter 164 1290293153 := by
  decide +kernel
/-- Cell 6 at j = 3889: u = 99 + 3889*128 = 497891, B = 286785298, arrivals 190/117. -/
theorem cell6_arrivals :
    iter 190 286785298 = 1 ∧ iter 117 2581067681 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286785298 ↔ P 2581067681 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 286785298 ≠ iter k 2581067681 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3889: u = 35 + 3889*256 = 995619, B = 573476626, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 573476626 = 1 ∧ iter 145 5161289633 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 573476626 ↔ P 5161289633 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 86118626. -/
theorem cell7_meet : iter 17 573476626 = iter 17 5161289633 := by
  decide +kernel
/-- Cell 8 at j = 3889: u = 419 + 3889*512 = 1991587, B = 1147154194, arrivals 173/173. -/
theorem cell8_arrivals :
    iter 173 1147154194 = 1 ∧ iter 173 10324387745 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1147154194 ↔ P 10324387745 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 96900428. -/
theorem cell8_meet : iter 21 1147154194 = iter 21 10324387745 := by
  decide +kernel
/-- Cell 9 at j = 3889: u = 675 + 3889*1024 = 3983011, B = 2294214418, arrivals 109/109. -/
theorem cell9_arrivals :
    iter 109 2294214418 = 1 ∧ iter 109 20647929761 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2294214418 ↔ P 20647929761 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 96896459. -/
theorem cell9_meet : iter 22 2294214418 = iter 22 20647929761 := by
  decide +kernel
/-- Cell 10 at j = 3889: u = 163 + 3889*2048 = 7964835, B = 4587745042, arrivals 194/175. -/
theorem cell10_arrivals :
    iter 194 4587745042 = 1 ∧ iter 175 41289705377 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4587745042 ↔ P 41289705377 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4587745042 ≠ iter k 41289705377 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3889: u = 1187 + 3889*4096 = 15930531, B = 9175985938, arrivals 157/171. -/
theorem cell11_arrivals :
    iter 157 9175985938 = 1 ∧ iter 171 82583873441 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9175985938 ↔ P 82583873441 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 170, value 2. -/
theorem cell11_meet : iter 170 9175985938 = iter 170 82583873441 := by
  decide +kernel
/-- Cell 12 at j = 3889: u = 7331 + 3889*8192 = 31866019, B = 18354827026, arrivals 112/123. -/
theorem cell12_arrivals :
    iter 112 18354827026 = 1 ∧ iter 123 165193443233 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18354827026 ↔ P 165193443233 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18354827026 ≠ iter k 165193443233 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3889: u = 3235 + 3889*16384 = 63720611, B = 36703072018, arrivals 121/173. -/
theorem cell13_arrivals :
    iter 121 36703072018 = 1 ∧ iter 173 330327648161 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36703072018 ↔ P 330327648161 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 172, value 2. -/
theorem cell13_meet : iter 172 36703072018 = iter 172 330327648161 := by
  decide +kernel
/-- Cell 14 at j = 3889: u = 11427 + 3889*32768 = 127446179, B = 73408999186, arrivals 122/244. -/
theorem cell14_arrivals :
    iter 122 73408999186 = 1 ∧ iter 244 660680992673 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73408999186 ↔ P 660680992673 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 243, value 2. -/
theorem cell14_meet : iter 243 73408999186 = iter 243 660680992673 := by
  decide +kernel
/-- Cell 16 at j = 3889: u = 27811 + 3889*131072 = 509766819, B = 293625687826, arrivals 124/200. -/
theorem cell16_arrivals :
    iter 124 293625687826 = 1 ∧ iter 200 2642631190433 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293625687826 ↔ P 2642631190433 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 199, value 2. -/
theorem cell16_meet : iter 199 293625687826 = iter 199 2642631190433 := by
  decide +kernel
/-- Cell 17 at j = 3889: u = 224419 + 3889*262144 = 1019702435, B = 587348602642, arrivals 117/247. -/
theorem cell17_arrivals :
    iter 117 587348602642 = 1 ∧ iter 247 5286137423777 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 587348602642 ↔ P 5286137423777 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 246, value 2. -/
theorem cell17_meet : iter 246 587348602642 = iter 246 5286137423777 := by
  decide +kernel
/-- Cell 18 at j = 3889: u = 93347 + 3889*524288 = 2039049379, B = 1174492442386, arrivals 248/248. -/
theorem cell18_arrivals :
    iter 248 1174492442386 = 1 ∧ iter 248 10570431981473 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1174492442386 ↔ P 10570431981473 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 78, value 141736601. -/
theorem cell18_meet : iter 78 1174492442386 = iter 78 10570431981473 := by
  decide +kernel
/-- Cell 28 at j = 3889: u = 409824419 + 3889*452984832 = 1762067836067, B = 1014951073574674, arrivals 207/207. -/
theorem cell28_arrivals :
    iter 207 1014951073574674 = 1 ∧ iter 207 9134559662172065 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1014951073574674 ↔ P 9134559662172065 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 131, value 587. -/
theorem cell28_meet : iter 131 1014951073574674 = iter 131 9134559662172065 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3889: [0, 1, 6, 10, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4480210 ≠ iter k 40321889 ∧
    iter k 8960914 ≠ iter k 80648225 ∧
    iter k 286785298 ≠ iter k 2581067681 ∧
    iter k 4587745042 ≠ iter k 41289705377 ∧
    iter k 18354827026 ≠ iter k 165193443233 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ3889
