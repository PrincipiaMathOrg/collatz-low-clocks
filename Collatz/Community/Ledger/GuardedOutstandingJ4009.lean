set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4009.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4009, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4009 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4009.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4009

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










/-- Cell 0 at j = 4009: u = 0 + 4009*2 = 8018, B = 4618450, arrivals 73/138. -/
theorem cell0_arrivals :
    iter 73 4618450 = 1 ∧ iter 138 41566049 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4618450 ↔ P 41566049 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4618450 ≠ iter k 41566049 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4009: u = 1 + 4009*4 = 16037, B = 9237394, arrivals 123/212. -/
theorem cell1_arrivals :
    iter 123 9237394 = 1 ∧ iter 212 83136545 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9237394 ↔ P 83136545 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9237394 ≠ iter k 83136545 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4009: u = 7 + 4009*8 = 32079, B = 18477586, arrivals 140/110. -/
theorem cell2_arrivals :
    iter 140 18477586 = 1 ∧ iter 110 166298273 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18477586 ↔ P 166298273 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 139, value 2. -/
theorem cell2_meet : iter 139 18477586 = iter 139 166298273 := by
  decide +kernel
/-- Cell 3 at j = 4009: u = 11 + 4009*16 = 64155, B = 36953362, arrivals 125/125. -/
theorem cell3_arrivals :
    iter 125 36953362 = 1 ∧ iter 125 332580257 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36953362 ↔ P 332580257 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 41, value 175781. -/
theorem cell3_meet : iter 41 36953362 = iter 41 332580257 := by
  decide +kernel
/-- Cell 4 at j = 4009: u = 19 + 4009*32 = 128307, B = 73904914, arrivals 142/85. -/
theorem cell4_arrivals :
    iter 142 73904914 = 1 ∧ iter 85 665144225 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73904914 ↔ P 665144225 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 73904914 ≠ iter k 665144225 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4009: u = 3 + 4009*64 = 256579, B = 147789586, arrivals 216/216. -/
theorem cell5_arrivals :
    iter 216 147789586 = 1 ∧ iter 216 1330106273 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147789586 ↔ P 1330106273 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 49, value 222437. -/
theorem cell5_meet : iter 49 147789586 = iter 49 1330106273 := by
  decide +kernel
/-- Cell 6 at j = 4009: u = 99 + 4009*128 = 513251, B = 295632658, arrivals 255/255. -/
theorem cell6_arrivals :
    iter 255 295632658 = 1 ∧ iter 255 2660693921 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295632658 ↔ P 2660693921 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 74916515. -/
theorem cell6_meet : iter 21 295632658 = iter 21 2660693921 := by
  decide +kernel
/-- Cell 7 at j = 4009: u = 35 + 4009*256 = 1026339, B = 591171346, arrivals 153/153. -/
theorem cell7_arrivals :
    iter 153 591171346 = 1 ∧ iter 153 5320542113 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 591171346 ↔ P 5320542113 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 88775831. -/
theorem cell7_meet : iter 17 591171346 = iter 17 5320542113 := by
  decide +kernel
/-- Cell 8 at j = 4009: u = 419 + 4009*512 = 2053027, B = 1182543634, arrivals 181/181. -/
theorem cell8_arrivals :
    iter 181 1182543634 = 1 ∧ iter 181 10642892705 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1182543634 ↔ P 10642892705 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 66593189. -/
theorem cell8_meet : iter 20 1182543634 = iter 20 10642892705 := by
  decide +kernel
/-- Cell 9 at j = 4009: u = 675 + 4009*1024 = 4105891, B = 2364993298, arrivals 220/220. -/
theorem cell9_arrivals :
    iter 220 2364993298 = 1 ∧ iter 220 21284939681 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2364993298 ↔ P 21284939681 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 66590543. -/
theorem cell9_meet : iter 21 2364993298 = iter 21 21284939681 := by
  decide +kernel
/-- Cell 10 at j = 4009: u = 163 + 4009*2048 = 8210595, B = 4729302802, arrivals 121/148. -/
theorem cell10_arrivals :
    iter 121 4729302802 = 1 ∧ iter 148 42563725217 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4729302802 ↔ P 42563725217 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4729302802 ≠ iter k 42563725217 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4009: u = 1187 + 4009*4096 = 16422051, B = 9459101458, arrivals 133/133. -/
theorem cell11_arrivals :
    iter 133 9459101458 = 1 ∧ iter 133 85131913121 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9459101458 ↔ P 85131913121 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 112361186. -/
theorem cell11_meet : iter 27 9459101458 = iter 27 85131913121 := by
  decide +kernel
/-- Cell 12 at j = 4009: u = 7331 + 4009*8192 = 32849059, B = 18921058066, arrivals 150/185. -/
theorem cell12_arrivals :
    iter 150 18921058066 = 1 ∧ iter 185 170289522593 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18921058066 ↔ P 170289522593 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18921058066 ≠ iter k 170289522593 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4009: u = 3235 + 4009*16384 = 65686691, B = 37835534098, arrivals 121/135. -/
theorem cell13_arrivals :
    iter 121 37835534098 = 1 ∧ iter 135 340519806881 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37835534098 ↔ P 340519806881 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 134, value 2. -/
theorem cell13_meet : iter 134 37835534098 = iter 134 340519806881 := by
  decide +kernel
/-- Cell 14 at j = 4009: u = 11427 + 4009*32768 = 131378339, B = 75673923346, arrivals 152/125. -/
theorem cell14_arrivals :
    iter 152 75673923346 = 1 ∧ iter 125 681065310113 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75673923346 ↔ P 681065310113 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 75673923346 ≠ iter k 681065310113 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4009: u = 27811 + 4009*131072 = 525495459, B = 302685384466, arrivals 227/138. -/
theorem cell16_arrivals :
    iter 227 302685384466 = 1 ∧ iter 138 2724168460193 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302685384466 ↔ P 2724168460193 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 302685384466 ≠ iter k 2724168460193 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4009: u = 224419 + 4009*262144 = 1051159715, B = 605467995922, arrivals 228/247. -/
theorem cell17_arrivals :
    iter 228 605467995922 = 1 ∧ iter 247 5449211963297 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 605467995922 ↔ P 5449211963297 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 605467995922 ≠ iter k 5449211963297 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4009: u = 93347 + 4009*524288 = 2101963939, B = 1210731228946, arrivals 126/129. -/
theorem cell18_arrivals :
    iter 126 1210731228946 = 1 ∧ iter 129 10896581060513 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1210731228946 ↔ P 10896581060513 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1210731228946 ≠ iter k 10896581060513 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4009: u = 409824419 + 4009*452984832 = 1816426015907, B = 1046261385162514, arrivals 161/161. -/
theorem cell28_arrivals :
    iter 161 1046261385162514 = 1 ∧ iter 161 9416352466462625 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1046261385162514 ↔ P 9416352466462625 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 327695466260. -/
theorem cell28_meet : iter 37 1046261385162514 = iter 37 9416352466462625 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 4009: [0, 1, 4, 10, 12, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4618450 ≠ iter k 41566049 ∧
    iter k 9237394 ≠ iter k 83136545 ∧
    iter k 73904914 ≠ iter k 665144225 ∧
    iter k 4729302802 ≠ iter k 42563725217 ∧
    iter k 18921058066 ≠ iter k 170289522593 ∧
    iter k 75673923346 ≠ iter k 681065310113 ∧
    iter k 302685384466 ≠ iter k 2724168460193 ∧
    iter k 605467995922 ≠ iter k 5449211963297 ∧
    iter k 1210731228946 ≠ iter k 10896581060513 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4009
