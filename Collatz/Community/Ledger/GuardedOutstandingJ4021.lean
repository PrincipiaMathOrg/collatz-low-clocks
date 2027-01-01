set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4021.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4021, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4021 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4021.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4021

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










/-- Cell 0 at j = 4021: u = 0 + 4021*2 = 8042, B = 4632274, arrivals 127/173. -/
theorem cell0_arrivals :
    iter 127 4632274 = 1 ∧ iter 173 41690465 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4632274 ↔ P 41690465 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 172, value 2. -/
theorem cell0_meet : iter 172 4632274 = iter 172 41690465 := by
  decide +kernel
/-- Cell 1 at j = 4021: u = 1 + 4021*4 = 16085, B = 9265042, arrivals 231/231. -/
theorem cell1_arrivals :
    iter 231 9265042 = 1 ∧ iter 231 83385377 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9265042 ↔ P 83385377 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 36, value 1410311. -/
theorem cell1_meet : iter 36 9265042 = iter 36 83385377 := by
  decide +kernel
/-- Cell 2 at j = 4021: u = 7 + 4021*8 = 32175, B = 18532882, arrivals 156/140. -/
theorem cell2_arrivals :
    iter 156 18532882 = 1 ∧ iter 140 166795937 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18532882 ↔ P 166795937 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 155, value 2. -/
theorem cell2_meet : iter 155 18532882 = iter 155 166795937 := by
  decide +kernel
/-- Cell 3 at j = 4021: u = 11 + 4021*16 = 64347, B = 37063954, arrivals 95/157. -/
theorem cell3_arrivals :
    iter 95 37063954 = 1 ∧ iter 157 333575585 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37063954 ↔ P 333575585 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 156, value 2. -/
theorem cell3_meet : iter 156 37063954 = iter 156 333575585 := by
  decide +kernel
/-- Cell 4 at j = 4021: u = 19 + 4021*32 = 128691, B = 74126098, arrivals 169/158. -/
theorem cell4_arrivals :
    iter 169 74126098 = 1 ∧ iter 158 667134881 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74126098 ↔ P 667134881 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 74126098 ≠ iter k 667134881 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4021: u = 3 + 4021*64 = 257347, B = 148231954, arrivals 159/113. -/
theorem cell5_arrivals :
    iter 159 148231954 = 1 ∧ iter 113 1334087585 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148231954 ↔ P 1334087585 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 158, value 2. -/
theorem cell5_meet : iter 158 148231954 = iter 158 1334087585 := by
  decide +kernel
/-- Cell 6 at j = 4021: u = 99 + 4021*128 = 514787, B = 296517394, arrivals 198/198. -/
theorem cell6_arrivals :
    iter 198 296517394 = 1 ∧ iter 198 2668656545 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296517394 ↔ P 2668656545 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 32, value 26746868. -/
theorem cell6_meet : iter 32 296517394 = iter 32 2668656545 := by
  decide +kernel
/-- Cell 7 at j = 4021: u = 35 + 4021*256 = 1029411, B = 592940818, arrivals 153/237. -/
theorem cell7_arrivals :
    iter 153 592940818 = 1 ∧ iter 237 5336467361 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 592940818 ↔ P 5336467361 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 236, value 2. -/
theorem cell7_meet : iter 236 592940818 = iter 236 5336467361 := by
  decide +kernel
/-- Cell 8 at j = 4021: u = 419 + 4021*512 = 2059171, B = 1186082578, arrivals 219/219. -/
theorem cell8_arrivals :
    iter 219 1186082578 = 1 ∧ iter 219 10674743201 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1186082578 ↔ P 10674743201 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 27, value 380404046. -/
theorem cell8_meet : iter 27 1186082578 = iter 27 10674743201 := by
  decide +kernel
/-- Cell 9 at j = 4021: u = 675 + 4021*1024 = 4118179, B = 2372071186, arrivals 144/144. -/
theorem cell9_arrivals :
    iter 144 2372071186 = 1 ∧ iter 144 21348640673 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2372071186 ↔ P 21348640673 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 75138563. -/
theorem cell9_meet : iter 24 2372071186 = iter 24 21348640673 := by
  decide +kernel
/-- Cell 10 at j = 4021: u = 163 + 4021*2048 = 8235171, B = 4743458578, arrivals 164/240. -/
theorem cell10_arrivals :
    iter 164 4743458578 = 1 ∧ iter 240 42691127201 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4743458578 ↔ P 42691127201 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 239, value 2. -/
theorem cell10_meet : iter 239 4743458578 = iter 239 42691127201 := by
  decide +kernel
/-- Cell 11 at j = 4021: u = 1187 + 4021*4096 = 16471203, B = 9487413010, arrivals 165/241. -/
theorem cell11_arrivals :
    iter 165 9487413010 = 1 ∧ iter 241 85386717089 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9487413010 ↔ P 85386717089 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 240, value 2. -/
theorem cell11_meet : iter 240 9487413010 = iter 240 85386717089 := by
  decide +kernel
/-- Cell 12 at j = 4021: u = 7331 + 4021*8192 = 32947363, B = 18977681170, arrivals 166/204. -/
theorem cell12_arrivals :
    iter 166 18977681170 = 1 ∧ iter 204 170799130529 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18977681170 ↔ P 170799130529 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 203, value 2. -/
theorem cell12_meet : iter 203 18977681170 = iter 203 170799130529 := by
  decide +kernel
/-- Cell 13 at j = 4021: u = 3235 + 4021*16384 = 65883299, B = 37948780306, arrivals 159/167. -/
theorem cell13_arrivals :
    iter 159 37948780306 = 1 ∧ iter 167 341539022753 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37948780306 ↔ P 341539022753 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 166, value 2. -/
theorem cell13_meet : iter 166 37948780306 = iter 166 341539022753 := by
  decide +kernel
/-- Cell 14 at j = 4021: u = 11427 + 4021*32768 = 131771555, B = 75900415762, arrivals 187/168. -/
theorem cell14_arrivals :
    iter 187 75900415762 = 1 ∧ iter 168 683103741857 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75900415762 ↔ P 683103741857 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 75900415762 ≠ iter k 683103741857 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4021: u = 27811 + 4021*131072 = 527068323, B = 303591354130, arrivals 181/170. -/
theorem cell16_arrivals :
    iter 181 303591354130 = 1 ∧ iter 170 2732322187169 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303591354130 ↔ P 2732322187169 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 303591354130 ≠ iter k 2732322187169 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4021: u = 224419 + 4021*262144 = 1054305443, B = 607279935250, arrivals 171/247. -/
theorem cell17_arrivals :
    iter 171 607279935250 = 1 ∧ iter 247 5465519417249 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 607279935250 ↔ P 5465519417249 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 246, value 2. -/
theorem cell17_meet : iter 246 607279935250 = iter 246 5465519417249 := by
  decide +kernel
/-- Cell 18 at j = 4021: u = 93347 + 4021*524288 = 2108255395, B = 1214355107602, arrivals 191/191. -/
theorem cell18_arrivals :
    iter 191 1214355107602 = 1 ∧ iter 191 10929195968417 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1214355107602 ↔ P 10929195968417 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 126, value 5447. -/
theorem cell18_meet : iter 126 1214355107602 = iter 126 10929195968417 := by
  decide +kernel
/-- Cell 28 at j = 4021: u = 409824419 + 4021*452984832 = 1821861833891, B = 1049392416321298, arrivals 215/215. -/
theorem cell28_arrivals :
    iter 215 1049392416321298 = 1 ∧ iter 215 9444531746891681 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1049392416321298 ↔ P 9444531746891681 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 51, value 14624322185. -/
theorem cell28_meet : iter 51 1049392416321298 = iter 51 9444531746891681 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 4021: [4, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 74126098 ≠ iter k 667134881 ∧
    iter k 75900415762 ≠ iter k 683103741857 ∧
    iter k 303591354130 ≠ iter k 2732322187169 :=
  ⟨cell4_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ4021
