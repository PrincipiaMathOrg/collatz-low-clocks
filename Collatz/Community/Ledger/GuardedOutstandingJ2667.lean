set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2667.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2667, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2667 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2667.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2667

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










/-- Cell 0 at j = 2667: u = 0 + 2667*2 = 5334, B = 3072466, arrivals 71/185. -/
theorem cell0_arrivals :
    iter 71 3072466 = 1 ∧ iter 185 27652193 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3072466 ↔ P 27652193 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 184, value 2. -/
theorem cell0_meet : iter 184 3072466 = iter 184 27652193 := by
  decide +kernel
/-- Cell 1 at j = 2667: u = 1 + 2667*4 = 10669, B = 6145426, arrivals 75/75. -/
theorem cell1_arrivals :
    iter 75 6145426 = 1 ∧ iter 75 55308833 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6145426 ↔ P 55308833 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 40, value 58466. -/
theorem cell1_meet : iter 40 6145426 = iter 40 55308833 := by
  decide +kernel
/-- Cell 2 at j = 2667: u = 7 + 2667*8 = 21343, B = 12293650, arrivals 130/168. -/
theorem cell2_arrivals :
    iter 130 12293650 = 1 ∧ iter 168 110642849 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12293650 ↔ P 110642849 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 167, value 2. -/
theorem cell2_meet : iter 167 12293650 = iter 167 110642849 := by
  decide +kernel
/-- Cell 3 at j = 2667: u = 11 + 2667*16 = 42683, B = 24585490, arrivals 126/126. -/
theorem cell3_arrivals :
    iter 126 24585490 = 1 ∧ iter 126 221269409 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24585490 ↔ P 221269409 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 98, value 1505. -/
theorem cell3_meet : iter 98 24585490 = iter 98 221269409 := by
  decide +kernel
/-- Cell 4 at j = 2667: u = 19 + 2667*32 = 85363, B = 49169170, arrivals 113/300. -/
theorem cell4_arrivals :
    iter 113 49169170 = 1 ∧ iter 300 442522529 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49169170 ↔ P 442522529 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 49169170 ≠ iter k 442522529 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2667: u = 3 + 2667*64 = 170691, B = 98318098, arrivals 236/128. -/
theorem cell5_arrivals :
    iter 236 98318098 = 1 ∧ iter 128 884862881 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98318098 ↔ P 884862881 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 235, value 2. -/
theorem cell5_meet : iter 235 98318098 = iter 235 884862881 := by
  decide +kernel
/-- Cell 6 at j = 2667: u = 99 + 2667*128 = 341475, B = 196689682, arrivals 161/237. -/
theorem cell6_arrivals :
    iter 161 196689682 = 1 ∧ iter 237 1770207137 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196689682 ↔ P 1770207137 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 236, value 2. -/
theorem cell6_meet : iter 236 196689682 = iter 236 1770207137 := by
  decide +kernel
/-- Cell 7 at j = 2667: u = 35 + 2667*256 = 682787, B = 393285394, arrivals 130/130. -/
theorem cell7_arrivals :
    iter 130 393285394 = 1 ∧ iter 130 3539568545 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 393285394 ↔ P 3539568545 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 199325549. -/
theorem cell7_meet : iter 20 393285394 = iter 20 3539568545 := by
  decide +kernel
/-- Cell 8 at j = 2667: u = 419 + 2667*512 = 1365923, B = 786771730, arrivals 174/174. -/
theorem cell8_arrivals :
    iter 174 786771730 = 1 ∧ iter 174 7080945569 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 786771730 ↔ P 7080945569 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 36, value 1478531. -/
theorem cell8_meet : iter 36 786771730 = iter 36 7080945569 := by
  decide +kernel
/-- Cell 9 at j = 2667: u = 675 + 2667*1024 = 2731683, B = 1573449490, arrivals 232/164. -/
theorem cell9_arrivals :
    iter 232 1573449490 = 1 ∧ iter 164 14161045409 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1573449490 ↔ P 14161045409 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 231, value 2. -/
theorem cell9_meet : iter 231 1573449490 = iter 231 14161045409 := by
  decide +kernel
/-- Cell 10 at j = 2667: u = 163 + 2667*2048 = 5462179, B = 3146215186, arrivals 111/111. -/
theorem cell10_arrivals :
    iter 111 3146215186 = 1 ∧ iter 111 28315936673 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3146215186 ↔ P 28315936673 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 62, value 140465. -/
theorem cell10_meet : iter 62 3146215186 = iter 62 28315936673 := by
  decide +kernel
/-- Cell 11 at j = 2667: u = 1187 + 2667*4096 = 10925219, B = 6292926226, arrivals 242/196. -/
theorem cell11_arrivals :
    iter 242 6292926226 = 1 ∧ iter 196 56636336033 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6292926226 ↔ P 56636336033 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 241, value 2. -/
theorem cell11_meet : iter 241 6292926226 = iter 241 56636336033 := by
  decide +kernel
/-- Cell 12 at j = 2667: u = 7331 + 2667*8192 = 21855395, B = 12588707602, arrivals 178/205. -/
theorem cell12_arrivals :
    iter 178 12588707602 = 1 ∧ iter 205 113298368417 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12588707602 ↔ P 113298368417 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12588707602 ≠ iter k 113298368417 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2667: u = 3235 + 2667*16384 = 43699363, B = 25170833170, arrivals 198/198. -/
theorem cell13_arrivals :
    iter 198 25170833170 = 1 ∧ iter 198 226537498529 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25170833170 ↔ P 226537498529 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 128, value 2288. -/
theorem cell13_meet : iter 128 25170833170 = iter 128 226537498529 := by
  decide +kernel
/-- Cell 14 at j = 2667: u = 11427 + 2667*32768 = 87403683, B = 50344521490, arrivals 272/310. -/
theorem cell14_arrivals :
    iter 272 50344521490 = 1 ∧ iter 310 453100693409 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50344521490 ↔ P 453100693409 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 309, value 2. -/
theorem cell14_meet : iter 309 50344521490 = iter 309 453100693409 := by
  decide +kernel
/-- Cell 16 at j = 2667: u = 27811 + 2667*131072 = 349596835, B = 201367777042, arrivals 182/155. -/
theorem cell16_arrivals :
    iter 182 201367777042 = 1 ∧ iter 155 1812309993377 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201367777042 ↔ P 1812309993377 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 201367777042 ≠ iter k 1812309993377 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2667: u = 224419 + 2667*262144 = 699362467, B = 402832781074, arrivals 183/183. -/
theorem cell17_arrivals :
    iter 183 402832781074 = 1 ∧ iter 183 3625495029665 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 402832781074 ↔ P 3625495029665 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 123, value 182. -/
theorem cell17_meet : iter 123 402832781074 = iter 123 3625495029665 := by
  decide +kernel
/-- Cell 18 at j = 2667: u = 93347 + 2667*524288 = 1398369443, B = 805460799250, arrivals 230/225. -/
theorem cell18_arrivals :
    iter 230 805460799250 = 1 ∧ iter 225 7249147193249 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 805460799250 ↔ P 7249147193249 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 805460799250 ≠ iter k 7249147193249 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2667: u = 409824419 + 2667*452984832 = 1208520371363, B = 696107733905170, arrivals 146/146. -/
theorem cell28_arrivals :
    iter 146 696107733905170 = 1 ∧ iter 146 6264969605146529 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 696107733905170 ↔ P 6264969605146529 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 82, value 800237. -/
theorem cell28_meet : iter 82 696107733905170 = iter 82 6264969605146529 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2667: [4, 12, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 49169170 ≠ iter k 442522529 ∧
    iter k 12588707602 ≠ iter k 113298368417 ∧
    iter k 201367777042 ≠ iter k 1812309993377 ∧
    iter k 805460799250 ≠ iter k 7249147193249 :=
  ⟨cell4_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2667
