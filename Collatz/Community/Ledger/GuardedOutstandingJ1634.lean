set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1634.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1634, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1634 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1634.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1634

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










/-- Cell 0 at j = 1634: u = 0 + 1634*2 = 3268, B = 1882450, arrivals 121/178. -/
theorem cell0_arrivals :
    iter 121 1882450 = 1 ∧ iter 178 16942049 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1882450 ↔ P 16942049 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1882450 ≠ iter k 16942049 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1634: u = 1 + 1634*4 = 6537, B = 3765394, arrivals 76/133. -/
theorem cell1_arrivals :
    iter 76 3765394 = 1 ∧ iter 133 33888545 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3765394 ↔ P 33888545 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3765394 ≠ iter k 33888545 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1634: u = 7 + 1634*8 = 13079, B = 7533586, arrivals 77/134. -/
theorem cell2_arrivals :
    iter 77 7533586 = 1 ∧ iter 134 67802273 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7533586 ↔ P 67802273 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7533586 ≠ iter k 67802273 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1634: u = 11 + 1634*16 = 26155, B = 15065362, arrivals 162/78. -/
theorem cell3_arrivals :
    iter 162 15065362 = 1 ∧ iter 78 135588257 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15065362 ↔ P 135588257 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 161, value 2. -/
theorem cell3_meet : iter 161 15065362 = iter 161 135588257 := by
  decide +kernel
/-- Cell 4 at j = 1634: u = 19 + 1634*32 = 52307, B = 30128914, arrivals 136/109. -/
theorem cell4_arrivals :
    iter 136 30128914 = 1 ∧ iter 109 271160225 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30128914 ↔ P 271160225 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 30128914 ≠ iter k 271160225 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1634: u = 3 + 1634*64 = 104579, B = 60237586, arrivals 164/137. -/
theorem cell5_arrivals :
    iter 164 60237586 = 1 ∧ iter 137 542138273 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60237586 ↔ P 542138273 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 60237586 ≠ iter k 542138273 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1634: u = 99 + 1634*128 = 209251, B = 120528658, arrivals 184/184. -/
theorem cell6_arrivals :
    iter 184 120528658 = 1 ∧ iter 184 1084757921 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120528658 ↔ P 1084757921 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 178, value 20. -/
theorem cell6_meet : iter 178 120528658 = iter 178 1084757921 := by
  decide +kernel
/-- Cell 7 at j = 1634: u = 35 + 1634*256 = 418339, B = 240963346, arrivals 128/185. -/
theorem cell7_arrivals :
    iter 128 240963346 = 1 ∧ iter 185 2168670113 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240963346 ↔ P 2168670113 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 240963346 ≠ iter k 2168670113 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1634: u = 419 + 1634*512 = 837027, B = 482127634, arrivals 132/129. -/
theorem cell8_arrivals :
    iter 132 482127634 = 1 ∧ iter 129 4339148705 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 482127634 ↔ P 4339148705 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 482127634 ≠ iter k 4339148705 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1634: u = 675 + 1634*1024 = 1673891, B = 964161298, arrivals 130/168. -/
theorem cell9_arrivals :
    iter 130 964161298 = 1 ∧ iter 168 8677451681 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 964161298 ↔ P 8677451681 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 167, value 2. -/
theorem cell9_meet : iter 167 964161298 = iter 167 8677451681 := by
  decide +kernel
/-- Cell 10 at j = 1634: u = 163 + 1634*2048 = 3346595, B = 1927638802, arrivals 134/180. -/
theorem cell10_arrivals :
    iter 134 1927638802 = 1 ∧ iter 180 17348749217 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1927638802 ↔ P 17348749217 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 179, value 2. -/
theorem cell10_meet : iter 179 1927638802 = iter 179 17348749217 := by
  decide +kernel
/-- Cell 11 at j = 1634: u = 1187 + 1634*4096 = 6694051, B = 3855773458, arrivals 170/170. -/
theorem cell11_arrivals :
    iter 170 3855773458 = 1 ∧ iter 170 34701961121 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3855773458 ↔ P 34701961121 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 36, value 65213201. -/
theorem cell11_meet : iter 36 3855773458 = iter 36 34701961121 := by
  decide +kernel
/-- Cell 12 at j = 1634: u = 7331 + 1634*8192 = 13393059, B = 7714402066, arrivals 117/136. -/
theorem cell12_arrivals :
    iter 117 7714402066 = 1 ∧ iter 136 69429618593 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7714402066 ↔ P 69429618593 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7714402066 ≠ iter k 69429618593 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1634: u = 3235 + 1634*16384 = 26774691, B = 15422222098, arrivals 134/172. -/
theorem cell13_arrivals :
    iter 134 15422222098 = 1 ∧ iter 172 138799998881 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15422222098 ↔ P 138799998881 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 171, value 2. -/
theorem cell13_meet : iter 171 15422222098 = iter 171 138799998881 := by
  decide +kernel
/-- Cell 14 at j = 1634: u = 11427 + 1634*32768 = 53554339, B = 30847299346, arrivals 192/192. -/
theorem cell14_arrivals :
    iter 192 30847299346 = 1 ∧ iter 192 277625694113 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30847299346 ↔ P 277625694113 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 186, value 20. -/
theorem cell14_meet : iter 186 30847299346 = iter 186 277625694113 := by
  decide +kernel
/-- Cell 16 at j = 1634: u = 27811 + 1634*131072 = 214199459, B = 123378888466, arrivals 137/121. -/
theorem cell16_arrivals :
    iter 137 123378888466 = 1 ∧ iter 121 1110409996193 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123378888466 ↔ P 1110409996193 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 136, value 2. -/
theorem cell16_meet : iter 136 123378888466 = iter 136 1110409996193 := by
  decide +kernel
/-- Cell 17 at j = 1634: u = 224419 + 1634*262144 = 428567715, B = 246855003922, arrivals 149/130. -/
theorem cell17_arrivals :
    iter 149 246855003922 = 1 ∧ iter 130 2221695035297 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246855003922 ↔ P 2221695035297 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 246855003922 ≠ iter k 2221695035297 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1634: u = 93347 + 1634*524288 = 856779939, B = 493505244946, arrivals 158/280. -/
theorem cell18_arrivals :
    iter 158 493505244946 = 1 ∧ iter 280 4441547204513 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 493505244946 ↔ P 4441547204513 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 279, value 2. -/
theorem cell18_meet : iter 279 493505244946 = iter 279 4441547204513 := by
  decide +kernel
/-- Cell 28 at j = 1634: u = 409824419 + 1634*452984832 = 740587039907, B = 426578134986514, arrivals 209/350. -/
theorem cell28_arrivals :
    iter 209 426578134986514 = 1 ∧ iter 350 3839203214878625 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 426578134986514 ↔ P 3839203214878625 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 426578134986514 ≠ iter k 3839203214878625 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 1634: [0, 1, 2, 4, 5, 7, 8, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1882450 ≠ iter k 16942049 ∧
    iter k 3765394 ≠ iter k 33888545 ∧
    iter k 7533586 ≠ iter k 67802273 ∧
    iter k 30128914 ≠ iter k 271160225 ∧
    iter k 60237586 ≠ iter k 542138273 ∧
    iter k 240963346 ≠ iter k 2168670113 ∧
    iter k 482127634 ≠ iter k 4339148705 ∧
    iter k 7714402066 ≠ iter k 69429618593 ∧
    iter k 246855003922 ≠ iter k 2221695035297 ∧
    iter k 426578134986514 ≠ iter k 3839203214878625 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1634
