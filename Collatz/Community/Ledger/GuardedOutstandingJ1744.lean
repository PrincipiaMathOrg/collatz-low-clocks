set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1744.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1744, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1744 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1744.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1744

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










/-- Cell 0 at j = 1744: u = 0 + 1744*2 = 3488, B = 2009170, arrivals 110/148. -/
theorem cell0_arrivals :
    iter 110 2009170 = 1 ∧ iter 148 18082529 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2009170 ↔ P 18082529 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 147, value 2. -/
theorem cell0_meet : iter 147 2009170 = iter 147 18082529 := by
  decide +kernel
/-- Cell 1 at j = 1744: u = 1 + 1744*4 = 6977, B = 4018834, arrivals 95/122. -/
theorem cell1_arrivals :
    iter 95 4018834 = 1 ∧ iter 122 36169505 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4018834 ↔ P 36169505 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4018834 ≠ iter k 36169505 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1744: u = 7 + 1744*8 = 13959, B = 8040466, arrivals 96/123. -/
theorem cell2_arrivals :
    iter 96 8040466 = 1 ∧ iter 123 72364193 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8040466 ↔ P 72364193 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8040466 ≠ iter k 72364193 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1744: u = 11 + 1744*16 = 27915, B = 16079122, arrivals 97/208. -/
theorem cell3_arrivals :
    iter 97 16079122 = 1 ∧ iter 208 144712097 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16079122 ↔ P 144712097 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16079122 ≠ iter k 144712097 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1744: u = 19 + 1744*32 = 55827, B = 32156434, arrivals 95/114. -/
theorem cell4_arrivals :
    iter 95 32156434 = 1 ∧ iter 114 289407905 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32156434 ↔ P 289407905 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 32156434 ≠ iter k 289407905 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1744: u = 3 + 1744*64 = 111619, B = 64292626, arrivals 69/172. -/
theorem cell5_arrivals :
    iter 69 64292626 = 1 ∧ iter 172 578633633 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64292626 ↔ P 578633633 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 64292626 ≠ iter k 578633633 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1744: u = 99 + 1744*128 = 223331, B = 128638738, arrivals 100/100. -/
theorem cell6_arrivals :
    iter 100 128638738 = 1 ∧ iter 100 1157748641 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128638738 ↔ P 1157748641 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 30, value 15471530. -/
theorem cell6_meet : iter 30 128638738 = iter 30 1157748641 := by
  decide +kernel
/-- Cell 7 at j = 1744: u = 35 + 1744*256 = 446499, B = 257183506, arrivals 174/174. -/
theorem cell7_arrivals :
    iter 174 257183506 = 1 ∧ iter 174 2314651553 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257183506 ↔ P 2314651553 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 25747391. -/
theorem cell7_meet : iter 16 257183506 = iter 16 2314651553 := by
  decide +kernel
/-- Cell 8 at j = 1744: u = 419 + 1744*512 = 893347, B = 514567954, arrivals 156/156. -/
theorem cell8_arrivals :
    iter 156 514567954 = 1 ∧ iter 156 4631111585 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 514567954 ↔ P 4631111585 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 38636174. -/
theorem cell8_meet : iter 18 514567954 = iter 18 4631111585 := by
  decide +kernel
/-- Cell 9 at j = 1744: u = 675 + 1744*1024 = 1786531, B = 1029041938, arrivals 103/168. -/
theorem cell9_arrivals :
    iter 103 1029041938 = 1 ∧ iter 168 9261377441 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1029041938 ↔ P 9261377441 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1029041938 ≠ iter k 9261377441 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1744: u = 163 + 1744*2048 = 3571875, B = 2057400082, arrivals 104/177. -/
theorem cell10_arrivals :
    iter 104 2057400082 = 1 ∧ iter 177 18516600737 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2057400082 ↔ P 18516600737 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2057400082 ≠ iter k 18516600737 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1744: u = 1187 + 1744*4096 = 7144611, B = 4115296018, arrivals 132/224. -/
theorem cell11_arrivals :
    iter 132 4115296018 = 1 ∧ iter 224 37037664161 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4115296018 ↔ P 37037664161 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 223, value 2. -/
theorem cell11_meet : iter 223 4115296018 = iter 223 37037664161 := by
  decide +kernel
/-- Cell 12 at j = 1744: u = 7331 + 1744*8192 = 14294179, B = 8233447186, arrivals 125/198. -/
theorem cell12_arrivals :
    iter 125 8233447186 = 1 ∧ iter 198 74101024673 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8233447186 ↔ P 74101024673 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8233447186 ≠ iter k 74101024673 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1744: u = 3235 + 1744*16384 = 28576931, B = 16460312338, arrivals 180/180. -/
theorem cell13_arrivals :
    iter 180 16460312338 = 1 ∧ iter 180 148142811041 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16460312338 ↔ P 148142811041 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 56, value 580646. -/
theorem cell13_meet : iter 56 16460312338 = iter 56 148142811041 := by
  decide +kernel
/-- Cell 14 at j = 1744: u = 11427 + 1744*32768 = 57158819, B = 32923479826, arrivals 143/143. -/
theorem cell14_arrivals :
    iter 143 32923479826 = 1 ∧ iter 143 296311318433 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32923479826 ↔ P 296311318433 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 74, value 2354474. -/
theorem cell14_meet : iter 74 32923479826 = iter 74 296311318433 := by
  decide +kernel
/-- Cell 16 at j = 1744: u = 27811 + 1744*131072 = 228617379, B = 131683610386, arrivals 110/145. -/
theorem cell16_arrivals :
    iter 110 131683610386 = 1 ∧ iter 145 1185152493473 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131683610386 ↔ P 1185152493473 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 131683610386 ≠ iter k 1185152493473 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1744: u = 224419 + 1744*262144 = 457403555, B = 263464447762, arrivals 138/203. -/
theorem cell17_arrivals :
    iter 138 263464447762 = 1 ∧ iter 203 2371180029857 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263464447762 ↔ P 2371180029857 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 263464447762 ≠ iter k 2371180029857 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1744: u = 93347 + 1744*524288 = 914451619, B = 526724132626, arrivals 204/204. -/
theorem cell18_arrivals :
    iter 204 526724132626 = 1 ∧ iter 204 4740517193633 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 526724132626 ↔ P 4740517193633 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 81, value 23836709. -/
theorem cell18_meet : iter 81 526724132626 = iter 81 4740517193633 := by
  decide +kernel
/-- Cell 28 at j = 1744: u = 409824419 + 1744*452984832 = 790415371427, B = 455279253942034, arrivals 247/274. -/
theorem cell28_arrivals :
    iter 247 455279253942034 = 1 ∧ iter 274 4097513285478305 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 455279253942034 ↔ P 4097513285478305 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 455279253942034 ≠ iter k 4097513285478305 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 1744: [1, 2, 3, 4, 5, 9, 10, 12, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4018834 ≠ iter k 36169505 ∧
    iter k 8040466 ≠ iter k 72364193 ∧
    iter k 16079122 ≠ iter k 144712097 ∧
    iter k 32156434 ≠ iter k 289407905 ∧
    iter k 64292626 ≠ iter k 578633633 ∧
    iter k 1029041938 ≠ iter k 9261377441 ∧
    iter k 2057400082 ≠ iter k 18516600737 ∧
    iter k 8233447186 ≠ iter k 74101024673 ∧
    iter k 131683610386 ≠ iter k 1185152493473 ∧
    iter k 263464447762 ≠ iter k 2371180029857 ∧
    iter k 455279253942034 ≠ iter k 4097513285478305 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1744
