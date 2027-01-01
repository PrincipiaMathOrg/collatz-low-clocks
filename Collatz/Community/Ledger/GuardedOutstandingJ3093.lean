set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3093.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3093, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3093 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3093.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3093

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










/-- Cell 0 at j = 3093: u = 0 + 3093*2 = 6186, B = 3563218, arrivals 68/114. -/
theorem cell0_arrivals :
    iter 68 3563218 = 1 ∧ iter 114 32068961 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3563218 ↔ P 32068961 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 113, value 2. -/
theorem cell0_meet : iter 113 3563218 = iter 113 32068961 := by
  decide +kernel
/-- Cell 1 at j = 3093: u = 1 + 3093*4 = 12373, B = 7126930, arrivals 99/99. -/
theorem cell1_arrivals :
    iter 99 7126930 = 1 ∧ iter 99 64142369 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7126930 ↔ P 64142369 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 70, value 911. -/
theorem cell1_meet : iter 70 7126930 = iter 70 64142369 := by
  decide +kernel
/-- Cell 2 at j = 3093: u = 7 + 3093*8 = 24751, B = 14256658, arrivals 211/84. -/
theorem cell2_arrivals :
    iter 211 14256658 = 1 ∧ iter 84 128309921 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14256658 ↔ P 128309921 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14256658 ≠ iter k 128309921 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3093: u = 11 + 3093*16 = 49499, B = 28511506, arrivals 117/85. -/
theorem cell3_arrivals :
    iter 117 28511506 = 1 ∧ iter 85 256603553 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28511506 ↔ P 256603553 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 116, value 2. -/
theorem cell3_meet : iter 116 28511506 = iter 116 256603553 := by
  decide +kernel
/-- Cell 4 at j = 3093: u = 19 + 3093*32 = 98995, B = 57021202, arrivals 102/175. -/
theorem cell4_arrivals :
    iter 102 57021202 = 1 ∧ iter 175 513190817 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57021202 ↔ P 513190817 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 57021202 ≠ iter k 513190817 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3093: u = 3 + 3093*64 = 197955, B = 114022162, arrivals 195/87. -/
theorem cell5_arrivals :
    iter 195 114022162 = 1 ∧ iter 87 1026199457 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114022162 ↔ P 1026199457 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 194, value 2. -/
theorem cell5_meet : iter 194 114022162 = iter 194 1026199457 := by
  decide +kernel
/-- Cell 6 at j = 3093: u = 99 + 3093*128 = 396003, B = 228097810, arrivals 177/88. -/
theorem cell6_arrivals :
    iter 177 228097810 = 1 ∧ iter 88 2052880289 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228097810 ↔ P 2052880289 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 228097810 ≠ iter k 2052880289 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3093: u = 35 + 3093*256 = 791843, B = 456101650, arrivals 105/121. -/
theorem cell7_arrivals :
    iter 105 456101650 = 1 ∧ iter 121 4104914849 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 456101650 ↔ P 4104914849 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 120, value 2. -/
theorem cell7_meet : iter 120 456101650 = iter 120 4104914849 := by
  decide +kernel
/-- Cell 8 at j = 3093: u = 419 + 3093*512 = 1584035, B = 912404242, arrivals 187/187. -/
theorem cell8_arrivals :
    iter 187 912404242 = 1 ∧ iter 187 8211638177 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 912404242 ↔ P 8211638177 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 38535518. -/
theorem cell8_meet : iter 22 912404242 = iter 22 8211638177 := by
  decide +kernel
/-- Cell 9 at j = 3093: u = 675 + 3093*1024 = 3167907, B = 1824714514, arrivals 180/180. -/
theorem cell9_arrivals :
    iter 180 1824714514 = 1 ∧ iter 180 16422430625 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1824714514 ↔ P 16422430625 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 35, value 20574425. -/
theorem cell9_meet : iter 35 1824714514 = iter 35 16422430625 := by
  decide +kernel
/-- Cell 10 at j = 3093: u = 163 + 3093*2048 = 6334627, B = 3648745234, arrivals 97/265. -/
theorem cell10_arrivals :
    iter 97 3648745234 = 1 ∧ iter 265 32838707105 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3648745234 ↔ P 32838707105 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 264, value 2. -/
theorem cell10_meet : iter 264 3648745234 = iter 264 32838707105 := by
  decide +kernel
/-- Cell 11 at j = 3093: u = 1187 + 3093*4096 = 12670115, B = 7297986322, arrivals 182/182. -/
theorem cell11_arrivals :
    iter 182 7297986322 = 1 ∧ iter 182 65681876897 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7297986322 ↔ P 65681876897 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 104, value 776. -/
theorem cell11_meet : iter 104 7297986322 = iter 104 65681876897 := by
  decide +kernel
/-- Cell 12 at j = 3093: u = 7331 + 3093*8192 = 25345187, B = 14598827794, arrivals 221/126. -/
theorem cell12_arrivals :
    iter 221 14598827794 = 1 ∧ iter 126 131389450145 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14598827794 ↔ P 131389450145 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14598827794 ≠ iter k 131389450145 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3093: u = 3235 + 3093*16384 = 50678947, B = 29191073554, arrivals 192/95. -/
theorem cell13_arrivals :
    iter 192 29191073554 = 1 ∧ iter 95 262719661985 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29191073554 ↔ P 262719661985 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29191073554 ≠ iter k 262719661985 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3093: u = 11427 + 3093*32768 = 101362851, B = 58385002258, arrivals 166/166. -/
theorem cell14_arrivals :
    iter 166 58385002258 = 1 ∧ iter 166 525465020321 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58385002258 ↔ P 525465020321 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 41, value 277726826. -/
theorem cell14_meet : iter 41 58385002258 = iter 41 525465020321 := by
  decide +kernel
/-- Cell 16 at j = 3093: u = 27811 + 3093*131072 = 405433507, B = 233529700114, arrivals 130/130. -/
theorem cell16_arrivals :
    iter 130 233529700114 = 1 ∧ iter 130 2101767301025 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233529700114 ↔ P 2101767301025 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 108, value 173. -/
theorem cell16_meet : iter 108 233529700114 = iter 108 2101767301025 := by
  decide +kernel
/-- Cell 17 at j = 3093: u = 224419 + 3093*262144 = 811035811, B = 467156627218, arrivals 272/188. -/
theorem cell17_arrivals :
    iter 272 467156627218 = 1 ∧ iter 188 4204409644961 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 467156627218 ↔ P 4204409644961 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 271, value 2. -/
theorem cell17_meet : iter 271 467156627218 = iter 271 4204409644961 := by
  decide +kernel
/-- Cell 18 at j = 3093: u = 93347 + 3093*524288 = 1621716131, B = 934108491538, arrivals 132/170. -/
theorem cell18_arrivals :
    iter 132 934108491538 = 1 ∧ iter 170 8406976423841 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 934108491538 ↔ P 8406976423841 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 169, value 2. -/
theorem cell18_meet : iter 169 934108491538 = iter 169 8406976423841 := by
  decide +kernel
/-- Cell 28 at j = 3093: u = 409824419 + 3093*452984832 = 1401491909795, B = 807259340042002, arrivals 335/175. -/
theorem cell28_arrivals :
    iter 335 807259340042002 = 1 ∧ iter 175 7265334060378017 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 807259340042002 ↔ P 7265334060378017 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 334, value 2. -/
theorem cell28_meet : iter 334 807259340042002 = iter 334 7265334060378017 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3093: [2, 4, 6, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14256658 ≠ iter k 128309921 ∧
    iter k 57021202 ≠ iter k 513190817 ∧
    iter k 228097810 ≠ iter k 2052880289 ∧
    iter k 14598827794 ≠ iter k 131389450145 ∧
    iter k 29191073554 ≠ iter k 262719661985 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ3093
