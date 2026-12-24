set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2293.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2293, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2293 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2293.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2293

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










/-- Cell 0 at j = 2293: u = 0 + 2293*2 = 4586, B = 2641618, arrivals 112/169. -/
theorem cell0_arrivals :
    iter 112 2641618 = 1 ∧ iter 169 23774561 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2641618 ↔ P 23774561 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2641618 ≠ iter k 23774561 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2293: u = 1 + 2293*4 = 9173, B = 5283730, arrivals 124/132. -/
theorem cell1_arrivals :
    iter 124 5283730 = 1 ∧ iter 132 47553569 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5283730 ↔ P 47553569 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 131, value 2. -/
theorem cell1_meet : iter 131 5283730 = iter 131 47553569 := by
  decide +kernel
/-- Cell 2 at j = 2293: u = 7 + 2293*8 = 18351, B = 10570258, arrivals 190/133. -/
theorem cell2_arrivals :
    iter 190 10570258 = 1 ∧ iter 133 95132321 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10570258 ↔ P 95132321 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10570258 ≠ iter k 95132321 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2293: u = 11 + 2293*16 = 36699, B = 21138706, arrivals 145/145. -/
theorem cell3_arrivals :
    iter 145 21138706 = 1 ∧ iter 145 190248353 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21138706 ↔ P 190248353 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 35, value 238349. -/
theorem cell3_meet : iter 35 21138706 = iter 35 190248353 := by
  decide +kernel
/-- Cell 4 at j = 2293: u = 19 + 2293*32 = 73395, B = 42275602, arrivals 127/135. -/
theorem cell4_arrivals :
    iter 127 42275602 = 1 ∧ iter 135 380480417 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42275602 ↔ P 380480417 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 134, value 2. -/
theorem cell4_meet : iter 134 42275602 = iter 134 380480417 := by
  decide +kernel
/-- Cell 5 at j = 2293: u = 3 + 2293*64 = 146755, B = 84530962, arrivals 193/147. -/
theorem cell5_arrivals :
    iter 193 84530962 = 1 ∧ iter 147 760778657 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84530962 ↔ P 760778657 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 192, value 2. -/
theorem cell5_meet : iter 192 84530962 = iter 192 760778657 := by
  decide +kernel
/-- Cell 6 at j = 2293: u = 99 + 2293*128 = 293603, B = 169115410, arrivals 137/194. -/
theorem cell6_arrivals :
    iter 137 169115410 = 1 ∧ iter 194 1522038689 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169115410 ↔ P 1522038689 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 169115410 ≠ iter k 1522038689 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2293: u = 35 + 2293*256 = 587043, B = 338136850, arrivals 176/130. -/
theorem cell7_arrivals :
    iter 176 338136850 = 1 ∧ iter 130 3043231649 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 338136850 ↔ P 3043231649 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 175, value 2. -/
theorem cell7_meet : iter 175 338136850 = iter 175 3043231649 := by
  decide +kernel
/-- Cell 8 at j = 2293: u = 419 + 2293*512 = 1174435, B = 676474642, arrivals 196/196. -/
theorem cell8_arrivals :
    iter 196 676474642 = 1 ∧ iter 196 6088271777 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 676474642 ↔ P 6088271777 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 42856499. -/
theorem cell8_meet : iter 23 676474642 = iter 23 6088271777 := by
  decide +kernel
/-- Cell 9 at j = 2293: u = 675 + 2293*1024 = 2348707, B = 1352855314, arrivals 224/121. -/
theorem cell9_arrivals :
    iter 224 1352855314 = 1 ∧ iter 121 12175697825 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1352855314 ↔ P 12175697825 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1352855314 ≠ iter k 12175697825 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2293: u = 163 + 2293*2048 = 4696227, B = 2705026834, arrivals 141/179. -/
theorem cell10_arrivals :
    iter 141 2705026834 = 1 ∧ iter 179 24345241505 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2705026834 ↔ P 24345241505 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 178, value 2. -/
theorem cell10_meet : iter 178 2705026834 = iter 178 24345241505 := by
  decide +kernel
/-- Cell 11 at j = 2293: u = 1187 + 2293*4096 = 9393315, B = 5410549522, arrivals 199/256. -/
theorem cell11_arrivals :
    iter 199 5410549522 = 1 ∧ iter 256 48694945697 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5410549522 ↔ P 48694945697 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5410549522 ≠ iter k 48694945697 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2293: u = 7331 + 2293*8192 = 18791587, B = 10823954194, arrivals 257/162. -/
theorem cell12_arrivals :
    iter 257 10823954194 = 1 ∧ iter 162 97415587745 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10823954194 ↔ P 97415587745 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10823954194 ≠ iter k 97415587745 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2293: u = 3235 + 2293*16384 = 37571747, B = 21641326354, arrivals 136/201. -/
theorem cell13_arrivals :
    iter 136 21641326354 = 1 ∧ iter 201 194771937185 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21641326354 ↔ P 194771937185 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 21641326354 ≠ iter k 194771937185 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2293: u = 11427 + 2293*32768 = 75148451, B = 43285507858, arrivals 129/164. -/
theorem cell14_arrivals :
    iter 129 43285507858 = 1 ∧ iter 164 389569570721 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43285507858 ↔ P 389569570721 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 43285507858 ≠ iter k 389569570721 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2293: u = 27811 + 2293*131072 = 300575907, B = 173131722514, arrivals 147/185. -/
theorem cell16_arrivals :
    iter 147 173131722514 = 1 ∧ iter 185 1558185502625 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173131722514 ↔ P 1558185502625 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 184, value 2. -/
theorem cell16_meet : iter 184 173131722514 = iter 184 1558185502625 := by
  decide +kernel
/-- Cell 17 at j = 2293: u = 224419 + 2293*262144 = 601320611, B = 346360672018, arrivals 129/262. -/
theorem cell17_arrivals :
    iter 129 346360672018 = 1 ∧ iter 262 3117246048161 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 346360672018 ↔ P 3117246048161 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 346360672018 ≠ iter k 3117246048161 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2293: u = 93347 + 2293*524288 = 1202285731, B = 692516581138, arrivals 225/141. -/
theorem cell18_arrivals :
    iter 225 692516581138 = 1 ∧ iter 141 6232649230241 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 692516581138 ↔ P 6232649230241 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 224, value 2. -/
theorem cell18_meet : iter 224 692516581138 = iter 224 6232649230241 := by
  decide +kernel
/-- Cell 28 at j = 2293: u = 409824419 + 2293*452984832 = 1039104044195, B = 598523929456402, arrivals 192/192. -/
theorem cell28_arrivals :
    iter 192 598523929456402 = 1 ∧ iter 192 5386715365107617 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 598523929456402 ↔ P 5386715365107617 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 52723506413. -/
theorem cell28_meet : iter 42 598523929456402 = iter 42 5386715365107617 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2293: [0, 2, 6, 9, 11, 12, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2641618 ≠ iter k 23774561 ∧
    iter k 10570258 ≠ iter k 95132321 ∧
    iter k 169115410 ≠ iter k 1522038689 ∧
    iter k 1352855314 ≠ iter k 12175697825 ∧
    iter k 5410549522 ≠ iter k 48694945697 ∧
    iter k 10823954194 ≠ iter k 97415587745 ∧
    iter k 21641326354 ≠ iter k 194771937185 ∧
    iter k 43285507858 ≠ iter k 389569570721 ∧
    iter k 346360672018 ≠ iter k 3117246048161 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2293
