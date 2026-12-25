set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2775.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2775, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2775 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2775.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2775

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










/-- Cell 0 at j = 2775: u = 0 + 2775*2 = 5550, B = 3196882, arrivals 150/128. -/
theorem cell0_arrivals :
    iter 150 3196882 = 1 ∧ iter 128 28771937 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3196882 ↔ P 28771937 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 149, value 2. -/
theorem cell0_meet : iter 149 3196882 = iter 149 28771937 := by
  decide +kernel
/-- Cell 1 at j = 2775: u = 1 + 2775*4 = 11101, B = 6394258, arrivals 67/83. -/
theorem cell1_arrivals :
    iter 67 6394258 = 1 ∧ iter 83 57548321 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6394258 ↔ P 57548321 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 82, value 2. -/
theorem cell1_meet : iter 82 6394258 = iter 82 57548321 := by
  decide +kernel
/-- Cell 2 at j = 2775: u = 7 + 2775*8 = 22207, B = 12791314, arrivals 92/168. -/
theorem cell2_arrivals :
    iter 92 12791314 = 1 ∧ iter 168 115121825 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12791314 ↔ P 115121825 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 167, value 2. -/
theorem cell2_meet : iter 167 12791314 = iter 167 115121825 := by
  decide +kernel
/-- Cell 3 at j = 2775: u = 11 + 2775*16 = 44411, B = 25580818, arrivals 93/101. -/
theorem cell3_arrivals :
    iter 93 25580818 = 1 ∧ iter 101 230227361 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25580818 ↔ P 230227361 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 100, value 2. -/
theorem cell3_meet : iter 100 25580818 = iter 100 230227361 := by
  decide +kernel
/-- Cell 4 at j = 2775: u = 19 + 2775*32 = 88819, B = 51159826, arrivals 132/151. -/
theorem cell4_arrivals :
    iter 132 51159826 = 1 ∧ iter 151 460438433 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51159826 ↔ P 460438433 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 51159826 ≠ iter k 460438433 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2775: u = 3 + 2775*64 = 177603, B = 102299410, arrivals 244/179. -/
theorem cell5_arrivals :
    iter 244 102299410 = 1 ∧ iter 179 920694689 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102299410 ↔ P 920694689 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 102299410 ≠ iter k 920694689 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2775: u = 99 + 2775*128 = 355299, B = 204652306, arrivals 172/153. -/
theorem cell6_arrivals :
    iter 172 204652306 = 1 ∧ iter 153 1841870753 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204652306 ↔ P 1841870753 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 204652306 ≠ iter k 1841870753 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2775: u = 35 + 2775*256 = 710435, B = 409210642, arrivals 116/154. -/
theorem cell7_arrivals :
    iter 116 409210642 = 1 ∧ iter 154 3682895777 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 409210642 ↔ P 3682895777 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 153, value 2. -/
theorem cell7_meet : iter 153 409210642 = iter 153 3682895777 := by
  decide +kernel
/-- Cell 8 at j = 2775: u = 419 + 2775*512 = 1421219, B = 818622226, arrivals 144/174. -/
theorem cell8_arrivals :
    iter 144 818622226 = 1 ∧ iter 174 7367600033 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 818622226 ↔ P 7367600033 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 173, value 2. -/
theorem cell8_meet : iter 173 818622226 = iter 173 7367600033 := by
  decide +kernel
/-- Cell 9 at j = 2775: u = 675 + 2775*1024 = 2842275, B = 1637150482, arrivals 91/175. -/
theorem cell9_arrivals :
    iter 91 1637150482 = 1 ∧ iter 175 14734354337 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1637150482 ↔ P 14734354337 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 174, value 2. -/
theorem cell9_meet : iter 174 1637150482 = iter 174 14734354337 := by
  decide +kernel
/-- Cell 10 at j = 2775: u = 163 + 2775*2048 = 5683363, B = 3273617170, arrivals 138/184. -/
theorem cell10_arrivals :
    iter 138 3273617170 = 1 ∧ iter 184 29462554529 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3273617170 ↔ P 29462554529 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 183, value 2. -/
theorem cell10_meet : iter 183 3273617170 = iter 183 29462554529 := by
  decide +kernel
/-- Cell 11 at j = 2775: u = 1187 + 2775*4096 = 11367587, B = 6547730194, arrivals 93/250. -/
theorem cell11_arrivals :
    iter 93 6547730194 = 1 ∧ iter 250 58929571745 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6547730194 ↔ P 58929571745 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6547730194 ≠ iter k 58929571745 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2775: u = 7331 + 2775*8192 = 22740131, B = 13098315538, arrivals 178/178. -/
theorem cell12_arrivals :
    iter 178 13098315538 = 1 ∧ iter 178 117884839841 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13098315538 ↔ P 117884839841 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 149, value 911. -/
theorem cell12_meet : iter 149 13098315538 = iter 149 117884839841 := by
  decide +kernel
/-- Cell 13 at j = 2775: u = 3235 + 2775*16384 = 45468835, B = 26190049042, arrivals 122/252. -/
theorem cell13_arrivals :
    iter 122 26190049042 = 1 ∧ iter 252 235710441377 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26190049042 ↔ P 235710441377 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 251, value 2. -/
theorem cell13_meet : iter 251 26190049042 = iter 251 235710441377 := by
  decide +kernel
/-- Cell 14 at j = 2775: u = 11427 + 2775*32768 = 90942627, B = 52382953234, arrivals 96/180. -/
theorem cell14_arrivals :
    iter 96 52382953234 = 1 ∧ iter 180 471446579105 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52382953234 ↔ P 471446579105 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 179, value 2. -/
theorem cell14_meet : iter 179 52382953234 = iter 179 471446579105 := by
  decide +kernel
/-- Cell 16 at j = 2775: u = 27811 + 2775*131072 = 363752611, B = 209521504018, arrivals 125/255. -/
theorem cell16_arrivals :
    iter 125 209521504018 = 1 ∧ iter 255 1885693536161 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209521504018 ↔ P 1885693536161 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 254, value 2. -/
theorem cell16_meet : iter 254 209521504018 = iter 254 1885693536161 := by
  decide +kernel
/-- Cell 17 at j = 2775: u = 224419 + 2775*262144 = 727674019, B = 419140235026, arrivals 172/229. -/
theorem cell17_arrivals :
    iter 172 419140235026 = 1 ∧ iter 229 3772262115233 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 419140235026 ↔ P 3772262115233 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 419140235026 ≠ iter k 3772262115233 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2775: u = 93347 + 2775*524288 = 1454992547, B = 838075707154, arrivals 127/257. -/
theorem cell18_arrivals :
    iter 127 838075707154 = 1 ∧ iter 257 7542681364385 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 838075707154 ↔ P 7542681364385 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 256, value 2. -/
theorem cell18_meet : iter 256 838075707154 = iter 256 7542681364385 := by
  decide +kernel
/-- Cell 28 at j = 2775: u = 409824419 + 2775*452984832 = 1257442733219, B = 724287014334226, arrivals 235/235. -/
theorem cell28_arrivals :
    iter 235 724287014334226 = 1 ∧ iter 235 6518583129008033 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 724287014334226 ↔ P 6518583129008033 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 170138342747. -/
theorem cell28_meet : iter 39 724287014334226 = iter 39 6518583129008033 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2775: [4, 5, 6, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 51159826 ≠ iter k 460438433 ∧
    iter k 102299410 ≠ iter k 920694689 ∧
    iter k 204652306 ≠ iter k 1841870753 ∧
    iter k 6547730194 ≠ iter k 58929571745 ∧
    iter k 419140235026 ≠ iter k 3772262115233 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2775
