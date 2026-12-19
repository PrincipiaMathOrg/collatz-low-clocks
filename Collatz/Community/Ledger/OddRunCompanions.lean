import Collatz.Community.Ledger.OddCompanionGraph

/-!
# Three companion families on runs of ones and twos

Exponent words as in `OddBlockDescent.Graph`: `RunsWord u x y` is an exact odd trajectory from `x`
to `y` with halving counts `u`. This module formalizes three paper theorems of anton with the
affine edges of `OddCompanionGraph` (`Edge`, `check_iff`, `Edge.trans`).

* n-7dbc04d22d. Case I: arbitrary concatenations of `12` and `122`, companions
  `B(x) = (7x - 21)/8` and `A = 2B + 1`. Case II: `112` and `1122`, `B(x) = (x - 15)/8`, `A = 2B + 1`.
  The short block leads to `B`, the long one to `A` (`descentI`, `descentII`).
* n-3b98608ffb. Arbitrary concatenations of `1^(a+3) 2^(b+2) 1321`, with `a, b` free in every
  block, and the companion `(7x - 1)/8` (`descentT`).
* n-836b591ffb. Blocks `1^(s+a) 2^(b+k+h)` with `H(x) = r(x + 1) - 1`, `J(x) = 2^j r (x - 1) + 1`,
  `r = A/2^s`. `binary_descent` takes any parameters with `3 ≤ A < 2^s` and the two edges
  `F_U ∘ H = J ∘ F_(1^s 2^k)`, `F_V ∘ J = H ∘ F_(2^h)`. `descent14` and `descent10` are the two
  parameter choices of the note.

The descents share one argument (`two_descent`): at every cut the label is one of two states,
chosen by the previous block, and `Graph.propagate` carries the companion along. Each family gives
`must_exit_divergent` and `must_exit_cycle` at a least start. Only these companion constructions
are formalized.
-/

namespace CollatzConjecture.OddRunCompanions

open CollatzConjecture.OddBlockDescent.Graph
open CollatzConjecture.OddCompanionGraph (F phi Edge check_iff good_cons good_append good_rep
  good_of_list)
open CollatzConjecture.OddTranslation (off_cons off_nil)

variable {x y z m : ℕ}

theorem recast {s t : State} {u u' v v' : List ℕ} (h : Edge s t u v) (e1 : u = u')
    (e2 : v = v') : Edge s t u' v' := e1 ▸ e2 ▸ h

/-! ## A descent with two cut labels -/

open Classical in
/-- The label at the `i`-th cut: `A` right after a `Q`-block, otherwise `B`. -/
noncomputable def lab (Q : ℕ → ℕ → Prop) (B A : State) (X : ℕ → ℕ) : ℕ → State
  | 0 => B
  | i + 1 => if Q (X i) (X (i + 1)) then A else B

open Classical in
/-- The companion value at the `i`-th cut. -/
noncomputable def val (Q : ℕ → ℕ → Prop) (fB fA : ℕ → ℕ) (X : ℕ → ℕ) : ℕ → ℕ
  | 0 => fB (X 0)
  | i + 1 => if Q (X i) (X (i + 1)) then fA (X (i + 1)) else fB (X (i + 1))

theorem lab_cases (Q : ℕ → ℕ → Prop) (B A : State) (fB fA X : ℕ → ℕ) (i : ℕ) :
    (lab Q B A X i = B ∧ val Q fB fA X i = fB (X i)) ∨
      (lab Q B A X i = A ∧ val Q fB fA X i = fA (X i)) := by
  cases i with
  | zero => left; exact ⟨rfl, rfl⟩
  | succ i =>
    by_cases c : Q (X i) (X (i + 1))
    · right
      exact ⟨by simp only [lab, c, ↓reduceIte], by simp only [val, c, ↓reduceIte]⟩
    · left
      exact ⟨by simp only [lab, c, ↓reduceIte], by simp only [val, c, ↓reduceIte]⟩

/-- The companion `f x` of the cut `x` in state `s`: related, odd and above `4`. -/
def Cut (s : State) (f : ℕ → ℕ) (x : ℕ) : Prop := Rel s x (f x) ∧ f x % 2 = 1 ∧ 4 < f x

/-- Two cut labels `B`, `A`: blocks of kind `P` lead to `B`, blocks of kind `Q` lead to `A`. -/
theorem two_descent {P Q : ℕ → ℕ → Prop} {B A : State} {K : ℕ} {fB fA : ℕ → ℕ}
    (hB : Small K B) (hA : Small K A)
    (cB : ∀ x y z, (P x y ∨ Q x y) → (P y z ∨ Q y z) → Cut B fB x)
    (cA : ∀ x y z, (P x y ∨ Q x y) → (P y z ∨ Q y z) → Cut A fA x)
    (first : ∀ x y z, (P x y ∨ Q x y) → (P y z ∨ Q y z) → 0 < fB x ∧ fB x < x)
    (pBP : ∀ x y, P x y → Pair B B x y) (pBQ : ∀ x y, Q x y → Pair B A x y)
    (pAP : ∀ x y, P x y → Pair A B x y) (pAQ : ∀ x y, Q x y → Pair A A x y)
    (g : ∃ X : ℕ → ℕ, X 0 = m ∧ ∀ i, P (X i) (X (i + 1)) ∨ Q (X i) (X (i + 1))) :
    Descent m := by
  obtain ⟨X, rfl, h⟩ := g
  have hc : ∀ i, Cut B fB (X i) ∧ Cut A fA (X i) := fun i =>
    ⟨cB _ _ _ (h i) (h (i + 1)), cA _ _ _ (h i) (h (i + 1))⟩
  obtain ⟨p0, p1⟩ := first _ _ _ (h 0) (h 1)
  refine ⟨fB (X 0), p0, p1, ?_⟩
  refine propagate (X := X) (Y := val Q fB fA X) (s := lab Q B A X) (K := K) ⟨0, rfl⟩ ⟨0, rfl⟩
    ?_ ?_ ?_ ?_ ?_
  · intro i
    rcases lab_cases Q B A fB fA X i with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · exact hB
    · exact hA
  · intro i
    rcases lab_cases Q B A fB fA X i with ⟨e, t⟩ | ⟨e, t⟩ <;> rw [e, t]
    · exact (hc i).1.1
    · exact (hc i).2.1
  · intro i
    rcases lab_cases Q B A fB fA X i with ⟨-, t⟩ | ⟨-, t⟩ <;> rw [t]
    · exact (hc i).1.2.1
    · exact (hc i).2.2.1
  · intro i
    rcases lab_cases Q B A fB fA X i with ⟨-, t⟩ | ⟨-, t⟩ <;> rw [t]
    · exact (hc i).1.2.2
    · exact (hc i).2.2.2
  · intro i
    by_cases c : Q (X i) (X (i + 1))
    · have e : lab Q B A X (i + 1) = A := by simp only [lab, c, ↓reduceIte]
      rw [e]
      rcases lab_cases Q B A fB fA X i with ⟨e', -⟩ | ⟨e', -⟩ <;> rw [e']
      · exact pBQ _ _ c
      · exact pAQ _ _ c
    · have e : lab Q B A X (i + 1) = B := by simp only [lab, c, ↓reduceIte]
      rw [e]
      have p : P (X i) (X (i + 1)) := (h i).resolve_right c
      rcases lab_cases Q B A fB fA X i with ⟨e', -⟩ | ⟨e', -⟩ <;> rw [e']
      · exact pBP _ _ p
      · exact pAP _ _ p

/-- One cut label. -/
theorem one_descent {P : ℕ → ℕ → Prop} {S : State} {K : ℕ} {f : ℕ → ℕ} (hS : Small K S)
    (c : ∀ x y z, P x y → P y z → Cut S f x) (first : ∀ x y z, P x y → P y z → 0 < f x ∧ f x < x)
    (p : ∀ x y, P x y → Pair S S x y)
    (g : ∃ X : ℕ → ℕ, X 0 = m ∧ ∀ i, P (X i) (X (i + 1))) : Descent m :=
  two_descent (Q := fun _ _ => False) (A := S) (fA := f) hS hS
    (fun x y z a b => c x y z (a.resolve_right id) (b.resolve_right id))
    (fun x y z a b => c x y z (a.resolve_right id) (b.resolve_right id))
    (fun x y z a b => first x y z (a.resolve_right id) (b.resolve_right id))
    p (fun _ _ q => q.elim) p (fun _ _ q => q.elim)
    (by
      obtain ⟨X, e, h⟩ := g
      exact ⟨X, e, fun i => Or.inl (h i)⟩)

theorem exit_divergent (d : Descent m) (below : ∀ z, 0 < z → z < m → OddBlockDescent.HasBound z) :
    OddBlockDescent.HasBound m := by
  obtain ⟨z, q, t, _, r⟩ := d
  exact r.mpr (below z q t)

theorem exit_cycle (d : Descent m)
    (below : ∀ z, 0 < z → z < m → OddBlockDescent.HasBound z → OddBlockDescent.Reaches z 1) :
    ¬ OddBlockDescent.HasBound m := by
  obtain ⟨z, q, t, f, r⟩ := d
  exact fun b => f (below z q t (r.mp b))

/-! ## n-7dbc04d22d, case I: blocks `12` and `122` -/

/-- `(7x - 21)/8`. -/
def BI : State := ⟨7, 0, 21, 8, by decide, by decide⟩
/-- `(7x - 17)/4 = 2 BI + 1`. -/
def AI : State := ⟨7, 0, 17, 4, by decide, by decide⟩

theorem eI_BP : Edge BI BI [1, 2] [2, 1] := by
  intro q
  simp only [phi, F, BI, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eI_BQ : Edge BI AI [1, 2, 2] [1, 2, 1] := by
  intro q
  simp only [phi, F, BI, AI, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eI_AP : Edge AI BI [1, 2] [1, 3] := by
  intro q
  simp only [phi, F, BI, AI, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eI_AQ : Edge AI AI [1, 2, 2] [1, 1, 3] := by
  intro q
  simp only [phi, F, AI, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem res12 {w : List ℕ} (h : RunsWord (1 :: 2 :: w) x y) : x % 16 = 11 := by
  obtain ⟨-, hx, t, ht, -, h2, u, hu, hw⟩ := h
  have := hw.start
  norm_num at ht hu
  omega

def HopI (x y : ℕ) : Prop := RunsWord [1, 2] x y ∨ RunsWord [1, 2, 2] x y

/-- An infinite itinerary cut into blocks `12` and `122`. -/
def WalkI (m : ℕ) : Prop := ∃ X : ℕ → ℕ, X 0 = m ∧ ∀ i, HopI (X i) (X (i + 1))

theorem resI (h : HopI x y) : x % 16 = 11 := by
  rcases h with h | h
  · exact res12 h
  · exact res12 h

theorem descentI (g : WalkI m) : Descent m := by
  refine two_descent (P := RunsWord [1, 2]) (Q := RunsWord [1, 2, 2]) (B := BI) (A := AI) (K := 21)
    (fB := fun x => (7 * x - 21) / 8) (fA := fun x => (7 * x - 17) / 4)
    (show 7 ≤ 21 ∧ 0 ≤ 21 ∧ 21 ≤ 21 ∧ 8 ≤ 21 by omega)
    (show 7 ≤ 21 ∧ 0 ≤ 21 ∧ 17 ≤ 21 ∧ 4 ≤ 21 by omega) ?_ ?_ ?_
    (fun x y r => ⟨_, [2, 1], by simp, by simp, r, good_of_list _ (by decide), check_iff.mpr eI_BP⟩)
    (fun x y r => ⟨_, [1, 2, 1], by simp, by simp, r, good_of_list _ (by decide),
      check_iff.mpr eI_BQ⟩)
    (fun x y r => ⟨_, [1, 3], by simp, by simp, r, good_of_list _ (by decide), check_iff.mpr eI_AP⟩)
    (fun x y r => ⟨_, [1, 1, 3], by simp, by simp, r, good_of_list _ (by decide),
      check_iff.mpr eI_AQ⟩) g
  · intro x y z h _
    have r := resI h
    refine ⟨?_, ?_, ?_⟩
    · show 8 * ((7 * x - 21) / 8) + 21 = 7 * x + 0
      omega
    · show (7 * x - 21) / 8 % 2 = 1
      omega
    · show 4 < (7 * x - 21) / 8
      omega
  · intro x y z h _
    have r := resI h
    refine ⟨?_, ?_, ?_⟩
    · show 4 * ((7 * x - 17) / 4) + 17 = 7 * x + 0
      omega
    · show (7 * x - 17) / 4 % 2 = 1
      omega
    · show 4 < (7 * x - 17) / 4
      omega
  · intro x y z h _
    have r := resI h
    constructor <;> omega

theorem must_exit_divergentI (below : ∀ z, 0 < z → z < m → OddBlockDescent.HasBound z)
    (bad : ¬ OddBlockDescent.HasBound m) : ¬ WalkI m :=
  fun g => bad (exit_divergent (descentI g) below)

theorem must_exit_cycleI
    (below : ∀ z, 0 < z → z < m → OddBlockDescent.HasBound z → OddBlockDescent.Reaches z 1)
    (b : OddBlockDescent.HasBound m) : ¬ WalkI m :=
  fun g => exit_cycle (descentI g) below b

/-! ## n-7dbc04d22d, case II: blocks `112` and `1122` -/

/-- `(x - 15)/8`. -/
def BII : State := ⟨1, 0, 15, 8, by decide, by decide⟩
/-- `(x - 11)/4 = 2 BII + 1`. -/
def AII : State := ⟨1, 0, 11, 4, by decide, by decide⟩

theorem eII_BP : Edge BII BII [1, 1, 2] [1, 2, 1] := by
  intro q
  simp only [phi, F, BII, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eII_BQ : Edge BII AII [1, 1, 2, 2] [1, 1, 2, 1] := by
  intro q
  simp only [phi, F, BII, AII, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eII_AP : Edge AII BII [1, 1, 2] [1, 1, 3] := by
  intro q
  simp only [phi, F, BII, AII, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eII_AQ : Edge AII AII [1, 1, 2, 2] [1, 1, 1, 3] := by
  intro q
  simp only [phi, F, AII, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem res112 {w : List ℕ} (h : RunsWord (1 :: 1 :: 2 :: w) x y) : x % 32 = 7 := by
  obtain ⟨-, hx, t, ht, -, h1, u, hu, -, h2, v, hv, hw⟩ := h
  have := hw.start
  norm_num at ht hu hv
  omega

def HopII (x y : ℕ) : Prop := RunsWord [1, 1, 2] x y ∨ RunsWord [1, 1, 2, 2] x y

/-- An infinite itinerary cut into blocks `112` and `1122`. -/
def WalkII (m : ℕ) : Prop := ∃ X : ℕ → ℕ, X 0 = m ∧ ∀ i, HopII (X i) (X (i + 1))

theorem resII (h : HopII x y) : x % 32 = 7 := by
  rcases h with h | h
  · exact res112 h
  · exact res112 h

/-- The cuts `7` and `39` cannot be followed by a second block. -/
theorem bigII (h : HopII x y) (g : HopII y z) : 71 ≤ x := by
  have rx := resII h
  have ry := resII g
  rcases h with h | h
  · obtain ⟨-, hx, t, ht, -, h1, u, hu, -, h2, v, hv, e, -⟩ := h
    norm_num at ht hu hv
    omega
  · obtain ⟨-, hx, t, ht, -, h1, u, hu, -, h2, v, hv, -, h3, w, hw, e, -⟩ := h
    norm_num at ht hu hv hw
    omega

theorem descentII (g : WalkII m) : Descent m := by
  refine two_descent (P := RunsWord [1, 1, 2]) (Q := RunsWord [1, 1, 2, 2]) (B := BII) (A := AII)
    (K := 15)
    (fB := fun x => (x - 15) / 8) (fA := fun x => (x - 11) / 4)
    (show 1 ≤ 15 ∧ 0 ≤ 15 ∧ 15 ≤ 15 ∧ 8 ≤ 15 by omega)
    (show 1 ≤ 15 ∧ 0 ≤ 15 ∧ 11 ≤ 15 ∧ 4 ≤ 15 by omega) ?_ ?_ ?_
    (fun x y r => ⟨_, [1, 2, 1], by simp, by simp, r, good_of_list _ (by decide),
      check_iff.mpr eII_BP⟩)
    (fun x y r => ⟨_, [1, 1, 2, 1], by simp, by simp, r, good_of_list _ (by decide),
      check_iff.mpr eII_BQ⟩)
    (fun x y r => ⟨_, [1, 1, 3], by simp, by simp, r, good_of_list _ (by decide),
      check_iff.mpr eII_AP⟩)
    (fun x y r => ⟨_, [1, 1, 1, 3], by simp, by simp, r, good_of_list _ (by decide),
      check_iff.mpr eII_AQ⟩) g
  · intro x y z h k
    have r := resII h
    have b := bigII h k
    refine ⟨?_, ?_, ?_⟩
    · show 8 * ((x - 15) / 8) + 15 = 1 * x + 0
      omega
    · show (x - 15) / 8 % 2 = 1
      omega
    · show 4 < (x - 15) / 8
      omega
  · intro x y z h k
    have r := resII h
    have b := bigII h k
    refine ⟨?_, ?_, ?_⟩
    · show 4 * ((x - 11) / 4) + 11 = 1 * x + 0
      omega
    · show (x - 11) / 4 % 2 = 1
      omega
    · show 4 < (x - 11) / 4
      omega
  · intro x y z h k
    have b := bigII h k
    constructor <;> omega

theorem must_exit_divergentII (below : ∀ z, 0 < z → z < m → OddBlockDescent.HasBound z)
    (bad : ¬ OddBlockDescent.HasBound m) : ¬ WalkII m :=
  fun g => bad (exit_divergent (descentII g) below)

theorem must_exit_cycleII
    (below : ∀ z, 0 < z → z < m → OddBlockDescent.HasBound z → OddBlockDescent.Reaches z 1)
    (b : OddBlockDescent.HasBound m) : ¬ WalkII m :=
  fun g => exit_cycle (descentII g) below b

/-! ## n-3b98608ffb: blocks `1^(a+3) 2^(b+2) 1321` -/

/-- The input block `1^(a+3) 2^(b+2) 1321`. -/
def tail (a b : ℕ) : List ℕ := List.replicate (a + 3) 1 ++ List.replicate (b + 2) 2 ++ [1, 3, 2, 1]

/-- The output block `1^a 211 2^b 111223`. -/
def tout (a b : ℕ) : List ℕ :=
  List.replicate a 1 ++ [2, 1, 1] ++ List.replicate b 2 ++ [1, 1, 1, 2, 2, 3]

/-- The state `(A, B)` stands for `y = (A x + B)/16`. -/
def T0 : State := ⟨14, 0, 2, 16, by decide, by decide⟩
def T1 : State := ⟨7, 0, 1, 16, by decide, by decide⟩
def T2 : State := ⟨7, 3, 0, 16, by decide, by decide⟩
def T3 : State := ⟨7, 9, 0, 16, by decide, by decide⟩
def T4 : State := ⟨14, 18, 0, 16, by decide, by decide⟩
def T5 : State := ⟨28, 28, 0, 16, by decide, by decide⟩
def T6 : State := ⟨28, 36, 0, 16, by decide, by decide⟩
def T7 : State := ⟨56, 24, 0, 16, by decide, by decide⟩
def T8 : State := ⟨56, 8, 0, 16, by decide, by decide⟩

theorem t00 : Edge T0 T0 [1] [1] := by
  intro q
  simp only [phi, F, T0, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem t01 : Edge T0 T1 [1] [2] := by
  intro q
  simp only [phi, F, T0, T1, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem t12 : Edge T1 T2 [1] [1] := by
  intro q
  simp only [phi, F, T1, T2, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem t23 : Edge T2 T3 [1] [1] := by
  intro q
  simp only [phi, F, T2, T3, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem t33 : Edge T3 T3 [2] [2] := by
  intro q
  simp only [phi, F, T3, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem t34 : Edge T3 T4 [2] [1] := by
  intro q
  simp only [phi, F, T3, T4, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem t45 : Edge T4 T5 [2] [1] := by
  intro q
  simp only [phi, F, T4, T5, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem t56 : Edge T5 T6 [1] [1] := by
  intro q
  simp only [phi, F, T5, T6, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem t67 : Edge T6 T7 [3] [2] := by
  intro q
  simp only [phi, F, T6, T7, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem t78 : Edge T7 T8 [2] [2] := by
  intro q
  simp only [phi, F, T7, T8, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem t80 : Edge T8 T0 [1] [3] := by
  intro q
  simp only [phi, F, T8, T0, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem loop {s : State} {e : ℕ} (h : Edge s s [e] [e]) (n : ℕ) :
    Edge s s (List.replicate n e) (List.replicate n e) := by
  induction n with
  | zero => exact OddCompanionGraph.Edge.nil _
  | succ n ih =>
    have k := h.trans ih
    simp only [List.singleton_append] at k
    simp only [List.replicate_succ]
    exact k

theorem tail_edge (a b : ℕ) : Edge T0 T0 (tail a b) (tout a b) := by
  have k := (((((((((((loop t00 a).trans t01).trans t12).trans t23).trans (loop t33 b)).trans
    t34).trans t45).trans t56).trans t67).trans t78).trans t80)
  refine recast k ?_ ?_
  · rw [tail, List.replicate_add, List.replicate_add]
    simp only [List.append_assoc]
    rfl
  · rw [tout]
    simp only [List.append_assoc]
    rfl

theorem res111 {w : List ℕ} (h : RunsWord (1 :: 1 :: 1 :: w) x y) : x % 16 = 15 := by
  obtain ⟨-, hx, t, ht, -, h1, u, hu, -, h2, v, hv, hw⟩ := h
  have := hw.start
  norm_num at ht hu hv
  omega

def HopT (x y : ℕ) : Prop := ∃ a b, RunsWord (tail a b) x y

/-- An infinite itinerary cut into blocks `1^(a+3) 2^(b+2) 1321`, `a, b` free in each block. -/
def WalkT (m : ℕ) : Prop := ∃ X : ℕ → ℕ, X 0 = m ∧ ∀ i, HopT (X i) (X (i + 1))

theorem resT (h : HopT x y) : x % 16 = 15 := by
  obtain ⟨a, b, h⟩ := h
  have h' : RunsWord (1 :: 1 :: 1 :: (List.replicate a 1 ++ List.replicate (b + 2) 2 ++
    [1, 3, 2, 1])) x y := h
  exact res111 h'

theorem tail_ne (a b : ℕ) : tail a b ≠ [] := by
  simp [tail]

theorem tout_ne (a b : ℕ) : tout a b ≠ [] := by
  simp [tout]

theorem tout_good (a b : ℕ) : Good (tout a b) := by
  rw [tout]
  exact good_append (good_append (good_append (good_rep a) (good_of_list _ (by decide)))
    (fun e he => by rw [List.eq_of_mem_replicate he]; exact two_pos))
    (good_of_list _ (by decide))

theorem descentT (g : WalkT m) : Descent m := by
  refine one_descent (P := HopT) (S := T0) (K := 16) (f := fun x => (7 * x - 1) / 8)
    (show 14 ≤ 16 ∧ 0 ≤ 16 ∧ 2 ≤ 16 ∧ 16 ≤ 16 by omega) ?_ ?_ ?_ g
  · intro x y z h _
    have r := resT h
    refine ⟨?_, ?_, ?_⟩
    · show 16 * ((7 * x - 1) / 8) + 2 = 14 * x + 0
      omega
    · show (7 * x - 1) / 8 % 2 = 1
      omega
    · show 4 < (7 * x - 1) / 8
      omega
  · intro x y z h _
    have r := resT h
    constructor <;> omega
  · rintro x y ⟨a, b, r⟩
    exact ⟨tail a b, tout a b, tail_ne a b, tout_ne a b, r, tout_good a b,
      check_iff.mpr (tail_edge a b)⟩

theorem must_exit_divergentT (below : ∀ z, 0 < z → z < m → OddBlockDescent.HasBound z)
    (bad : ¬ OddBlockDescent.HasBound m) : ¬ WalkT m :=
  fun g => bad (exit_divergent (descentT g) below)

theorem must_exit_cycleT
    (below : ∀ z, 0 < z → z < m → OddBlockDescent.HasBound z → OddBlockDescent.Reaches z 1)
    (b : OddBlockDescent.HasBound m) : ¬ WalkT m :=
  fun g => exit_cycle (descentT g) below b

/-! ## n-836b591ffb: binary runs `1^(s+a) 2^(b+k+h)` -/

/-- `H(x) = r (x + 1) - 1` with `r = A/2^s`. -/
def Hs (A s : ℕ) (hA : 0 < A) : State := ⟨A, A, 2 ^ s, 2 ^ s, hA, by positivity⟩

/-- `J(x) = 2^j r (x - 1) + 1`. -/
def Js (A s j : ℕ) (hA : 0 < A) : State :=
  ⟨2 ^ j * A, 2 ^ s, 2 ^ j * A, 2 ^ s, Nat.mul_pos (by positivity) hA, by positivity⟩

theorem loopH (A s : ℕ) (hA : 0 < A) : Edge (Hs A s hA) (Hs A s hA) [1] [1] := by
  intro q
  simp only [phi, F, Hs, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  field_simp
  ring

theorem loopJ (A s j : ℕ) (hA : 0 < A) : Edge (Js A s j hA) (Js A s j hA) [2] [2] := by
  intro q
  simp only [phi, F, Js, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  field_simp
  ring

/-- The input block `1^(s+a) 2^(b+k+h)`. -/
def binB (s k h a b : ℕ) : List ℕ := List.replicate (s + a) 1 ++ List.replicate (b + k + h) 2

/-- The output block `1^a U 2^b V`. -/
def binO (U V : List ℕ) (a b : ℕ) : List ℕ :=
  List.replicate a 1 ++ U ++ List.replicate b 2 ++ V

/-- A run of `n` ones forces `2^(n+1) ∣ x + 1`. -/
theorem ones_dvd (n : ℕ) {w : List ℕ} (h : RunsWord (List.replicate n 1 ++ w) x y) :
    2 ^ (n + 1) ∣ x + 1 := by
  induction n generalizing x with
  | zero =>
    have := h.start
    simp only [zero_add, pow_one]
    omega
  | succ n ih =>
    have h' : RunsWord (1 :: (List.replicate n 1 ++ w)) x y := h
    obtain ⟨-, hx, t, ht, r⟩ := h'
    obtain ⟨c, hc⟩ := ih r
    have e : 3 * (x + 1) = 2 ^ (n + 1 + 1) * c := by
      rw [pow_succ]
      norm_num at ht
      nlinarith [hc]
    exact Nat.Coprime.dvd_of_dvd_mul_left
      (Nat.Coprime.pow_left (n + 1 + 1) (by norm_num : Nat.Coprime 2 3)) ⟨c, e⟩

def HopB (s k h : ℕ) (x y : ℕ) : Prop := ∃ a b, RunsWord (binB s k h a b) x y

/-- An infinite itinerary cut into blocks `1^(s+a) 2^(b+k+h)`, `a, b` free in each block. -/
def WalkB (s k h m : ℕ) : Prop := ∃ X : ℕ → ℕ, X 0 = m ∧ ∀ i, HopB s k h (X i) (X (i + 1))

theorem binary_descent {A s j k h : ℕ} {U V : List ℕ} (hA : 3 ≤ A) (hlt : A < 2 ^ s)
    (hs : 0 < s) (gU : Good U) (gV : Good V) (nU : U ≠ [])
    (eU : Edge (Hs A s (by omega)) (Js A s j (by omega))
      (List.replicate s 1 ++ List.replicate k 2) U)
    (eV : Edge (Js A s j (by omega)) (Hs A s (by omega)) (List.replicate h 2) V)
    (g : WalkB s k h m) : Descent m := by
  have hA0 : 0 < A := by omega
  have hP : 0 < 2 ^ s := by positivity
  -- the cut value `x + 1 = 2^(s+1) q` and the companion `2 A q - 1`
  have cut : ∀ x y, HopB s k h x y →
      ∃ q, 0 < q ∧ x + 1 = 2 ^ s * (2 * q) ∧ A * ((x + 1) / 2 ^ s) = A * (2 * q) := by
    rintro x y ⟨a, b, r⟩
    have r' : RunsWord (List.replicate s 1 ++ (List.replicate a 1 ++
        List.replicate (b + k + h) 2)) x y := by
      have e : List.replicate s 1 ++ (List.replicate a 1 ++ List.replicate (b + k + h) 2) =
          binB s k h a b := by
        simp only [binB, List.replicate_add, List.append_assoc]
      rw [e]
      exact r
    obtain ⟨q, hq⟩ := ones_dvd s r'
    have hq' : x + 1 = 2 ^ s * (2 * q) := by rw [hq, pow_succ]; ring
    refine ⟨q, ?_, hq', ?_⟩
    · rcases Nat.eq_zero_or_pos q with rfl | p
      · simp at hq'
      · exact p
    · rw [hq', Nat.mul_div_cancel_left _ hP]
  refine one_descent (P := HopB s k h) (K := 2 ^ s) (S := Hs A s hA0)
    (f := fun x => A * ((x + 1) / 2 ^ s) - 1)
    (show A ≤ 2 ^ s ∧ A ≤ 2 ^ s ∧ 2 ^ s ≤ 2 ^ s ∧ 2 ^ s ≤ 2 ^ s by omega) ?_ ?_ ?_ g
  · intro x y z hx _
    obtain ⟨q, q0, hq, hd⟩ := cut x y hx
    have big : 3 ≤ A * q := le_trans hA (Nat.le_mul_of_pos_right A q0)
    have e2 : A * (2 * q) = 2 * (A * q) := by ring
    rw [e2] at hd
    refine ⟨?_, ?_, ?_⟩
    · show 2 ^ s * (A * ((x + 1) / 2 ^ s) - 1) + 2 ^ s = A * x + A
      rw [hd]
      have e1 : 2 * (A * q) - 1 + 1 = 2 * (A * q) := by omega
      calc 2 ^ s * (2 * (A * q) - 1) + 2 ^ s = 2 ^ s * (2 * (A * q) - 1 + 1) := by ring
        _ = 2 ^ s * (2 * (A * q)) := by rw [e1]
        _ = A * (2 ^ s * (2 * q)) := by ring
        _ = A * x + A := by rw [← hq]; ring
    · show (A * ((x + 1) / 2 ^ s) - 1) % 2 = 1
      rw [hd]
      omega
    · show 4 < A * ((x + 1) / 2 ^ s) - 1
      rw [hd]
      omega
  · intro x y z hx _
    obtain ⟨q, q0, hq, hd⟩ := cut x y hx
    have big : 3 ≤ A * q := le_trans hA (Nat.le_mul_of_pos_right A q0)
    have lt : A * q < 2 ^ s * q := Nat.mul_lt_mul_of_pos_right hlt q0
    show 0 < A * ((x + 1) / 2 ^ s) - 1 ∧ A * ((x + 1) / 2 ^ s) - 1 < x
    rw [hd]
    have e2 : A * (2 * q) = 2 * (A * q) := by ring
    have e3 : 2 ^ s * (2 * q) = 2 * (2 ^ s * q) := by ring
    rw [e2]
    rw [e3] at hq
    omega
  · rintro x y ⟨a, b, r⟩
    have ch := (((loop (loopH A s hA0) a).trans eU).trans (loop (loopJ A s j hA0) b)).trans eV
    have ein : List.replicate a 1 ++ (List.replicate s 1 ++ List.replicate k 2) ++
        List.replicate b 2 ++ List.replicate h 2 = binB s k h a b := by
      rw [binB, Nat.add_comm s a, show b + k + h = k + b + h by omega]
      simp only [List.replicate_add, List.append_assoc]
    refine ⟨binB s k h a b, binO U V a b, ?_, ?_, r, ?_, check_iff.mpr (recast ch ein rfl)⟩
    · intro e
      have l := congrArg List.length e
      simp only [binB, List.length_append, List.length_replicate, List.length_nil] at l
      omega
    · simp [binO, nU]
    · rw [binO]
      exact good_append (good_append (good_append (good_rep a) gU)
        (fun e he => by rw [List.eq_of_mem_replicate he]; exact two_pos)) gV

/-! ### The two parameter choices of n-836b591ffb -/

/-- `U` for `(s, k, h, A, j) = (14, 32, 6, 9471, 3)`. -/
def U14 : List ℕ := [3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 1, 2, 3, 1, 1, 2,
  1, 2, 1, 1, 1, 1, 1, 3, 1, 1, 1, 4, 2, 2, 4, 3, 1, 1, 5, 4]
def V14 : List ℕ := [4, 1, 1, 1, 3, 5]
/-- `U` for `(s, k, h, A, j) = (10, 39, 5, 739, 1)`; its first letter is `10`. -/
def U10 : List ℕ := [10, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 2, 1, 1, 2, 1, 1, 1, 2, 3,
  1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 3, 1, 1, 1, 4, 2, 2, 4, 3, 1, 1, 5, 4]
def V10 : List ℕ := [3, 1, 1, 2, 4]

theorem eU14 : Edge (Hs 9471 14 (by omega)) (Js 9471 14 3 (by omega))
    (List.replicate 14 1 ++ List.replicate 32 2) U14 := by
  intro q
  rw [show List.replicate 14 1 ++ List.replicate 32 2 = [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2] from rfl]
  simp only [phi, F, Hs, Js, U14, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eV14 : Edge (Js 9471 14 3 (by omega)) (Hs 9471 14 (by omega)) (List.replicate 6 2)
    V14 := by
  intro q
  rw [show List.replicate 6 2 = [2, 2, 2, 2, 2, 2] from rfl]
  simp only [phi, F, Hs, Js, V14, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eU10 : Edge (Hs 739 10 (by omega)) (Js 739 10 1 (by omega))
    (List.replicate 10 1 ++ List.replicate 39 2) U10 := by
  intro q
  rw [show List.replicate 10 1 ++ List.replicate 39 2 = [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2] from rfl]
  simp only [phi, F, Hs, Js, U10, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eV10 : Edge (Js 739 10 1 (by omega)) (Hs 739 10 (by omega)) (List.replicate 5 2)
    V10 := by
  intro q
  rw [show List.replicate 5 2 = [2, 2, 2, 2, 2] from rfl]
  simp only [phi, F, Hs, Js, V10, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

/-- Run lengths at least `14` and `38`. -/
theorem descent14 (g : WalkB 14 32 6 m) : Descent m :=
  binary_descent (A := 9471) (j := 3) (U := U14) (V := V14) (by omega) (by norm_num) (by omega)
    (good_of_list _ (by decide)) (good_of_list _ (by decide)) (by simp [U14]) eU14 eV14 g

/-- Run lengths at least `10` and `44`. -/
theorem descent10 (g : WalkB 10 39 5 m) : Descent m :=
  binary_descent (A := 739) (j := 1) (U := U10) (V := V10) (by omega) (by norm_num) (by omega)
    (good_of_list _ (by decide)) (good_of_list _ (by decide)) (by simp [U10]) eU10 eV10 g

theorem must_exit_divergent14 (below : ∀ z, 0 < z → z < m → OddBlockDescent.HasBound z)
    (bad : ¬ OddBlockDescent.HasBound m) : ¬ WalkB 14 32 6 m :=
  fun g => bad (exit_divergent (descent14 g) below)

theorem must_exit_cycle14
    (below : ∀ z, 0 < z → z < m → OddBlockDescent.HasBound z → OddBlockDescent.Reaches z 1)
    (b : OddBlockDescent.HasBound m) : ¬ WalkB 14 32 6 m :=
  fun g => exit_cycle (descent14 g) below b

theorem must_exit_divergent10 (below : ∀ z, 0 < z → z < m → OddBlockDescent.HasBound z)
    (bad : ¬ OddBlockDescent.HasBound m) : ¬ WalkB 10 39 5 m :=
  fun g => bad (exit_divergent (descent10 g) below)

theorem must_exit_cycle10
    (below : ∀ z, 0 < z → z < m → OddBlockDescent.HasBound z → OddBlockDescent.Reaches z 1)
    (b : OddBlockDescent.HasBound m) : ¬ WalkB 10 39 5 m :=
  fun g => exit_cycle (descent10 g) below b

#print axioms two_descent
#print axioms one_descent
#print axioms descentI
#print axioms descentII
#print axioms descentT
#print axioms binary_descent
#print axioms descent14
#print axioms descent10
#print axioms must_exit_divergentI
#print axioms must_exit_cycleI
#print axioms must_exit_divergentII
#print axioms must_exit_cycleII
#print axioms must_exit_divergentT
#print axioms must_exit_cycleT
#print axioms must_exit_divergent14
#print axioms must_exit_cycle14
#print axioms must_exit_divergent10
#print axioms must_exit_cycle10

end CollatzConjecture.OddRunCompanions
