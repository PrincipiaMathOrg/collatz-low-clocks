import Mathlib

namespace CollatzConjecture.SublinearPhiGainDichotomy

/-- The proposed size rank plus a rational perturbation. -/
def V (phi : ℕ → ℚ) (n : ℕ) : ℚ := (n : ℚ) + phi n

theorem gain_iff (phi : ℕ → ℚ) (B c : ℕ) :
    V phi c < V phi B ↔ (c : ℚ) - B < phi B - phi c := by
  unfold V
  constructor <;> intro h <;> linarith

theorem gain_secant {phi : ℕ → ℚ} {B c : ℕ} (h : B < c) :
    V phi c < V phi B ↔ (phi c - phi B) / ((c : ℚ) - B) < -1 := by
  have positive : 0 < (c : ℚ) - B := sub_pos.mpr (by exact_mod_cast h)
  rw [gain_iff, div_lt_iff₀ positive]
  constructor <;> intro h <;> linarith

theorem strictMono_of_secant {phi : ℕ → ℚ}
    (h : ∀ B c : ℕ, B < c → -((c : ℚ) - B) < phi c - phi B) :
    StrictMono (V phi) := by
  intro B c lt
  have ordered := h B c lt
  unfold V
  linarith

theorem strictMono_of_lipschitz {phi : ℕ → ℚ} {L : ℚ} (small : L < 1)
    (h : ∀ B c : ℕ, |phi c - phi B| ≤ L * |(c : ℚ) - B|) :
    StrictMono (V phi) := by
  apply strictMono_of_secant
  intro B c lt
  have positive : 0 < (c : ℚ) - B := sub_pos.mpr (by exact_mod_cast lt)
  have bounded := h B c
  rw [abs_of_pos positive] at bounded
  have lower := (abs_le.mp bounded).1
  have strict := mul_lt_mul_of_pos_right small positive
  linarith

theorem no_gain_of_monotone {phi : ℕ → ℚ} (mono : Monotone (V phi))
    {B c : ℕ} (order : B ≤ c) : ¬V phi c < V phi B := not_lt_of_ge (mono order)

/-- A gaining pair reverses the previously allowed size comparison. -/
theorem gain_anti_replay {phi : ℕ → ℚ} {B c : ℕ} (order : B < c)
    (gain : V phi c < V phi B) : B < c ∧ ¬V phi B < V phi c :=
  ⟨order, not_lt_of_ge gain.le⟩

theorem no_gain_of_unit_size_replay {phi : ℕ → ℚ}
    (replay : ∀ B c : ℕ, B % 9 = 1 → c % 9 = 1 → B < c → V phi B < V phi c)
    {B c : ℕ} (bu : B % 9 = 1) (cu : c % 9 = 1) (order : B ≤ c) :
    ¬ V phi c < V phi B := by
  intro gain
  rcases lt_or_eq_of_le order with lt | eq
  · exact (gain_anti_replay lt gain).2 (replay B c bu cu lt)
  · subst c
    exact (lt_irrefl _) gain

abbrev SRow (x : ℕ) : Prop := x % 144 = 10
abbrev H (x : ℕ) : Prop := x % 576 = 82

def old (x : ℕ) : ℕ := if SRow x then x else 1769481 * x

def phiH (x : ℕ) : ℤ := if H x then -(Nat.sqrt x : ℤ) else 0

def VH (x : ℕ) : ℤ := (x : ℤ) + phiH x

theorem S_residues (x : ℕ) : SRow x ↔ x % 576 ∈ [10,154,298,442] := by
  simp only [SRow, List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem H_disjoint_S {x : ℕ} (hx : H x) : ¬SRow x := by dsimp only [H,SRow] at *; omega

theorem H_positive_unit {x : ℕ} (hx : H x) : 0 < x ∧ x % 9 = 1 := by
  dsimp only [H] at hx
  omega

theorem old_ge_size (x : ℕ) : x ≤ old x := by
  unfold old
  split_ifs <;> omega

private theorem S_no_discount {x : ℕ} (sx : SRow x) : VH x = x := by
  have nh : ¬H x := fun h => H_disjoint_S h sx
  simp [VH, phiH, nh]

theorem discount_le_size (x : ℕ) : VH x ≤ (x : ℤ) := by
  unfold VH phiH
  split_ifs <;> omega

theorem class_discount_sublinear (m x : ℕ) (large : m * m ≤ x) :
    (m : ℤ) * |phiH x| ≤ (x : ℤ) := by
  have lower : m ≤ Nat.sqrt x := Nat.le_sqrt.mpr large
  have bound : m * Nat.sqrt x ≤ x :=
    (Nat.mul_le_mul_right (Nat.sqrt x) lower).trans (Nat.sqrt_le x)
  unfold phiH
  split_ifs
  · rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ (Nat.sqrt x : ℤ))]
    exact_mod_cast bound
  · simp only [abs_zero, mul_zero, Int.natCast_nonneg]

theorem discount_below_size {B c : ℕ} (row : SRow B) (smaller : c < B) : VH c < VH B := by
  rw [S_no_discount row]
  exact (discount_le_size c).trans_lt (by exact_mod_cast smaller)

/-- Every strict old purchase at an SRow buyer still fits after the class discount. -/
theorem replay_for_S {B c : ℕ} (sb : SRow B) (afford : old c < old B) : VH c < VH B := by
  have buyer : old B = B := by simp [old, sb]
  rw [buyer] at afford
  have comparison : c < B := (old_ge_size c).trans_lt afford
  exact discount_below_size sb comparison

theorem discount_gain_iff {B c : ℕ} (sb : SRow B) (hc : H c) (order : B ≤ c) :
    VH c < VH B ↔ c - B < Nat.sqrt c := by
  rw [VH, phiH, ite_eq_left hc, S_no_discount sb]
  rw [←Int.ofNat_lt, Int.natCast_sub order]
  omega

def exampleBuyer : ℕ := 3892313962
def exampleHelper : ℕ := 3892314322

theorem exact_example : SRow exampleBuyer ∧ H exampleHelper ∧
    exampleHelper - exampleBuyer = 360 ∧ Nat.sqrt exampleHelper = 62388 ∧
    VH exampleHelper = (exampleBuyer : ℤ) - 62028 ∧
    VH (exampleHelper - 9) - VH exampleHelper = 62379 ∧
    (exampleHelper - 9) % 9 = 1 ∧ old exampleBuyer < old exampleHelper := by
  decide +kernel

/-- The new window contains whole examples with arbitrarily large size excess. -/
theorem unbounded_gain (N : ℕ) : ∃ B c : ℕ, 0 < B ∧ SRow B ∧ H c ∧
    N < c - B ∧ VH c < VH B ∧ ¬old c < old B := by
  let g := 72 + 144 * N
  let c := 82 + 576 * g^2
  let B := c - g
  have gpos : 0 < g := by dsimp only [g]; omega
  have square : (g+1)^2 ≤ c := calc
    _ ≤ (2*g)^2 := Nat.pow_le_pow_left (by omega) 2
    _ = 4*g^2 := by ring
    _ ≤ 576*g^2 := Nat.mul_le_mul_right _ (by decide)
    _ ≤ c := Nat.le_add_left _ _
  have grow : g + 1 ≤ Nat.sqrt c := Nat.le_sqrt'.mpr square
  have gc : g + 1 ≤ c := grow.trans (Nat.sqrt_le_self c)
  have Bg : B + g = c := Nat.sub_add_cancel (by omega)
  have Bpos : 0 < B := by omega
  have hc : H c := by dsimp only [H,c]; omega
  have sb : SRow B := by dsimp only [SRow,B,c]; dsimp only [g] at gc; dsimp only [c,g] at Bg; omega
  have gap : c - B = g := by omega
  have gain := (discount_gain_iff sb hc (by omega)).mpr (by rw [gap]; omega)
  have price : old B ≤ old c := calc
    _ = B := by simp [old,sb]
    _ ≤ c := by omega
    _ ≤ _ := old_ge_size c
  exact ⟨B,c,Bpos,sb,hc,by rw [gap]; dsimp only [g]; omega,gain,not_lt_of_ge price⟩

/-- Comparison obligations for a fixed label Q and an integer-valued rank. -/
def Below (W : ℕ → ℤ) (Q : ℕ → Prop) (B : ℕ) : Prop :=
  ∀ c, 0 < c → c % 9 = 1 → W c < W B → Q c

def oldV (n : ℕ) : ℤ := old n

def AddedBelow (Q : ℕ → Prop) (B : ℕ) : Prop :=
  ∀ c, 0 < c → c % 9 = 1 → VH c < VH B → old B ≤ old c → Q c

theorem belowVH_needs_QH {Q : ℕ → Prop} {B c : ℕ} (hc : H c)
    (gain : VH c < VH B) (below : Below VH Q B) : Q c := by
  obtain ⟨positive,unit⟩ := H_positive_unit hc
  exact below c positive unit gain

theorem below_discount_iff {Q : ℕ → Prop} {B : ℕ} (sb : SRow B) :
    Below VH Q B ↔ Below oldV Q B ∧ AddedBelow Q B := by
  constructor
  · intro below
    refine ⟨?_,fun c p u gain _ => below c p u gain⟩
    intro c positive unit oldAfford
    change (old c : ℤ) < (old B : ℤ) at oldAfford
    exact below c positive unit (replay_for_S sb (by exact_mod_cast oldAfford))
  · rintro ⟨below,added⟩ c positive unit gain
    by_cases h : old c < old B
    · apply below c positive unit
      change (old c : ℤ) < (old B : ℤ)
      exact_mod_cast h
    · exact added c positive unit gain (Nat.le_of_not_gt h)

/-- The new Below obligations cannot be obtained from the old ones by abstract implication. -/
theorem old_below_not_new_for_some_label :
    ∃ Q : ℕ → Prop, Below oldV Q exampleBuyer ∧ ¬Below VH Q exampleBuyer := by
  refine ⟨fun n => n≠exampleHelper,?_,?_⟩
  · intro c _ _ fits eq
    subst c
    exact (by decide +kernel : ¬oldV exampleHelper<oldV exampleBuyer) fits
  · intro below
    have helper := belowVH_needs_QH (Q:=fun n => n≠exampleHelper)
      (B:=exampleBuyer) (c:=exampleHelper) (by decide +kernel) (by decide +kernel) below
    exact helper rfl

/-- The abstract form of the one-family catalogue's explicit callback hypothesis. -/
def StepOnS (W : ℕ → ℤ) (Q : ℕ → Prop) : Prop :=
  ∀ B, 0 < B → SRow B → Below W Q B → Q B

theorem stepOnS_of_catalogue {Q : ℕ → Prop} (catalogue : StepOnS VH Q)
    (extra : ∀ B, 0 < B → SRow B → Below oldV Q B → AddedBelow Q B) : StepOnS oldV Q := by
  intro B positive sb below
  exact catalogue B positive sb ((below_discount_iff sb).2 ⟨below, extra B positive sb below⟩)

#print axioms gain_iff
#print axioms gain_secant
#print axioms strictMono_of_secant
#print axioms strictMono_of_lipschitz
#print axioms no_gain_of_monotone
#print axioms gain_anti_replay
#print axioms no_gain_of_unit_size_replay
#print axioms S_residues
#print axioms discount_below_size
#print axioms replay_for_S
#print axioms class_discount_sublinear
#print axioms exact_example
#print axioms unbounded_gain
#print axioms belowVH_needs_QH
#print axioms below_discount_iff
#print axioms old_below_not_new_for_some_label
#print axioms stepOnS_of_catalogue
end CollatzConjecture.SublinearPhiGainDichotomy
