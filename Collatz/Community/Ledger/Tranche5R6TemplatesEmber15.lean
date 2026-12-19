import Mathlib

namespace CollatzConjecture.Tranche5R6TemplatesEmber15

/-! Tranche-5 R6 templates (note n-4d118b5f2d): symbolic affine composition
`y -> 1 + 729y`, validity invariance under `y -> y + 186624`, for the four
added templates (gains 132/1072/924/340, period exponents [1,5],[5,2],[3,2],[7,1]).
Ops: D(x)=2x, H(x)=x/2 (even x), O(x)=(3x+1)/2 (odd x), Oi(x)=(2x-1)/3 (x = 2 mod 3),
Rj(x)=1+3^j x (3∤x), Rij(x)=(x-1)/3^j (x = 1 mod 3^j). Simulation over ℚ with
validity = side conditions (integrality included) at conditional steps. -/

inductive Op where
  | D | H | O | Oi | R (j : ℕ) | Ri (j : ℕ)
deriving DecidableEq

/-- One op as an affine map: `applyQ op x = opA op * x + opB op 0` (see `applyQ`). -/
def applyQ : Op → ℚ → ℚ
  | Op.D, x => 2 * x
  | Op.H, x => x / 2
  | Op.O, x => (3 * x + 1) / 2
  | Op.Oi, x => (2 * x - 1) / 3
  | Op.R j, x => 1 + 3 ^ j * x
  | Op.Ri j, x => (x - 1) / 3 ^ j

/-- Slope of `applyQ op`. -/
def opA : Op → ℚ
  | Op.D => 2
  | Op.H => 1 / 2
  | Op.O => 3 / 2
  | Op.Oi => 2 / 3
  | Op.R j => 3 ^ j
  | Op.Ri j => 1 / 3 ^ j

/-- Constant term update: if `x = a*y + b` then `applyQ op x = (opA op * a)*y + opB op b`. -/
def opB : Op → ℚ → ℚ
  | Op.D, b => 2 * b
  | Op.H, b => b / 2
  | Op.O, b => (3 * b + 1) / 2
  | Op.Oi, b => (2 * b - 1) / 3
  | Op.R j, b => 1 + 3 ^ j * b
  | Op.Ri j, b => (b - 1) / 3 ^ j

theorem applyQ_affine (op : Op) (a b y : ℚ) :
    applyQ op (a * y + b) = (opA op * a) * y + opB op b := by
  cases op <;> simp [applyQ, opA, opB] <;> ring

/-- Composition of a word, evaluated head-first. -/
def evalQ : List Op → ℚ → ℚ
  | [], y => y
  | op :: rest, y => evalQ rest (applyQ op y)

/-- Accumulated slope after a word, starting from slope `a`. -/
def affA : List Op → ℚ → ℚ
  | [], a => a
  | op :: rest, a => affA rest (opA op * a)

/-- Accumulated constant after a word, starting from `(a, b)`. -/
def affB : List Op → ℚ → ℚ → ℚ
  | [], _, b => b
  | op :: rest, a, b => affB rest (opA op * a) (opB op b)

theorem evalQ_affine : ∀ (w : List Op) (a b y : ℚ),
    evalQ w (a * y + b) = affA w a * y + affB w a b
  | [], _, _, _ => by simp [evalQ, affA, affB]
  | op :: rest, a, b, y => by
      simp only [evalQ, affA, affB]
      rw [applyQ_affine]
      exact evalQ_affine rest (opA op * a) (opB op b) y

/-- Side condition of an op at value `v` (integrality bundled in). -/
def CondHolds : Op → ℚ → Prop
  | Op.D, _ => True
  | Op.H, v => ∃ k : ℤ, v = k ∧ k % 2 = 0
  | Op.O, v => ∃ k : ℤ, v = k ∧ k % 2 = 1
  | Op.Oi, v => ∃ k : ℤ, v = k ∧ k % 3 = 2
  | Op.R _, v => ∃ k : ℤ, v = k ∧ k % 3 ≠ 0
  | Op.Ri j, v => ∃ k : ℤ, v = k ∧ k % (3 ^ j : ℤ) = 1

/-- Validity of a word at successive values. -/
def ValidQ : List Op → ℚ → Prop
  | [], _ => True
  | op :: rest, v => CondHolds op v ∧ ValidQ rest (applyQ op v)

/-- Validity relative to an affine parametrization `v = a*y + b`. -/
def ValidAff : List Op → ℚ → ℚ → ℚ → Prop
  | [], _, _, _ => True
  | op :: rest, a, b, y =>
      CondHolds op (a * y + b) ∧ ValidAff rest (opA op * a) (opB op b) y

theorem ValidQ_iff_ValidAff : ∀ (w : List Op) (a b y : ℚ),
    ValidQ w (a * y + b) ↔ ValidAff w a b y
  | [], _, _, _ => by simp [ValidQ, ValidAff]
  | op :: rest, a, b, y => by
      simp only [ValidQ, ValidAff]
      rw [applyQ_affine]
      exact and_congr_right fun _ => ValidQ_iff_ValidAff rest (opA op * a) (opB op b) y

/-- Modulus of the side condition of an op (`1` for unconditional `D`). -/
def opMod : Op → ℤ
  | Op.D => 1
  | Op.H => 2
  | Op.O => 2
  | Op.Oi => 3
  | Op.R _ => 3
  | Op.Ri j => 3 ^ j

/-- Period-invariance check for one step at accumulated slope `a`, period `186624`. -/
def stepOK (op : Op) (a : ℚ) : Bool :=
  match op with
  | Op.D => true
  | _ => (a * 186624).den == 1 && (a * 186624).num % (opMod op) == 0

/-- Period-invariance check for a whole word at accumulated `(a, b)`. -/
def invOK : List Op → ℚ → ℚ → Bool
  | [], _, _ => true
  | op :: rest, a, b => stepOK op a && invOK rest (opA op * a) (opB op b)

theorem condHolds_add_period {op : Op} {a b : ℚ} {y : ℤ}
    (hstep : stepOK op a = true) :
    CondHolds op (a * ((y + 186624 : ℤ) : ℚ) + b) ↔ CondHolds op (a * (y : ℚ) + b) := by
  cases op with
  | D => simp [CondHolds]
  | H =>
      have hstep' : (a * 186624).den = 1 ∧ (a * 186624).num % 2 = 0 := by
        simpa [stepOK, opMod] using hstep
      obtain ⟨hden, hmod⟩ := hstep'
      have ht : a * 186624 = ((a * 186624).num : ℚ) := by
        have h := Rat.num_div_den (a * 186624)
        rw [hden] at h
        simpa using h.symm
      simp only [CondHolds]
      constructor
      · rintro ⟨k, hk, hkm⟩
        refine ⟨k - (a * 186624).num, ?_, by omega⟩
        push_cast at hk ⊢
        linarith [hk, ht]
      · rintro ⟨k, hk, hkm⟩
        refine ⟨k + (a * 186624).num, ?_, by omega⟩
        push_cast at hk ⊢
        linarith [hk, ht]
  | O =>
      have hstep' : (a * 186624).den = 1 ∧ (a * 186624).num % 2 = 0 := by
        simpa [stepOK, opMod] using hstep
      obtain ⟨hden, hmod⟩ := hstep'
      have ht : a * 186624 = ((a * 186624).num : ℚ) := by
        have h := Rat.num_div_den (a * 186624)
        rw [hden] at h
        simpa using h.symm
      simp only [CondHolds]
      constructor
      · rintro ⟨k, hk, hkm⟩
        refine ⟨k - (a * 186624).num, ?_, by omega⟩
        push_cast at hk ⊢
        linarith [hk, ht]
      · rintro ⟨k, hk, hkm⟩
        refine ⟨k + (a * 186624).num, ?_, by omega⟩
        push_cast at hk ⊢
        linarith [hk, ht]
  | Oi =>
      have hstep' : (a * 186624).den = 1 ∧ (a * 186624).num % 3 = 0 := by
        simpa [stepOK, opMod] using hstep
      obtain ⟨hden, hmod⟩ := hstep'
      have ht : a * 186624 = ((a * 186624).num : ℚ) := by
        have h := Rat.num_div_den (a * 186624)
        rw [hden] at h
        simpa using h.symm
      simp only [CondHolds]
      constructor
      · rintro ⟨k, hk, hkm⟩
        refine ⟨k - (a * 186624).num, ?_, by omega⟩
        push_cast at hk ⊢
        linarith [hk, ht]
      · rintro ⟨k, hk, hkm⟩
        refine ⟨k + (a * 186624).num, ?_, by omega⟩
        push_cast at hk ⊢
        linarith [hk, ht]
  | R j =>
      have hstep' : (a * 186624).den = 1 ∧ (a * 186624).num % 3 = 0 := by
        simpa [stepOK, opMod] using hstep
      obtain ⟨hden, hmod⟩ := hstep'
      have ht : a * 186624 = ((a * 186624).num : ℚ) := by
        have h := Rat.num_div_den (a * 186624)
        rw [hden] at h
        simpa using h.symm
      simp only [CondHolds]
      constructor
      · rintro ⟨k, hk, hkm⟩
        refine ⟨k - (a * 186624).num, ?_, by omega⟩
        push_cast at hk ⊢
        linarith [hk, ht]
      · rintro ⟨k, hk, hkm⟩
        refine ⟨k + (a * 186624).num, ?_, by omega⟩
        push_cast at hk ⊢
        linarith [hk, ht]
  | Ri j =>
      have hstep' : (a * 186624).den = 1 ∧ (a * 186624).num % (3 ^ j : ℤ) = 0 := by
        simpa [stepOK, opMod] using hstep
      obtain ⟨hden, hmod⟩ := hstep'
      have ht : a * 186624 = ((a * 186624).num : ℚ) := by
        have h := Rat.num_div_den (a * 186624)
        rw [hden] at h
        simpa using h.symm
      simp only [CondHolds]
      constructor
      · rintro ⟨k, hk, hkm⟩
        refine ⟨k - (a * 186624).num, ?_, ?_⟩
        · push_cast at hk ⊢
          linarith [hk, ht]
        · rw [Int.sub_emod, hkm, hmod]
          have hmpos : (0 : ℤ) < 3 ^ j := by positivity
          have hlt : (1 : ℤ) < 3 ^ j := by
            have h := Int.emod_lt_of_pos k hmpos
            rw [hkm] at h
            exact h
          simpa using Int.emod_eq_of_lt (show (0 : ℤ) ≤ 1 by norm_num) hlt
      · rintro ⟨k, hk, hkm⟩
        refine ⟨k + (a * 186624).num, ?_, ?_⟩
        · push_cast at hk ⊢
          linarith [hk, ht]
        · rw [Int.add_emod, hkm, hmod]
          have hmpos : (0 : ℤ) < 3 ^ j := by positivity
          have hlt : (1 : ℤ) < 3 ^ j := by
            have h := Int.emod_lt_of_pos k hmpos
            rw [hkm] at h
            exact h
          simpa using Int.emod_eq_of_lt (show (0 : ℤ) ≤ 1 by norm_num) hlt

theorem ValidAff_add_period : ∀ (w : List Op) (a b : ℚ) (y : ℤ),
    invOK w a b = true →
    (ValidAff w a b (((y + 186624 : ℤ)) : ℚ) ↔ ValidAff w a b (y : ℚ))
  | [], _, _, _, _ => by simp [ValidAff]
  | op :: rest, a, b, y, h => by
      simp only [invOK, Bool.and_eq_true] at h
      obtain ⟨hstep, hrest⟩ := h
      simp only [ValidAff]
      exact and_congr (condHolds_add_period hstep)
        (ValidAff_add_period rest (opA op * a) (opB op b) y hrest)

theorem ValidQ_add_period (w : List Op) (y : ℤ) (h : invOK w 1 0 = true) :
    ValidQ w (((y + 186624 : ℤ)) : ℚ) ↔ ValidQ w (y : ℚ) := by
  have h1 : (1 : ℚ) * (((y + 186624 : ℤ)) : ℚ) + 0 = (((y + 186624 : ℤ)) : ℚ) := by ring
  have h2 : (1 : ℚ) * (y : ℚ) + 0 = (y : ℚ) := by ring
  rw [← h1, ← h2]
  simp only [ValidQ_iff_ValidAff]
  exact ValidAff_add_period w 1 0 y h


/-- Tranche-5 template T132 (word over ops). -/
def wordT132 : List Op := [Op.D, Op.R 8, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.R 8, Op.H, Op.O, Op.O, Op.H, Op.H, Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.H, Op.O, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.H, Op.Oi]

theorem T132_affine (y : ℚ) : evalQ wordT132 y = 729 * y + 1 := by
  have h := evalQ_affine wordT132 1 0 y
  simp only [one_mul, add_zero] at h
  rw [h]
  norm_num [affA, affB, wordT132, opA, opB]

theorem T132_invOK : invOK wordT132 1 0 = true := by
  norm_num [invOK, stepOK, wordT132, opA, opMod]

theorem T132_valid_period (y : ℤ) :
    ValidQ wordT132 (((y + 186624 : ℤ)) : ℚ) ↔ ValidQ wordT132 (y : ℚ) :=
  ValidQ_add_period wordT132 y T132_invOK

/-- Tranche-5 template T1072 (word over ops). -/
def wordT1072 : List Op := [Op.H, Op.R 8, Op.H, Op.H, Op.O, Op.O, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 8, Op.O, Op.O, Op.H, Op.R 7, Op.H, Op.H, Op.O, Op.O, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi]

theorem T1072_affine (y : ℚ) : evalQ wordT1072 y = 729 * y + 1 := by
  have h := evalQ_affine wordT1072 1 0 y
  simp only [one_mul, add_zero] at h
  rw [h]
  norm_num [affA, affB, wordT1072, opA, opB]

theorem T1072_invOK : invOK wordT1072 1 0 = true := by
  norm_num [invOK, stepOK, wordT1072, opA, opMod]

theorem T1072_valid_period (y : ℤ) :
    ValidQ wordT1072 (((y + 186624 : ℤ)) : ℚ) ↔ ValidQ wordT1072 (y : ℚ) :=
  ValidQ_add_period wordT1072 y T1072_invOK

/-- Tranche-5 template T924 (word over ops). -/
def wordT924 : List Op := [Op.R 7, Op.D, Op.D, Op.D, Op.Oi, Op.R 7, Op.H, Op.H, Op.H, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.D]

theorem T924_affine (y : ℚ) : evalQ wordT924 y = 729 * y + 1 := by
  have h := evalQ_affine wordT924 1 0 y
  simp only [one_mul, add_zero] at h
  rw [h]
  norm_num [affA, affB, wordT924, opA, opB]

theorem T924_invOK : invOK wordT924 1 0 = true := by
  norm_num [invOK, stepOK, wordT924, opA, opMod]

theorem T924_valid_period (y : ℤ) :
    ValidQ wordT924 (((y + 186624 : ℤ)) : ℚ) ↔ ValidQ wordT924 (y : ℚ) :=
  ValidQ_add_period wordT924 y T924_invOK

/-- Tranche-5 template T340 (word over ops). -/
def wordT340 : List Op := [Op.R 8, Op.O, Op.O, Op.H, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H]

theorem T340_affine (y : ℚ) : evalQ wordT340 y = 729 * y + 1 := by
  have h := evalQ_affine wordT340 1 0 y
  simp only [one_mul, add_zero] at h
  rw [h]
  norm_num [affA, affB, wordT340, opA, opB]

theorem T340_invOK : invOK wordT340 1 0 = true := by
  norm_num [invOK, stepOK, wordT340, opA, opMod]

theorem T340_valid_period (y : ℤ) :
    ValidQ wordT340 (((y + 186624 : ℤ)) : ℚ) ↔ ValidQ wordT340 (y : ℚ) :=
  ValidQ_add_period wordT340 y T340_invOK

end CollatzConjecture.Tranche5R6TemplatesEmber15
