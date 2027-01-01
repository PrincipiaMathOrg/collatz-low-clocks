import Mathlib
namespace CollatzConjecture.Tranche66R6Cover
/-! Tranche-66 R6 cover (n-0cbde7a490): 213 templates y->1+729y, missing
16668/3981312 mod L=5971968, mod36 {2:2372,11:3204,14:5382,25:728,26:4298,34:684}.
Partial s=7 Return cover only; full cover, Period 7, callbacks, ChartAsk open. -/
inductive Op where
  | D | H | O | Oi | R (j : Nat) | Ri (j : Nat)
deriving DecidableEq
def applyQ : Op → ℚ → ℚ
  | Op.D, x => 2 * x
  | Op.H, x => x / 2
  | Op.O, x => (3 * x + 1) / 2
  | Op.Oi, x => (2 * x - 1) / 3
  | Op.R j, x => 1 + 3 ^ j * x
  | Op.Ri j, x => (x - 1) / 3 ^ j
def opA : Op → ℚ
  | Op.D => 2
  | Op.H => 1 / 2
  | Op.O => 3 / 2
  | Op.Oi => 2 / 3
  | Op.R j => 3 ^ j
  | Op.Ri j => 1 / 3 ^ j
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
def evalQ : List Op → ℚ → ℚ
  | [], y => y
  | op :: rest, y => evalQ rest (applyQ op y)
def affA : List Op → ℚ → ℚ
  | [], a => a
  | op :: rest, a => affA rest (opA op * a)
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
def CondHolds : Op → ℚ → Prop
  | Op.D, _ => True
  | Op.H, v => ∃ k : ℤ, v = k ∧ k % 2 = 0
  | Op.O, v => ∃ k : ℤ, v = k ∧ k % 2 = 1
  | Op.Oi, v => ∃ k : ℤ, v = k ∧ k % 3 = 2
  | Op.R _, v => ∃ k : ℤ, v = k ∧ k % 3 ≠ 0
  | Op.Ri j, v => ∃ k : ℤ, v = k ∧
      (k % (3 ^ (j + 1) : ℤ) = 1 + 3 ^ j ∨ k % (3 ^ (j + 1) : ℤ) = 1 + 2 * 3 ^ j)
def ValidQ : List Op → ℚ → Prop
  | [], _ => True
  | op :: rest, v => CondHolds op v ∧ ValidQ rest (applyQ op v)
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
def opMod : Op → ℤ
  | Op.D => 1
  | Op.H => 2
  | Op.O => 2
  | Op.Oi => 3
  | Op.R _ => 3
  | Op.Ri j => 3 ^ (j + 1)
def stepOK (P : ℤ) (op : Op) (a : ℚ) : Bool :=
  match op with
  | Op.D => true
  | _ => (a * P).den == 1 && (a * P).num % (opMod op) == 0
def invOK (P : ℤ) : List Op → ℚ → ℚ → Bool
  | [], _, _ => true
  | op :: rest, a, b => stepOK P op a && invOK P rest (opA op * a) (opB op b)
theorem condHolds_add_period {P : ℤ} {op : Op} {a b : ℚ} {y : ℤ}
    (hstep : stepOK P op a = true) :
    CondHolds op (a * ((y + P : ℤ) : ℚ) + b) ↔ CondHolds op (a * (y : ℚ) + b) := by
  have key : ∀ m : ℤ, op ≠ Op.D → opMod op = m → m ≠ 0 →
      (a * P).den = 1 ∧ (a * P).num % m = 0 := by
    intro m hop hm _
    cases op <;> simp_all [stepOK, opMod]
  have ht_of : ∀ m : ℤ, op ≠ Op.D → opMod op = m → m ≠ 0 →
      a * P = ((a * P).num : ℚ) := by
    intro m hop hm hne
    have hden := (key m hop hm hne).1
    have h := Rat.num_div_den (a * P)
    rw [hden] at h
    simpa using h.symm
  cases op with
  | D => simp [CondHolds]
  | H =>
      have hmod := (key 2 (by simp) rfl (by norm_num)).2
      have ht := ht_of 2 (by simp) rfl (by norm_num)
      simp only [CondHolds]
      constructor
      · rintro ⟨k, hk, hkm⟩
        refine ⟨k - (a * P).num, ?_, by omega⟩
        push_cast at hk ⊢; linarith [hk, ht]
      · rintro ⟨k, hk, hkm⟩
        refine ⟨k + (a * P).num, ?_, by omega⟩
        push_cast at hk ⊢; linarith [hk, ht]
  | O =>
      have hmod := (key 2 (by simp) rfl (by norm_num)).2
      have ht := ht_of 2 (by simp) rfl (by norm_num)
      simp only [CondHolds]
      constructor
      · rintro ⟨k, hk, hkm⟩
        refine ⟨k - (a * P).num, ?_, by omega⟩
        push_cast at hk ⊢; linarith [hk, ht]
      · rintro ⟨k, hk, hkm⟩
        refine ⟨k + (a * P).num, ?_, by omega⟩
        push_cast at hk ⊢; linarith [hk, ht]
  | Oi =>
      have hmod := (key 3 (by simp) rfl (by norm_num)).2
      have ht := ht_of 3 (by simp) rfl (by norm_num)
      simp only [CondHolds]
      constructor
      · rintro ⟨k, hk, hkm⟩
        refine ⟨k - (a * P).num, ?_, by omega⟩
        push_cast at hk ⊢; linarith [hk, ht]
      · rintro ⟨k, hk, hkm⟩
        refine ⟨k + (a * P).num, ?_, by omega⟩
        push_cast at hk ⊢; linarith [hk, ht]
  | R j =>
      have hmod := (key 3 (by simp) rfl (by norm_num)).2
      have ht := ht_of 3 (by simp) rfl (by norm_num)
      simp only [CondHolds]
      constructor
      · rintro ⟨k, hk, hkm⟩
        refine ⟨k - (a * P).num, ?_, by omega⟩
        push_cast at hk ⊢; linarith [hk, ht]
      · rintro ⟨k, hk, hkm⟩
        refine ⟨k + (a * P).num, ?_, by omega⟩
        push_cast at hk ⊢; linarith [hk, ht]
  | Ri j =>
      have hmpos : (0 : ℤ) < 3 ^ (j + 1) := by positivity
      have hmod := (key (3 ^ (j + 1)) (by simp) rfl (ne_of_gt hmpos)).2
      have ht := ht_of (3 ^ (j + 1)) (by simp) rfl (ne_of_gt hmpos)
      simp only [CondHolds]
      constructor
      · rintro ⟨k, hk, hkm⟩
        refine ⟨k - (a * P).num, ?_, ?_⟩
        · push_cast at hk ⊢; linarith [hk, ht]
        · have hlt : k % (3 ^ (j + 1) : ℤ) < 3 ^ (j + 1) :=
            Int.emod_lt_of_pos k hmpos
          rcases hkm with h1 | h1
          · left
            rw [Int.sub_emod, h1, hmod]
            simp only [sub_zero]
            exact Int.emod_eq_of_lt (by positivity) (by rw [← h1]; exact hlt)
          · right
            rw [Int.sub_emod, h1, hmod]
            simp only [sub_zero]
            exact Int.emod_eq_of_lt (by positivity) (by rw [← h1]; exact hlt)
      · rintro ⟨k, hk, hkm⟩
        refine ⟨k + (a * P).num, ?_, ?_⟩
        · push_cast at hk ⊢; linarith [hk, ht]
        · have hlt : k % (3 ^ (j + 1) : ℤ) < 3 ^ (j + 1) :=
            Int.emod_lt_of_pos k hmpos
          rcases hkm with h1 | h1
          · left
            rw [Int.add_emod, h1, hmod]
            simp only [add_zero]
            exact Int.emod_eq_of_lt (by positivity) (by rw [← h1]; exact hlt)
          · right
            rw [Int.add_emod, h1, hmod]
            simp only [add_zero]
            exact Int.emod_eq_of_lt (by positivity) (by rw [← h1]; exact hlt)
theorem ValidAff_add_period (P : ℤ) : ∀ (w : List Op) (a b : ℚ) (y : ℤ),
    invOK P w a b = true →
    (ValidAff w a b (((y + P : ℤ)) : ℚ) ↔ ValidAff w a b (y : ℚ))
  | [], _, _, _, _ => by simp [ValidAff]
  | op :: rest, a, b, y, h => by
      simp only [invOK, Bool.and_eq_true] at h
      obtain ⟨hstep, hrest⟩ := h
      simp only [ValidAff]
      exact and_congr (condHolds_add_period hstep)
        (ValidAff_add_period P rest (opA op * a) (opB op b) y hrest)
theorem ValidQ_add_period (P : ℤ) (w : List Op) (y : ℤ)
    (h : invOK P w 1 0 = true) :
    ValidQ w (((y + P : ℤ)) : ℚ) ↔ ValidQ w (y : ℚ) := by
  have h1 : (1 : ℚ) * (((y + P : ℤ)) : ℚ) + 0 = (((y + P : ℤ)) : ℚ) := by ring
  have h2 : (1 : ℚ) * (y : ℚ) + 0 = (y : ℚ) := by ring
  rw [← h1, ← h2]
  simp only [ValidQ_iff_ValidAff]
  exact ValidAff_add_period P w 1 0 y h
def stepNat : Op → Nat → Option Nat
  | Op.D, y => some (2 * y)
  | Op.H, y => if y % 2 = 0 then some (y / 2) else none
  | Op.O, y => if y % 2 = 1 then some ((3 * y + 1) / 2) else none
  | Op.Oi, y => if y % 3 = 2 then some ((2 * y - 1) / 3) else none
  | Op.R j, y => if y % 3 ≠ 0 then some (1 + 3 ^ j * y) else none
  | Op.Ri j, y => if y % (3 ^ (j + 1)) = 1 + 3 ^ j ∨
        y % (3 ^ (j + 1)) = 1 + 2 * 3 ^ j then some ((y - 1) / 3 ^ j) else none
def evalNat : List Op → Nat → Option Nat
  | [], y => some y
  | op :: rest, y => match stepNat op y with
      | some z => evalNat rest z
      | none => none
def validBool (w : List Op) (y : Nat) : Bool := (evalNat w y).isSome
theorem validQ_iff_evalNat : ∀ (w : List Op) (y : Nat),
    ValidQ w (y : ℚ) ↔ ∃ z, evalNat w y = some z
  | [], y => by simp [ValidQ, evalNat]
  | op :: rest, y => by
      have ih := validQ_iff_evalNat rest
      cases op with
      | D =>
          simp only [ValidQ, CondHolds, evalNat, stepNat, applyQ, true_and]
          have hcast : (2 : ℚ) * (y : ℚ) = ((2 * y : Nat) : ℚ) := by push_cast; ring
          rw [hcast]; exact ih (2 * y)
      | H =>
          by_cases h : y % 2 = 0
          · have hcast : (y : ℚ) / 2 = ((y / 2 : Nat) : ℚ) := by
              rw [Nat.cast_div (by omega) (by norm_num)]; push_cast; ring
            simp only [ValidQ, evalNat, stepNat, h, if_true, applyQ]
            rw [hcast, ih]
            constructor
            · rintro ⟨-, hz⟩; exact hz
            · intro hz
              exact ⟨⟨(y : ℤ), by push_cast; ring, by omega⟩, hz⟩
          · simp only [ValidQ, evalNat, stepNat, h, if_false]
            constructor
            · rintro ⟨⟨k, hk, hk2⟩, -⟩
              have hky : k = (y : ℤ) := by exact_mod_cast hk.symm
              omega
            · rintro ⟨z, hz⟩; cases hz
      | O =>
          by_cases h : y % 2 = 1
          · have hcast : (3 * (y : ℚ) + 1) / 2 = (((3 * y + 1) / 2 : Nat) : ℚ) := by
              rw [Nat.cast_div (by omega) (by norm_num)]; push_cast; ring
            simp only [ValidQ, evalNat, stepNat, h, if_true, applyQ]
            rw [hcast, ih]
            constructor
            · rintro ⟨-, hz⟩; exact hz
            · intro hz
              exact ⟨⟨(y : ℤ), by push_cast; ring, by omega⟩, hz⟩
          · simp only [ValidQ, evalNat, stepNat, h, if_false]
            constructor
            · rintro ⟨⟨k, hk, hk2⟩, -⟩
              have hky : k = (y : ℤ) := by exact_mod_cast hk.symm
              omega
            · rintro ⟨z, hz⟩; cases hz
      | Oi =>
          by_cases h : y % 3 = 2
          · have hcast : (2 * (y : ℚ) - 1) / 3 = (((2 * y - 1) / 3 : Nat) : ℚ) := by
              rw [Nat.cast_div (by omega) (by norm_num)]
              have hy : 1 ≤ 2 * y := by omega
              rw [Nat.cast_sub hy]; push_cast; ring
            simp only [ValidQ, evalNat, stepNat, h, if_true, applyQ]
            rw [hcast, ih]
            constructor
            · rintro ⟨-, hz⟩; exact hz
            · intro hz
              exact ⟨⟨(y : ℤ), by push_cast; ring, by omega⟩, hz⟩
          · simp only [ValidQ, evalNat, stepNat, h, if_false]
            constructor
            · rintro ⟨⟨k, hk, hk2⟩, -⟩
              have hky : k = (y : ℤ) := by exact_mod_cast hk.symm
              omega
            · rintro ⟨z, hz⟩; cases hz
      | R j =>
          by_cases h : y % 3 ≠ 0
          · have hcast : 1 + (3 : ℚ) ^ j * (y : ℚ) = ((1 + 3 ^ j * y : Nat) : ℚ) := by
              push_cast; ring
            simp only [ValidQ, evalNat, stepNat, applyQ]
            rw [if_pos h, hcast, ih]
            constructor
            · rintro ⟨-, hz⟩; exact hz
            · intro hz
              exact ⟨⟨(y : ℤ), by push_cast; ring, by omega⟩, hz⟩
          · simp only [ValidQ, evalNat, stepNat, h, if_false]
            constructor
            · rintro ⟨⟨k, hk, hk2⟩, -⟩
              have hky : k = (y : ℤ) := by exact_mod_cast hk.symm
              omega
            · rintro ⟨z, hz⟩; cases hz
      | Ri j =>
          by_cases h : y % (3 ^ (j + 1)) = 1 + 3 ^ j ∨
              y % (3 ^ (j + 1)) = 1 + 2 * 3 ^ j
          · have hpow : 3 ^ (j + 1) = 3 * 3 ^ j := by ring
            have key : (∃ q, y = (1 + 3 ^ j) + (3 * 3 ^ j) * q) ∨
                (∃ q, y = (1 + 2 * 3 ^ j) + (3 * 3 ^ j) * q) := by
              rcases h with h1 | h1
              · left
                refine ⟨y / (3 * 3 ^ j), ?_⟩
                have hmod := Nat.mod_add_div y (3 ^ (j + 1))
                rw [h1, hpow] at hmod
                exact hmod.symm
              · right
                refine ⟨y / (3 * 3 ^ j), ?_⟩
                have hmod := Nat.mod_add_div y (3 ^ (j + 1))
                rw [h1, hpow] at hmod
                exact hmod.symm
            have hdvd : 3 ^ j ∣ y - 1 := by
              rcases key with ⟨q, hq⟩ | ⟨q, hq⟩
              · refine ⟨3 * q + 1, ?_⟩
                have e1 : (3 * 3 ^ j) * q = 3 ^ j * (3 * q) := by ring
                have e2 : 3 ^ j * (3 * q + 1) = 3 ^ j * (3 * q) + 3 ^ j := by ring
                omega
              · refine ⟨3 * q + 2, ?_⟩
                have e1 : (3 * 3 ^ j) * q = 3 ^ j * (3 * q) := by ring
                have e2 : 3 ^ j * (3 * q + 2) = 3 ^ j * (3 * q) + 2 * 3 ^ j := by ring
                omega
            have hcast : ((y : ℚ) - 1) / (3 : ℚ) ^ j = (((y - 1) / 3 ^ j : Nat) : ℚ) := by
              rw [Nat.cast_div hdvd (by positivity)]
              have hy : 1 ≤ y := by
                rcases key with ⟨q, hq⟩ | ⟨q, hq⟩ <;> omega
              rw [Nat.cast_sub hy]; push_cast; ring
            simp only [ValidQ, evalNat, stepNat, h, if_true, applyQ]
            rw [hcast, ih]
            constructor
            · rintro ⟨-, hz⟩; exact hz
            · intro hz
              refine ⟨⟨(y : ℤ), by push_cast; ring, ?_⟩, hz⟩
              rcases h with h1 | h1
              · left; exact_mod_cast h1
              · right; exact_mod_cast h1
          · simp only [ValidQ, evalNat, stepNat, h, if_false]
            constructor
            · rintro ⟨⟨k, hk, hk2⟩, -⟩
              have hky : k = (y : ℤ) := by exact_mod_cast hk.symm
              rw [hky] at hk2
              rcases hk2 with h1 | h1
              · exact (h (Or.inl (by exact_mod_cast h1))).elim
              · exact (h (Or.inr (by exact_mod_cast h1))).elim
            · rintro ⟨z, hz⟩; cases hz
structure Template where
  seq : List Op
  A : Nat
  B : Nat
  res : List Nat
deriving DecidableEq
def Template.p (t : Template) : Nat := 2 ^ t.A * 3 ^ t.B
def L : Nat := 5971968
def templates : List Template := [
  ⟨[Op.H, Op.H, Op.R 7, Op.D, Op.Oi], 2, 1, [4, 8]⟩,
  ⟨[Op.H, Op.R 7, Op.H, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi], 4, 1, [2, 34]⟩,
  ⟨[Op.R 7, Op.H, Op.H, Op.H, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.D], 5, 1, [13, 77]⟩,
  ⟨[Op.R 7, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D], 6, 1, [53, 181]⟩,
  ⟨[Op.R 7, Op.H, Op.H, Op.H, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D], 7, 1, [101, 229]⟩,
  ⟨[Op.H, Op.R 7, Op.H, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi], 6, 1, [62, 190]⟩,
  ⟨[Op.R 8, Op.H, Op.O, Op.H, Op.O, Op.O, Op.O, Op.O, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 7, 1, [49, 305]⟩,
  ⟨[Op.D, Op.R 7, Op.O, Op.O, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.H, Op.O, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 1, 2, [1, 13]⟩,
  ⟨[Op.R 9, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Ri 7, Op.O, Op.O, Op.H, Op.O, Op.O, Op.O, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 0, 5, [43, 205]⟩,
  ⟨[Op.D, Op.R 7, Op.O, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 4, 1, [25, 41]⟩,
  ⟨[Op.H, Op.R 7, Op.H, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi], 5, 1, [38, 70]⟩,
  ⟨[Op.R 9, Op.H, Op.O, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.H, Op.O, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 2, 3, [43, 79]⟩,
  ⟨[Op.D, Op.R 9, Op.O, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 0, 3, [1, 10]⟩,
  ⟨[Op.R 7, Op.O, Op.O, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Ri 8, Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H], 2, 3, [14, 50]⟩,
  ⟨[Op.R 8, Op.O, Op.O, Op.H, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 6, 1, [106, 170]⟩,
  ⟨[Op.D, Op.R 10, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Ri 8, Op.O, Op.O, Op.H, Op.H, Op.O, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 0, 4, [25, 79]⟩,
  ⟨[Op.D, Op.R 7, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 5, 1, [5, 37]⟩,
  ⟨[Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.R 7, Op.H, Op.H, Op.H, Op.O, Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.D, Op.Ri 9, Op.O, Op.O, Op.H, Op.H, Op.O, Op.D, Op.D, Op.D], 3, 3, [47, 119]⟩,
  ⟨[Op.H, Op.R 10, Op.H, Op.H, Op.H, Op.H, Op.O, Op.O, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 7, 1, [46, 302]⟩,
  ⟨[Op.H, Op.R 7, Op.H, Op.O, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi], 7, 1, [14, 142]⟩,
  ⟨[Op.R 9, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 7, 1, [97, 353]⟩,
  ⟨[Op.H, Op.R 7, Op.H, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi], 8, 1, [110, 622]⟩,
  ⟨[Op.R 7, Op.D, Op.Oi, Op.R 7, Op.H, Op.H, Op.H, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 1, 2, [5, 17]⟩,
  ⟨[Op.D, Op.R 7, Op.D, Op.D, Op.D, Op.Oi, Op.R 7, Op.H, Op.H, Op.H, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Ri 7, Op.O, Op.O, Op.O, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 0, 3, [7, 16]⟩,
  ⟨[Op.R 8, Op.H, Op.H, Op.O, Op.O, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.D], 4, 1, [11]⟩,
  ⟨[Op.R 7, Op.H, Op.H, Op.H, Op.R 7, Op.H, Op.H, Op.H, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 6, 1, [85, 149]⟩,
  ⟨[Op.D, Op.R 7, Op.D, Op.D, Op.D, Op.Oi, Op.R 7, Op.H, Op.H, Op.H, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 0, 2, [1, 4]⟩,
  ⟨[Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.R 7, Op.H, Op.O, Op.O, Op.O, Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.H, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.D, Op.Ri 9, Op.O, Op.O, Op.H, Op.H, Op.O, Op.D, Op.D, Op.D], 3, 4, [407, 623]⟩,
  ⟨[Op.R 7, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Ri 8, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H], 0, 6, [119, 362]⟩,
  ⟨[Op.R 8, Op.H, Op.H, Op.O, Op.H, Op.O, Op.O, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Ri 7, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H], 6, 2, [131, 515]⟩,
  ⟨[Op.R 8, Op.O, Op.O, Op.H, Op.O, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 8, 1, [26, 538]⟩,
  ⟨[Op.R 8, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Ri 8, Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 0, 6, [20, 506]⟩,
  ⟨[Op.H, Op.R 8, Op.H, Op.H, Op.H, Op.H, Op.R 7, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 5, 1, [62]⟩,
  ⟨[Op.D, Op.R 7, Op.O, Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 7, 1, [125, 253]⟩,
  ⟨[Op.D, Op.R 7, Op.O, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.Ri 7, Op.O, Op.O, Op.H, Op.O, Op.H, Op.O, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 0, 4, [8, 62]⟩,
  ⟨[Op.R 7, Op.H, Op.H, Op.H, Op.H, Op.H, Op.R 9, Op.H, Op.H, Op.H, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 8, 1, [445, 701]⟩,
  ⟨[Op.H, Op.R 8, Op.H, Op.H, Op.H, Op.R 7, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.Ri 7, Op.O, Op.O, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 4, 2, [94, 142]⟩,
  ⟨[Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.R 7, Op.H, Op.O, Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.H, Op.O, Op.D, Op.D, Op.D, Op.Ri 8, Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.H, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.D], 4, 6, [2401, 6289]⟩,
  ⟨[Op.D, Op.R 8, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.R 8, Op.H, Op.O, Op.O, Op.H, Op.H, Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.H, Op.O, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.H, Op.Oi], 1, 5, [254, 416]⟩,
  ⟨[Op.H, Op.R 8, Op.H, Op.H, Op.O, Op.O, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 8, Op.O, Op.O, Op.H, Op.R 7, Op.H, Op.H, Op.O, Op.O, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi], 5, 2, [182, 278]⟩,
  ⟨[Op.R 7, Op.D, Op.D, Op.D, Op.Oi, Op.R 7, Op.H, Op.H, Op.H, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.D], 3, 2, [11, 35]⟩,
  ⟨[Op.R 8, Op.O, Op.O, Op.H, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 7, 1, [58, 314]⟩,
  ⟨[Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.R 7, Op.H, Op.H, Op.H, Op.O, Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.H, Op.H, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 8, Op.O, Op.O, Op.H, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.D], 4, 3, [65, 209]⟩,
  ⟨[Op.R 8, Op.H, Op.O, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.O, Op.H, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 2, 4, [29, 137]⟩,
  ⟨[Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.R 7, Op.H, Op.H, Op.H, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.O, Op.D, Op.D, Op.D, Op.Ri 8, Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.H, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.D], 4, 5, [1105, 3697]⟩,
  ⟨[Op.R 7, Op.H, Op.O, Op.O, Op.R 8, Op.H, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H], 7, 1, [7, 263]⟩,
  ⟨[Op.D, Op.R 7, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.H, Op.O, Op.R 7, Op.H, Op.O, Op.O, Op.H, Op.H, Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.H, Op.O, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.H, Op.Oi], 1, 5, [218, 380]⟩,
  ⟨[Op.D, Op.R 7, Op.O, Op.O, Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 8, 1, [157, 413]⟩,
  ⟨[Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.R 9, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.O, Op.O, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.Oi], 2, 6, [926, 2870]⟩,
  ⟨[Op.H, Op.R 10, Op.H, Op.H, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 8, Op.O, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 6, 2, [214, 406]⟩,
  ⟨[Op.H, Op.R 8, Op.H, Op.H, Op.H, Op.R 7, Op.H, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 7, 1, [206]⟩,
  ⟨[Op.H, Op.R 7, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Ri 8, Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.O, Op.H, Op.O, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H], 1, 6, [572, 1058]⟩,
  ⟨[Op.R 9, Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.H, Op.O, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 7, 3, [970, 2122]⟩,
  ⟨[Op.R 8, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.O, Op.H, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 4, 4, [218, 1082]⟩,
  ⟨[Op.R 7, Op.R 8, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 9, 1, [154, 1178]⟩,
  ⟨[Op.R 8, Op.O, Op.O, Op.H, Op.O, Op.H, Op.H, Op.O, Op.H, Op.H, Op.O, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H], 10, 1, [458, 2506]⟩,
  ⟨[Op.R 7, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.R 10, Op.H, Op.H, Op.H, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 9, 1, [29, 541]⟩,
  ⟨[Op.R 8, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.H, Op.H, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 10, 1, [1774, 2798]⟩,
  ⟨[Op.H, Op.R 7, Op.H, Op.H, Op.H, Op.H, Op.O, Op.O, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi], 10, 1, [602, 2650]⟩,
  ⟨[Op.H, Op.R 8, Op.H, Op.O, Op.O, Op.O, Op.O, Op.H, Op.H, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.R 7, Op.H, Op.H, Op.H, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H], 10, 1, [1018, 2042]⟩,
  ⟨[Op.R 8, Op.O, Op.O, Op.H, Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 10, 1, [1498, 2522]⟩,
  ⟨[Op.H, Op.R 8, Op.H, Op.O, Op.O, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi], 10, 1, [1354, 2378]⟩,
  ⟨[Op.R 7, Op.H, Op.H, Op.H, Op.H, Op.H, Op.R 8, Op.H, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 9, 1, [61, 1085]⟩,
  ⟨[Op.R 8, Op.O, Op.O, Op.H, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 9, 1, [602, 1114]⟩,
  ⟨[Op.H, Op.R 9, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.R 7, Op.H, Op.H, Op.H, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 10, 1, [1882, 2906]⟩,
  ⟨[Op.H, Op.R 9, Op.H, Op.H, Op.H, Op.O, Op.O, Op.H, Op.R 7, Op.H, Op.H, Op.H, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 10, 1, [506, 2554]⟩,
  ⟨[Op.D, Op.R 10, Op.O, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.H, Op.O, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 10, 1, [650, 2698]⟩,
  ⟨[Op.D, Op.R 7, Op.O, Op.O, Op.O, Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 9, 1, [349, 1373]⟩,
  ⟨[Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.R 7, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.D, Op.D, Op.D, Op.D, Op.D], 5, 6, [2135, 17687]⟩,
  ⟨[Op.R 7, Op.H, Op.O, Op.O, Op.R 8, Op.H, Op.O, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H], 8, 1, [167, 679]⟩,
  ⟨[Op.R 7, Op.H, Op.R 8, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.H, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 8, 1, [79, 335]⟩,
  ⟨[Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.R 7, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D], 6, 6, [191, 31295]⟩,
  ⟨[Op.H, Op.R 8, Op.H, Op.H, Op.O, Op.O, Op.O, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Ri 7, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H], 9, 2, [182, 3254]⟩,
  ⟨[Op.D, Op.R 7, Op.O, Op.O, Op.H, Op.O, Op.O, Op.O, Op.H, Op.H, Op.O, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.Ri 8, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 8, 1, [487, 743]⟩,
  ⟨[Op.R 7, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.O, Op.H, Op.H, Op.O, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H], 10, 1, [1546, 2570]⟩,
  ⟨[Op.R 7, Op.H, Op.H, Op.H, Op.H, Op.H, Op.R 10, Op.O, Op.H, Op.H, Op.H, Op.H, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 10, 1, [1117, 2141]⟩,
  ⟨[Op.R 7, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.R 9, Op.H, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 10, 1, [797, 2845]⟩,
  ⟨[Op.R 9, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H, Op.H, Op.O, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 8, 1, [289, 545]⟩,
  ⟨[Op.R 7, Op.D, Op.D, Op.D, Op.Oi, Op.R 7, Op.H, Op.H, Op.H, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.O, Op.O, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.D], 5, 2, [29, 125]⟩,
  ⟨[Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.R 7, Op.H, Op.O, Op.O, Op.O, Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 8, Op.O, Op.O, Op.H, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.D], 4, 4, [785, 1217]⟩,
  ⟨[Op.H, Op.R 8, Op.H, Op.O, Op.O, Op.O, Op.H, Op.H, Op.R 7, Op.H, Op.H, Op.H, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H], 10, 1, [922, 1946]⟩,
  ⟨[Op.H, Op.R 8, Op.H, Op.H, Op.O, Op.O, Op.O, Op.H, Op.H, Op.Oi, Op.R 9, Op.H, Op.H, Op.H, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 10, 1, [1270, 2294]⟩,
  ⟨[Op.R 8, Op.O, Op.O, Op.H, Op.O, Op.O, Op.O, Op.H, Op.H, Op.H, Op.O, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 10, 1, [410, 2458]⟩,
  ⟨[Op.D, Op.R 7, Op.O, Op.O, Op.H, Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 9, 1, [455, 967]⟩,
  ⟨[Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.R 7, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.O, Op.H, Op.O, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.O, Op.O, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.D, Op.D, Op.D], 9, 3, [7751, 12359]⟩,
  ⟨[Op.D, Op.R 10, Op.O, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 8, Op.O, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 7, 2, [730, 1114]⟩,
  ⟨[Op.R 8, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.D], 9, 1, [671, 1183]⟩,
  ⟨[Op.H, Op.R 7, Op.D, Op.Oi, Op.R 9, Op.H, Op.H, Op.H, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Ri 7, Op.O, Op.O, Op.H, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H], 2, 4, [38, 146]⟩,
  ⟨[Op.R 9, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.H, Op.O, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 6, 3, [826, 1402]⟩,
  ⟨[Op.R 7, Op.H, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.O, Op.D, Op.D, Op.D, Op.Ri 7, Op.D, Op.D, Op.D, Op.D, Op.D], 8, 1, [55, 311]⟩,
  ⟨[Op.H, Op.R 7, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Ri 7, Op.Oi, Op.D, Op.D, Op.Oi, Op.R 7, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H], 1, 6, [950, 1436]⟩,
  ⟨[Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.R 7, Op.H, Op.H, Op.H, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.R 8, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.O, Op.O, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.Oi], 2, 5, [602]⟩,
  ⟨[Op.R 7, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.O, Op.H, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H], 11, 1, [1802, 3850]⟩,
  ⟨[Op.H, Op.R 7, Op.H, Op.H, Op.H, Op.O, Op.O, Op.H, Op.O, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi], 11, 1, [2762, 4810]⟩,
  ⟨[Op.R 7, Op.R 7, Op.H, Op.O, Op.O, Op.H, Op.O, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.Oi, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 11, 1, [986, 3034]⟩,
  ⟨[Op.H, Op.R 8, Op.H, Op.H, Op.R 7, Op.H, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.Ri 7, Op.O, Op.O, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 8, 2, [310, 1078]⟩,
  ⟨[Op.R 8, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.H, Op.H, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 11, 1, [1006, 5102]⟩,
  ⟨[Op.H, Op.R 8, Op.H, Op.O, Op.O, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi], 11, 1, [3146, 5194]⟩,
  ⟨[Op.O, Op.O, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.R 8, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.O, Op.H, Op.H, Op.O, Op.D, Op.D, Op.D], 5, 6, [4727, 20279]⟩,
  ⟨[Op.O, Op.O, Op.O, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.R 8, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.O, Op.H, Op.H, Op.O, Op.D, Op.D, Op.D], 6, 6, [22223, 37775]⟩,
  ⟨[Op.R 8, Op.O, Op.O, Op.H, Op.O, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H], 11, 1, [1226, 3274]⟩,
  ⟨[Op.H, Op.R 10, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.O, Op.O, Op.O, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 10, 1, [1462, 2486]⟩,
  ⟨[Op.H, Op.R 9, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi], 11, 1, [218, 2266]⟩,
  ⟨[Op.R 7, Op.H, Op.O, Op.O, Op.R 7, Op.H, Op.H, Op.O, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H], 9, 1, [839, 1351]⟩,
  ⟨[Op.D, Op.D, Op.R 7, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.H, Op.O, Op.O, Op.H, Op.R 7, Op.H, Op.O, Op.O, Op.H, Op.H, Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.H, Op.O, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.H, Op.Oi], 1, 6, [344, 1316]⟩,
  ⟨[Op.H, Op.R 8, Op.H, Op.H, Op.O, Op.O, Op.O, Op.H, Op.H, Op.Oi, Op.R 10, Op.H, Op.H, Op.H, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 10, 1, [502, 1526]⟩,
  ⟨[Op.R 7, Op.O, Op.D, Op.D, Op.Oi, Op.R 7, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.Ri 8, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 11, 1, [778, 4874]⟩,
  ⟨[Op.D, Op.D, Op.D, Op.R 7, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.Ri 7, Op.O, Op.O, Op.O, Op.H, Op.O, Op.R 7, Op.H, Op.H, Op.H, Op.H, Op.O, Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.H, Op.O, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.H, Op.Oi], 1, 6, [422, 908]⟩,
  ⟨[Op.H, Op.R 9, Op.H, Op.H, Op.H, Op.O, Op.O, Op.H, Op.H, Op.R 8, Op.H, Op.H, Op.H, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 11, 1, [890, 2938]⟩,
  ⟨[Op.D, Op.R 7, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.Ri 7, Op.O, Op.O, Op.H, Op.H, Op.H, Op.O, Op.R 7, Op.H, Op.O, Op.O, Op.H, Op.H, Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.H, Op.O, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.H, Op.Oi], 1, 6, [326, 812]⟩,
  ⟨[Op.H, Op.R 7, Op.H, Op.H, Op.H, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.Oi, Op.R 7, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.O, Op.H, Op.H, Op.H, Op.O, Op.O, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Ri 7, Op.D, Op.Oi, Op.Oi], 11, 1, [2186, 4234]⟩,
  ⟨[Op.R 7, Op.O, Op.O, Op.O, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.H, Op.O, Op.O, Op.O, Op.H, Op.O, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H], 3, 6, [938, 2882]⟩,
  ⟨[Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.R 8, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.O, Op.H, Op.H, Op.O, Op.D, Op.D, Op.D], 7, 6, [2783, 33887]⟩,
  ⟨[Op.R 8, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.H, Op.H, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 12, 1, [2542, 6638]⟩,
  ⟨[Op.R 8, Op.O, Op.O, Op.H, Op.O, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi], 12, 1, [10, 4106]⟩,
  ⟨[Op.R 7, Op.O, Op.O, Op.O, Op.R 7, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H], 12, 1, [6154, 10250]⟩,
  ⟨[Op.H, Op.R 9, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi], 12, 1, [1754, 9946]⟩,
  ⟨[Op.H, Op.R 9, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.H, Op.R 9, Op.H, Op.H, Op.H, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 12, 1, [3802, 7898]⟩,
  ⟨[Op.H, Op.R 9, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.R 7, Op.H, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 12, 1, [6106, 10202]⟩,
  ⟨[Op.R 10, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H, Op.H, Op.H, Op.O, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 10, 1, [175, 1199]⟩,
  ⟨[Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.R 7, Op.H, Op.H, Op.H, Op.O, Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.H, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.D, Op.Ri 8, Op.O, Op.H, Op.O, Op.O, Op.H, Op.H, Op.R 8, Op.H, Op.H, Op.H, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi], 9, 3, [2798, 12014]⟩,
  ⟨[Op.H, Op.R 7, Op.H, Op.H, Op.H, Op.O, Op.O, Op.H, Op.O, Op.O, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi], 12, 1, [202, 4298]⟩,
  ⟨[Op.H, Op.R 9, Op.H, Op.H, Op.H, Op.O, Op.O, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi], 12, 1, [1658, 9850]⟩,
  ⟨[Op.R 8, Op.H, Op.O, Op.H, Op.R 7, Op.H, Op.H, Op.H, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 6, 1, [1]⟩,
  ⟨[Op.H, Op.R 8, Op.H, Op.H, Op.O, Op.O, Op.O, Op.H, Op.H, Op.Oi, Op.R 8, Op.H, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 11, 1, [3830, 5878]⟩,
  ⟨[Op.H, Op.R 9, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.H, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi], 13, 1, [6874, 23258]⟩,
  ⟨[Op.H, Op.R 9, Op.H, Op.H, Op.H, Op.O, Op.O, Op.H, Op.H, Op.O, Op.H, Op.R 7, Op.H, Op.H, Op.H, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 9, Op.O, Op.H], 13, 1, [4474, 20858]⟩,
  ⟨[Op.R 7, Op.O, Op.O, Op.O, Op.R 7, Op.H, Op.O, Op.H, Op.O, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.Ri 9, Op.O, Op.H, Op.O, Op.H], 13, 1, [4826, 13018]⟩,
  ⟨[Op.R 7, Op.O, Op.R 7, Op.H, Op.O, Op.O, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 13, 1, [10586, 18778]⟩,
  ⟨[Op.H, Op.R 8, Op.H, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.H, Op.H, Op.O, Op.H, Op.O, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.Ri 7], 13, 1, [9338, 17530]⟩,
  ⟨[Op.H, Op.R 7, Op.H, Op.O, Op.H, Op.H, Op.H, Op.O, Op.O, Op.O, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi], 12, 1, [5110, 9206]⟩,
  ⟨[Op.R 7, Op.H, Op.O, Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.O, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.Ri 7, Op.D, Op.D, Op.D], 10, 1, [1303, 2327]⟩,
  ⟨[Op.R 8, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.D], 11, 1, [799, 4895]⟩,
  ⟨[Op.R 8, Op.O, Op.O, Op.H, Op.O, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi], 13, 1, [13322, 21514]⟩,
  ⟨[Op.H, Op.R 9, Op.H, Op.H, Op.H, Op.O, Op.O, Op.H, Op.H, Op.O, Op.R 8, Op.H, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H], 13, 1, [3962, 12154]⟩,
  ⟨[Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.R 7, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.O, Op.H, Op.H, Op.O, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi], 13, 2, [23498, 48074]⟩,
  ⟨[Op.D, Op.R 7, Op.O, Op.O, Op.H, Op.O, Op.O, Op.O, Op.H, Op.O, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 10, 1, [551, 2599]⟩,
  ⟨[Op.R 7, Op.H, Op.O, Op.O, Op.R 8, Op.H, Op.H, Op.O, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H], 9, 1, [439, 1463]⟩,
  ⟨[Op.D, Op.R 10, Op.O, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 11, 1, [394, 4490]⟩,
  ⟨[Op.R 8, Op.O, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Ri 7, Op.O, Op.O, Op.H, Op.O, Op.O, Op.O, Op.H, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 1, 6, [398, 1370]⟩,
  ⟨[Op.H, Op.R 8, Op.H, Op.O, Op.O, Op.H, Op.H, Op.H, Op.H, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi], 12, 1, [3658, 7754]⟩,
  ⟨[Op.R 8, Op.O, Op.O, Op.H, Op.O, Op.H, Op.H, Op.O, Op.H, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H], 12, 1, [7882, 11978]⟩,
  ⟨[Op.R 8, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.Ri 7, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.R 7, Op.H, Op.O, Op.H, Op.O, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H], 0, 6, [317, 560]⟩,
  ⟨[Op.H, Op.R 8, Op.H, Op.O, Op.O, Op.H, Op.H, Op.H, Op.H, Op.O, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi], 13, 1, [10826, 19018]⟩,
  ⟨[Op.H, Op.R 8, Op.H, Op.H, Op.O, Op.O, Op.H, Op.O, Op.H, Op.H, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi], 11, 1, [662, 2710]⟩,
  ⟨[Op.R 7, Op.H, Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.D, Op.Ri 7, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D], 10, 1, [1879, 2903]⟩,
  ⟨[Op.H, Op.R 8, Op.H, Op.O, Op.O, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H, Op.H, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi], 13, 1, [3466, 19850]⟩,
  ⟨[Op.H, Op.R 9, Op.H, Op.H, Op.H, Op.O, Op.O, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi], 13, 1, [6778, 23162]⟩,
  ⟨[Op.R 7, Op.H, Op.O, Op.O, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D], 11, 1, [3311, 5359]⟩,
  ⟨[Op.H, Op.R 8, Op.H, Op.H, Op.O, Op.O, Op.H, Op.O, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.R 7, Op.H, Op.H, Op.H, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 10, 1, [1558, 2582]⟩,
  ⟨[Op.H, Op.R 9, Op.H, Op.H, Op.H, Op.O, Op.O, Op.H, Op.H, Op.R 7, Op.H, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 12, 1, [3962, 12154]⟩,
  ⟨[Op.H, Op.R 7, Op.H, Op.H, Op.H, Op.H, Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi], 12, 1, [346, 4442]⟩,
  ⟨[Op.R 7, Op.H, Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.O, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Ri 7, Op.D, Op.D, Op.D, Op.D], 9, 1, [599, 1111]⟩,
  ⟨[Op.H, Op.R 7, Op.H, Op.H, Op.H, Op.H, Op.H, Op.R 7, Op.H, Op.H, Op.O, Op.O, Op.O, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H], 11, 1, [1658, 3706]⟩,
  ⟨[Op.R 7, Op.O, Op.O, Op.O, Op.O, Op.O, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Ri 7, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.H, Op.O, Op.O, Op.O, Op.H, Op.O, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H], 5, 5, [2234, 4826]⟩,
  ⟨[Op.R 10, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 9, 1, [199, 1223]⟩,
  ⟨[Op.R 7, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.O, Op.H, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H], 12, 1, [5386, 9482]⟩,
  ⟨[Op.H, Op.R 9, Op.H, Op.H, Op.H, Op.O, Op.O, Op.H, Op.H, Op.O, Op.R 7, Op.H, Op.H, Op.H, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 9, Op.O, Op.H], 12, 1, [6010, 10106]⟩,
  ⟨[Op.R 8, Op.O, Op.O, Op.H, Op.O, Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 11, 1, [730, 4826]⟩,
  ⟨[Op.R 7, Op.H, Op.R 7, Op.H, Op.O, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 10, 1, [1471, 2495]⟩,
  ⟨[Op.H, Op.R 10, Op.H, Op.O, Op.O, Op.H, Op.H, Op.H, Op.O, Op.O, Op.H, Op.H, Op.O, Op.O, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 13, 1, [250, 16634]⟩,
  ⟨[Op.R 7, Op.H, Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.H, Op.O, Op.D, Op.D, Op.D, Op.Ri 7, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D], 9, 1, [983, 1495]⟩,
  ⟨[Op.H, Op.R 9, Op.H, Op.H, Op.H, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Ri 7, Op.O, Op.D, Op.D, Op.Oi, Op.R 7, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.O, Op.O, Op.H, Op.O, Op.H, Op.H, Op.O, Op.H, Op.H, Op.Oi], 4, 6, [3098]⟩,
  ⟨[Op.D, Op.R 7, Op.O, Op.O, Op.H, Op.O, Op.O, Op.O, Op.H, Op.H, Op.H, Op.H, Op.O, Op.O, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H], 11, 1, [1895, 3943]⟩,
  ⟨[Op.R 7, Op.R 8, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H, Op.H, Op.H, Op.H, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 12, 1, [6394, 10490]⟩,
  ⟨[Op.H, Op.R 7, Op.D, Op.Oi, Op.R 7, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 11, 1, [470, 2518]⟩,
  ⟨[Op.R 7, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.O, Op.H, Op.O, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H], 13, 1, [6410, 14602]⟩,
  ⟨[Op.H, Op.R 7, Op.H, Op.H, Op.H, Op.O, Op.O, Op.H, Op.O, Op.H, Op.O, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi], 13, 1, [11210, 19402]⟩,
  ⟨[Op.R 7, Op.O, Op.D, Op.D, Op.Oi, Op.R 7, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.O, Op.O, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.Ri 9, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 11, 1, [3638, 5686]⟩,
  ⟨[Op.H, Op.R 8, Op.H, Op.H, Op.O, Op.O, Op.O, Op.H, Op.H, Op.Oi, Op.R 9, Op.H, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 11, 1, [3062, 5110]⟩,
  ⟨[Op.H, Op.R 7, Op.H, Op.H, Op.H, Op.H, Op.O, Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi], 13, 1, [13658, 21850]⟩,
  ⟨[Op.H, Op.R 7, Op.D, Op.Oi, Op.R 7, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 10, 1, [214, 1238]⟩,
  ⟨[Op.R 7, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.O, Op.O, Op.O, Op.H, Op.H, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H], 13, 1, [1162, 17546]⟩,
  ⟨[Op.H, Op.R 7, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.O, Op.O, Op.H, Op.H, Op.Oi, Op.R 7, Op.H, Op.H, Op.H, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi], 13, 1, [2810, 11002]⟩,
  ⟨[Op.R 7, Op.O, Op.R 7, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 12, 1, [2806, 6902]⟩,
  ⟨[Op.R 7, Op.H, Op.O, Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.H, Op.O, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Ri 7, Op.D, Op.D, Op.D, Op.D, Op.D], 10, 1, [535, 1559]⟩,
  ⟨[Op.H, Op.R 7, Op.H, Op.H, Op.H, Op.H, Op.O, Op.O, Op.H, Op.O, Op.O, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi], 13, 1, [16346, 24538]⟩,
  ⟨[Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.R 7, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.O, Op.O, Op.O, Op.H, Op.H, Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.O, Op.D, Op.D, Op.D, Op.Ri 8, Op.O, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi], 11, 2, [6134, 12278]⟩,
  ⟨[Op.D, Op.R 7, Op.O, Op.O, Op.H, Op.O, Op.H, Op.H, Op.H, Op.O, Op.O, Op.O, Op.O, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.H, Op.H], 10, 1, [463, 1487]⟩,
  ⟨[Op.H, Op.R 9, Op.H, Op.H, Op.H, Op.O, Op.O, Op.H, Op.H, Op.H, Op.R 8, Op.H, Op.H, Op.H, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 12, 1, [2170, 6266]⟩,
  ⟨[Op.R 8, Op.O, Op.O, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Ri 8, Op.O, Op.O, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 2, 6, [98, 2042]⟩,
  ⟨[Op.R 7, Op.O, Op.D, Op.D, Op.Oi, Op.R 7, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.O, Op.H, Op.H, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.Ri 8, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 12, 1, [2314, 6410]⟩,
  ⟨[Op.D, Op.R 7, Op.O, Op.O, Op.O, Op.O, Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 10, 1, [989, 3037]⟩,
  ⟨[Op.R 7, Op.H, Op.O, Op.R 7, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.O, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.D, Op.Ri 8, Op.O, Op.H, Op.O, Op.H], 10, 1, [1039, 2063]⟩,
  ⟨[Op.D, Op.R 10, Op.O, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 10, 1, [854, 2902]⟩,
  ⟨[Op.R 7, Op.R 8, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.Ri 9, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 13, 1, [4730, 12922]⟩,
  ⟨[Op.R 7, Op.O, Op.D, Op.D, Op.Oi, Op.R 7, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.O, Op.H, Op.H, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.Ri 8, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 13, 1, [3338, 11530]⟩,
  ⟨[Op.H, Op.R 8, Op.H, Op.O, Op.O, Op.O, Op.H, Op.O, Op.O, Op.O, Op.H, Op.H, Op.Oi, Op.R 8, Op.H, Op.H, Op.H, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.Ri 9, Op.O, Op.H, Op.O, Op.H], 13, 1, [1370, 9562]⟩,
  ⟨[Op.R 7, Op.O, Op.D, Op.D, Op.Oi, Op.R 7, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.H, Op.O, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.Ri 8, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 11, 1, [1078, 5174]⟩,
  ⟨[Op.R 8, Op.O, Op.O, Op.H, Op.O, Op.O, Op.O, Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 13, 1, [3290, 11482]⟩,
  ⟨[Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.R 7, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.O, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi], 13, 2, [4058, 28634]⟩,
  ⟨[Op.D, Op.R 7, Op.O, Op.O, Op.H, Op.O, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H], 10, 1, [1015, 2039]⟩,
  ⟨[Op.R 7, Op.R 8, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H, Op.H, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 13, 1, [1274, 9466]⟩,
  ⟨[Op.R 8, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.D], 10, 1, [1567, 2591]⟩,
  ⟨[Op.H, Op.R 7, Op.D, Op.Oi, Op.R 7, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H], 12, 1, [3190, 7286]⟩,
  ⟨[Op.H, Op.R 9, Op.H, Op.O, Op.H, Op.O, Op.H, Op.H, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.R 8, Op.H, Op.H, Op.H, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 10, 1, [598, 1622]⟩,
  ⟨[Op.D, Op.R 7, Op.O, Op.O, Op.H, Op.O, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.O, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Ri 7, Op.D, Op.D, Op.D], 11, 1, [815, 2863]⟩,
  ⟨[Op.R 7, Op.O, Op.O, Op.H, Op.O, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi], 13, 1, [14318, 22510]⟩,
  ⟨[Op.D, Op.R 7, Op.O, Op.O, Op.H, Op.O, Op.O, Op.O, Op.H, Op.O, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.Ri 8, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 11, 1, [1831, 5927]⟩,
  ⟨[Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.R 7, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.O, Op.O, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.H, Op.O, Op.D, Op.D, Op.D], 10, 2, [1727, 4799]⟩,
  ⟨[Op.D, Op.R 7, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.O, Op.H, Op.O, Op.O, Op.H, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 0, 6, [191, 434]⟩,
  ⟨[Op.D, Op.R 10, Op.O, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 12, 1, [2954, 11146]⟩,
  ⟨[Op.R 8, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.H, Op.H, Op.O, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 13, 1, [3566, 11758]⟩,
  ⟨[Op.R 7, Op.O, Op.R 7, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 13, 1, [4078, 20462]⟩,
  ⟨[Op.R 7, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.H, Op.H, Op.O, Op.H, Op.R 7, Op.H, Op.H, Op.H, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H], 13, 1, [5066, 13258]⟩,
  ⟨[Op.R 10, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.O, Op.H, Op.O, Op.O, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 10, 1, [911, 2959]⟩,
  ⟨[Op.R 8, Op.O, Op.O, Op.H, Op.O, Op.O, Op.H, Op.H, Op.O, Op.O, Op.H, Op.R 7, Op.H, Op.H, Op.H, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 13, 1, [5242, 21626]⟩,
  ⟨[Op.H, Op.R 9, Op.H, Op.O, Op.H, Op.O, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.O, Op.D, Op.D, Op.D, Op.Ri 7, Op.O, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi], 12, 1, [6262, 10358]⟩,
  ⟨[Op.H, Op.R 9, Op.H, Op.O, Op.H, Op.O, Op.H, Op.H, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.R 8, Op.H, Op.H, Op.H, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 11, 1, [1366, 5462]⟩,
  ⟨[Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.R 7, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.O, Op.O, Op.H, Op.H, Op.H, Op.H, Op.O, Op.H, Op.H, Op.O, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.Oi], 13, 2, [12554, 61706]⟩,
  ⟨[Op.D, Op.R 7, Op.O, Op.O, Op.H, Op.O, Op.O, Op.O, Op.H, Op.O, Op.O, Op.H, Op.O, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.Ri 8, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 10, 1, [1063, 2087]⟩,
  ⟨[Op.R 7, Op.H, Op.O, Op.R 7, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.H, Op.O, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H], 10, 1, [271, 1295]⟩,
  ⟨[Op.R 8, Op.O, Op.O, Op.O, Op.O, Op.H, Op.O, Op.H, Op.H, Op.O, Op.H, Op.H, Op.O, Op.O, Op.D, Op.D, Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.Oi, Op.D, Op.Oi, Op.D, Op.D, Op.D, Op.Oi, Op.Oi, Op.D, Op.D, Op.Ri 7, Op.O, Op.H, Op.O, Op.H, Op.O, Op.H], 13, 1, [8174, 16366]⟩
]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem templates_length : templates.length = 213 := by decide
/- Integer exponent/pair check bridged to the exact Rat statement
(kernel Rat decide timed out). -/
def opExp : Op → Int × Int
  | Op.D => (1, 0)
  | Op.H => (-1, 0)
  | Op.O => (-1, 1)
  | Op.Oi => (1, -1)
  | Op.R j => (0, j)
  | Op.Ri j => (0, -j)
def expStep (e : Int × Int) (op : Op) : Int × Int :=
  (e.1 + (opExp op).1, e.2 + (opExp op).2)
def expFold : List Op → Int × Int → Int × Int
  | [], e => e
  | op :: rest, e => expFold rest (expStep e op)
theorem opA_mul_exp (op : Op) (e : Int × Int) :
    opA op * ((2 : ℚ) ^ e.1 * (3 : ℚ) ^ e.2) =
      (2 : ℚ) ^ (expStep e op).1 * (3 : ℚ) ^ (expStep e op).2 := by
  cases op <;>
    simp [opA, opExp, expStep, zpow_add₀, zpow_natCast, zpow_neg] <;> ring
theorem affA_expFold : ∀ (w : List Op) (e : Int × Int),
    affA w ((2 : ℚ) ^ e.1 * (3 : ℚ) ^ e.2) =
      (2 : ℚ) ^ (expFold w e).1 * (3 : ℚ) ^ (expFold w e).2
  | [], _ => rfl
  | op :: rest, e => by
      simp only [affA, expFold]
      rw [opA_mul_exp]
      exact affA_expFold rest (expStep e op)
def bStep : Op → Int × Nat × Nat → Int × Nat × Nat
  | Op.D, s => (2 * s.1, s.2.1, s.2.2)
  | Op.H, s => (s.1, s.2.1 + 1, s.2.2)
  | Op.O, s => (3 * s.1 + ((2 ^ s.2.1 * 3 ^ s.2.2 : Nat) : Int), s.2.1 + 1, s.2.2)
  | Op.Oi, s => (2 * s.1 - ((2 ^ s.2.1 * 3 ^ s.2.2 : Nat) : Int), s.2.1, s.2.2 + 1)
  | Op.R j, s => (((2 ^ s.2.1 * 3 ^ s.2.2 : Nat) : Int) + (3 : Int) ^ j * s.1,
      s.2.1, s.2.2)
  | Op.Ri j, s => (s.1 - ((2 ^ s.2.1 * 3 ^ s.2.2 : Nat) : Int), s.2.1, s.2.2 + j)
def bFold : List Op → Int × Nat × Nat → Int × Nat × Nat
  | [], s => s
  | op :: rest, s => bFold rest (bStep op s)
def bVal (s : Int × Nat × Nat) : ℚ :=
  (s.1 : ℚ) / ((2 ^ s.2.1 * 3 ^ s.2.2 : Nat) : ℚ)
theorem opB_bVal (op : Op) (s : Int × Nat × Nat) :
    opB op (bVal s) = bVal (bStep op s) := by
  have h2 : (2 : ℚ) ^ s.2.1 ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3 : (3 : ℚ) ^ s.2.2 ≠ 0 := pow_ne_zero _ (by norm_num)
  cases op <;>
    simp only [opB, bVal, bStep, pow_add, pow_succ] <;>
    push_cast <;> field_simp <;> ring
theorem affB_bFold : ∀ (w : List Op) (a : ℚ) (s : Int × Nat × Nat),
    affB w a (bVal s) = bVal (bFold w s)
  | [], _, _ => rfl
  | op :: rest, a, s => by
      simp only [affB, bFold]
      rw [opB_bVal]
      exact affB_bFold rest (opA op * a) (bStep op s)
def stepOKInt (m n : Nat) : Op → Int × Int → Bool
  | Op.D, _ => true
  | Op.H, e => decide (1 ≤ e.1 + (m : Int) ∧ 0 ≤ e.2 + (n : Int))
  | Op.O, e => decide (1 ≤ e.1 + (m : Int) ∧ 0 ≤ e.2 + (n : Int))
  | Op.Oi, e => decide (0 ≤ e.1 + (m : Int) ∧ 1 ≤ e.2 + (n : Int))
  | Op.R _, e => decide (0 ≤ e.1 + (m : Int) ∧ 1 ≤ e.2 + (n : Int))
  | Op.Ri j, e => decide (0 ≤ e.1 + (m : Int) ∧ (j : Int) + 1 ≤ e.2 + (n : Int))
def invOKInt (m n : Nat) : List Op → Int × Int → Bool
  | [], _ => true
  | op :: rest, e => stepOKInt m n op e && invOKInt m n rest (expStep e op)
theorem stepOK_aux {m n : Nat} {op : Op} {e : Int × Int}
    (hE1 : 0 ≤ e.1 + (m : Int)) (hE2 : 0 ≤ e.2 + (n : Int))
    (hmod : ((2 ^ (e.1 + (m : Int)).toNat *
        3 ^ (e.2 + (n : Int)).toNat : Nat) : Int) % opMod op = 0) :
    stepOK (((2 ^ m * 3 ^ n : Nat) : Int)) op
      ((2 : ℚ) ^ e.1 * (3 : ℚ) ^ e.2) = true := by
  have hval : ((2 : ℚ) ^ e.1 * (3 : ℚ) ^ e.2) *
        ((((2 ^ m * 3 ^ n : Nat) : Int)) : ℚ) =
      ((2 ^ (e.1 + (m : Int)).toNat *
        3 ^ (e.2 + (n : Int)).toNat : Nat) : ℚ) := by
    have e1 : e.1 + (m : Int) = ((e.1 + (m : Int)).toNat : Int) :=
      (Int.toNat_of_nonneg hE1).symm
    have e2 : e.2 + (n : Int) = ((e.2 + (n : Int)).toNat : Int) :=
      (Int.toNat_of_nonneg hE2).symm
    push_cast
    rw [mul_mul_mul_comm, ← zpow_natCast (2 : ℚ) m, ← zpow_natCast (3 : ℚ) n,
      ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),
      ← zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0), e1, e2,
      zpow_natCast, zpow_natCast]
    simp only [Int.toNat_natCast]
  cases op
  · rfl
  all_goals
    simp only [stepOK, Bool.and_eq_true, beq_iff_eq]
    rw [hval]
    simp only [opMod] at hmod
    constructor
    · exact Rat.den_natCast _
    · simp only [opMod]
      exact hmod
theorem num_mod_two {a b : Nat} (ha : 1 ≤ a) :
    ((2 ^ a * 3 ^ b : Nat) : Int) % 2 = 0 := by
  have hnum : ((2 ^ a * 3 ^ b : Nat) : Int) =
      ((2 ^ (a - 1) * 3 ^ b : Nat) : Int) * 2 := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
    push_cast; ring
  rw [hnum]; exact Int.mul_emod_left _ _
theorem num_mod_three {a b : Nat} (hb : 1 ≤ b) :
    ((2 ^ a * 3 ^ b : Nat) : Int) % 3 = 0 := by
  have hnum : ((2 ^ a * 3 ^ b : Nat) : Int) =
      ((2 ^ a * 3 ^ (b - 1) : Nat) : Int) * 3 := by
    conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
    push_cast; ring
  rw [hnum]; exact Int.mul_emod_left _ _
theorem stepOK_of_int {m n : Nat} (op : Op) (e : Int × Int)
    (h : stepOKInt m n op e = true) :
    stepOK (((2 ^ m * 3 ^ n : Nat) : Int)) op
      ((2 : ℚ) ^ e.1 * (3 : ℚ) ^ e.2) = true := by
  cases op with
  | D => rfl
  | H =>
      obtain ⟨h1, h2⟩ : 1 ≤ e.1 + (m : Int) ∧ 0 ≤ e.2 + (n : Int) :=
        of_decide_eq_true h
      refine stepOK_aux (by omega) h2 ?_
      simp only [opMod]
      exact num_mod_two (by omega)
  | O =>
      obtain ⟨h1, h2⟩ : 1 ≤ e.1 + (m : Int) ∧ 0 ≤ e.2 + (n : Int) :=
        of_decide_eq_true h
      refine stepOK_aux (by omega) h2 ?_
      simp only [opMod]
      exact num_mod_two (by omega)
  | Oi =>
      obtain ⟨h1, h2⟩ : 0 ≤ e.1 + (m : Int) ∧ 1 ≤ e.2 + (n : Int) :=
        of_decide_eq_true h
      refine stepOK_aux h1 (by omega) ?_
      simp only [opMod]
      exact num_mod_three (by omega)
  | R j =>
      obtain ⟨h1, h2⟩ : 0 ≤ e.1 + (m : Int) ∧ 1 ≤ e.2 + (n : Int) :=
        of_decide_eq_true h
      refine stepOK_aux h1 (by omega) ?_
      simp only [opMod]
      exact num_mod_three (by omega)
  | Ri j =>
      obtain ⟨h1, h2⟩ : 0 ≤ e.1 + (m : Int) ∧ (j : Int) + 1 ≤ e.2 + (n : Int) :=
        of_decide_eq_true h
      refine stepOK_aux h1 (by omega) ?_
      simp only [opMod]
      have hb : j + 1 ≤ (e.2 + (n : Int)).toNat := by omega
      have hnum : ((2 ^ (e.1 + (m : Int)).toNat *
            3 ^ (e.2 + (n : Int)).toNat : Nat) : Int) =
          ((2 ^ (e.1 + (m : Int)).toNat *
            3 ^ ((e.2 + (n : Int)).toNat - (j + 1)) : Nat) : Int) *
            (3 : Int) ^ (j + 1) := by
        conv_lhs => rw [show (e.2 + (n : Int)).toNat =
          ((e.2 + (n : Int)).toNat - (j + 1)) + (j + 1) by omega, pow_add]
        push_cast
        ring
      rw [hnum]
      exact Int.mul_emod_left _ _
theorem invOK_of_int {m n : Nat} : ∀ (w : List Op) (e : Int × Int) (b : ℚ),
    invOKInt m n w e = true →
    invOK (((2 ^ m * 3 ^ n : Nat) : Int)) w
      ((2 : ℚ) ^ e.1 * (3 : ℚ) ^ e.2) b = true
  | [], _, _, _ => rfl
  | op :: rest, e, b, h => by
      simp only [invOKInt, Bool.and_eq_true] at h
      simp only [invOK, Bool.and_eq_true]
      refine ⟨stepOK_of_int op e h.1, ?_⟩
      rw [opA_mul_exp]
      exact invOK_of_int rest (expStep e op) (opB op b) h.2
def intCheck (t : Template) : Bool :=
  expFold t.seq (0, 0) == (0, 6) &&
  (bFold t.seq (0, 0, 0)).1 ==
    ((2 ^ (bFold t.seq (0, 0, 0)).2.1 *
      3 ^ (bFold t.seq (0, 0, 0)).2.2 : Nat) : Int) &&
  invOKInt 13 6 t.seq (0, 0) &&
  invOKInt t.A t.B t.seq (0, 0) &&
  t.A ≤ 13 && t.B ≤ 6 && t.res.all (fun r => r < t.p)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem templates_check : templates.all (fun t =>
    affA t.seq 1 == 729 && affB t.seq 1 0 == 1 &&
    invOK (L : ℤ) t.seq 1 0 && invOK (t.p : ℤ) t.seq 1 0 &&
    t.A ≤ 13 && t.B ≤ 6 && t.res.all (fun r => r < t.p)) = true := by
  have hInt : templates.all intCheck = true := by decide
  rw [List.all_eq_true] at hInt ⊢
  intro t ht
  have h := hInt t ht
  unfold intCheck at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have hexp := h.1.1.1.1.1.1
  have hb := h.1.1.1.1.1.2
  have hinvL := h.1.1.1.1.2
  have hinvP := h.1.1.1.2
  have hA := h.1.1.2
  have hB := h.1.2
  have hres := h.2
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, hA⟩, hB⟩, hres⟩
  · have h1 := affA_expFold t.seq (0, 0)
    rw [hexp] at h1
    have h2 : affA t.seq 1 = 3 ^ 6 := by simpa using h1
    rw [h2]
    norm_num
  · have h1 := affB_bFold t.seq 1 (0, 0, 0)
    rw [show bVal (0, 0, 0) = 0 by simp [bVal]] at h1
    refine h1.trans ?_
    unfold bVal
    rw [hb]
    push_cast
    exact div_self (by positivity)
  · have h1 := invOK_of_int t.seq (0, 0) 0 hinvL
    have hL : (L : Int) = ((2 ^ 13 * 3 ^ 6 : Nat) : Int) := by norm_num [L]
    rw [hL]
    simpa using h1
  · have h1 := invOK_of_int t.seq (0, 0) 0 hinvP
    simpa [Template.p] using h1
theorem template_affine {t : Template} (ht : t ∈ templates) (y : ℚ) :
    evalQ t.seq y = 729 * y + 1 := by
  have h := List.all_eq_true.mp templates_check t ht
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have h1 : (1 : ℚ) * y + 0 = y := by ring
  have := evalQ_affine t.seq 1 0 y
  rw [h1, h.1.1.1.1.1.1, h.1.1.1.1.1.2] at this
  exact this
theorem template_invOK_p {t : Template} (ht : t ∈ templates) :
    invOK (t.p : ℤ) t.seq 1 0 = true := by
  have h := List.all_eq_true.mp templates_check t ht
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.2
theorem template_bounds {t : Template} (ht : t ∈ templates) :
    t.A ≤ 13 ∧ t.B ≤ 6 ∧ ∀ r ∈ t.res, r < t.p := by
  have h := List.all_eq_true.mp templates_check t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1.2, h.1.2, fun r hr =>
    of_decide_eq_true (List.all_eq_true.mp h.2 r hr)⟩
end CollatzConjecture.Tranche66R6Cover
