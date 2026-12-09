import Collatz.Community.Ledger.BinaryAlphabetCounting
import Collatz.Ledger.CycleSuffix

namespace CollatzConjecture.BinaryAlphabet

/-- No phase repetition is allowed: the supplied word is a primitive cyclic word. -/
def PrimitiveRotations (w : List ℕ) : Prop :=
  Function.Injective (fun i : Fin w.length => w.rotate i.val)

def phaseRoot (w : List ℕ) (i : Fin w.length) : ℚ := cycleRoot (w.rotate i.val)
def phaseHeight (w : List ℕ) (i : Fin w.length) : ℕ := (phaseRoot w i).num.toNat
def phaseExponent (w : List ℕ) (i : Fin w.length) : ℕ := (w.rotate i.val).headD 0

theorem rotate_finRotate (w : List ℕ) (i : Fin w.length) :
    w.rotate ((finRotate w.length) i).val = (w.rotate i.val).rotate 1 := by
  have hiLt := i.isLt
  letI : NeZero w.length := ⟨by omega⟩
  have hi : ((finRotate w.length) i).val = (i.val + 1) % w.length := by
    simp [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod]
  rw [hi, List.rotate_mod, List.rotate_rotate]

theorem rotate_one_cons (a : ℕ) (u : List ℕ) : (a :: u).rotate 1 = u ++ [a] := by
  cases u with
  | nil => simp
  | cons b u =>
    have hlen : 1 < (a :: b :: u).length := by simp
    simp [List.rotate_eq_drop_append_take_mod, Nat.mod_eq_of_lt hlen]

theorem phaseRoot_pos (w : List ℕ) (hd : 0 < cycleDenominator w) (i : Fin w.length) :
    0 < phaseRoot w i := by
  have hiLt := i.isLt
  have hw : w.rotate i.val ≠ [] := by
    intro he
    have := congrArg List.length he
    simp only [List.length_rotate, List.length_nil] at this
    omega
  have hnum := wordNumerator_pos hw
  have hden : 0 < cycleDenominator (w.rotate i.val) := by
    rw [cycleDenominator_list_rotate]; exact hd
  unfold phaseRoot cycleRoot
  exact div_pos (by exact_mod_cast hnum) (by exact_mod_cast hden)

theorem phaseHeight_pos (w : List ℕ) (hd : 0 < cycleDenominator w) (i : Fin w.length) :
    0 < phaseHeight w i := by
  have hnum := Rat.num_pos.mpr (phaseRoot_pos w hd i)
  unfold phaseHeight
  omega

theorem phaseHeight_cast (w : List ℕ) (hd : 0 < cycleDenominator w) (i : Fin w.length) :
    (phaseHeight w i : ℚ) = ((phaseRoot w i).num : ℚ) := by
  have hnum := (Rat.num_pos.mpr (phaseRoot_pos w hd i)).le
  unfold phaseHeight
  exact_mod_cast (Int.natCast_toNat_eq_self.mpr hnum)

theorem den_mul_phaseRoot (w : List ℕ) (hd : 0 < cycleDenominator w) (i : Fin w.length) :
    ((cycleRoot w).den : ℚ) * phaseRoot w i = (phaseHeight w i : ℚ) := by
  have h := Rat.mul_den_eq_num (phaseRoot w i)
  have hden : (phaseRoot w i).den = (cycleRoot w).den := cycleRoot_den_list_rotate w i.val hd
  rw [hden] at h
  rw [phaseHeight_cast w hd i]
  simpa only [mul_comm] using h

theorem phaseRoot_edge (w : List ℕ) (hd : 0 < cycleDenominator w) (i : Fin w.length) :
    (2 : ℚ) ^ phaseExponent w i * phaseRoot w ((finRotate w.length) i) =
      3 * phaseRoot w i + 1 := by
  have hiLt := i.isLt
  have hw : w.rotate i.val ≠ [] := by
    intro he
    have := congrArg List.length he
    simp only [List.length_rotate, List.length_nil] at this
    omega
  cases he : w.rotate i.val with
  | nil => exact (hw he).elim
  | cons a u =>
    have hd' : cycleDenominator (a :: u) ≠ 0 := by
      rw [← he, cycleDenominator_list_rotate]
      exact hd.ne'
    have hnext : w.rotate ((finRotate w.length) i).val = u ++ [a] := by
      rw [rotate_finRotate, he, rotate_one_cons]
    simpa only [phaseExponent, phaseRoot, he, hnext, List.headD_cons] using cycleRoot_rotate a u hd'

theorem phaseHeight_edge (w : List ℕ) (hd : 0 < cycleDenominator w) (i : Fin w.length) :
    2 ^ phaseExponent w i * phaseHeight w ((finRotate w.length) i) =
      3 * phaseHeight w i + (cycleRoot w).den := by
  have he := phaseRoot_edge w hd i
  have hs : (2 : ℚ) ^ phaseExponent w i * (phaseHeight w ((finRotate w.length) i) : ℚ) =
      3 * (phaseHeight w i : ℚ) + ((cycleRoot w).den : ℚ) := by
    rw [← den_mul_phaseRoot w hd ((finRotate w.length) i), ← den_mul_phaseRoot w hd i]
    linear_combination ((cycleRoot w).den : ℚ) * he
  exact_mod_cast hs

theorem phaseExponent_binary (w : List ℕ) (ha : ∀ a ∈ w, a = 1 ∨ a = 2)
    (i : Fin w.length) : phaseExponent w i = 1 ∨ phaseExponent w i = 2 := by
  have hiLt := i.isLt
  have hw : w.rotate i.val ≠ [] := by
    intro he
    have := congrArg List.length he
    simp only [List.length_rotate, List.length_nil] at this
    omega
  cases he : w.rotate i.val with
  | nil => exact (hw he).elim
  | cons a u =>
    have hm : a ∈ w := List.mem_rotate.mp (by rw [he]; simp)
    simpa only [phaseExponent, he, List.headD_cons] using ha a hm

theorem phaseHeight_injective (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hpos : ∀ a ∈ w, 0 < a) (hp : PrimitiveRotations w) :
    Function.Injective (phaseHeight w) := by
  intro i j he
  have hi := den_mul_phaseRoot w hd i
  have hj := den_mul_phaseRoot w hd j
  have hden : ((cycleRoot w).den : ℚ) ≠ 0 := by
    exact_mod_cast (Rat.den_pos (cycleRoot w)).ne'
  have hr : phaseRoot w i = phaseRoot w j := by
    apply mul_left_cancel₀ hden
    rw [hi, hj, he]
  have hdq : (cycleDenominator w : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hrat : (wordNumerator (w.rotate i.val) : ℚ) / (cycleDenominator w : ℚ) =
      (wordNumerator (w.rotate j.val) : ℚ) / (cycleDenominator w : ℚ) := by
    simpa only [phaseRoot, cycleRoot, cycleDenominator_list_rotate] using hr
  have hnum : wordNumerator (w.rotate i.val) = wordNumerator (w.rotate j.val) := by
    exact_mod_cast ((div_left_inj₀ hdq).mp hrat)
  apply hp
  exact eq_of_wordNumerator_eq (by simp)
    (((List.rotate_perm w i.val).sum_eq).trans (List.rotate_perm w j.val).sum_eq.symm)
    (fun a ha => hpos a (List.mem_rotate.mp ha))
    (fun a ha => hpos a (List.mem_rotate.mp ha)) hnum

/-- The {1,2}-alphabet estimate for a primitive positive rational cycle.
The denominator is the common reduced denominator, not the unreduced signed difference.
Any upper bound M for the rotated roots suffices, including their maximum. -/
theorem primitive_binary_cycle_bound (w : List ℕ)
    (hd : 0 < cycleDenominator w) (ha : ∀ a ∈ w, a = 1 ∨ a = 2)
    (hp : PrimitiveRotations w) (M : ℝ)
    (hM : ∀ i : Fin w.length, (phaseRoot w i : ℝ) ≤ M) :
    ((w.length : ℝ) / 2) ^ alphabetExponent ≤ ((cycleRoot w).den : ℝ) * M := by
  classical
  have hw : 0 < w.length := by
    by_contra! he
    have hn : w = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hn, cycleDenominator] at hd
  let i₀ : Fin w.length := ⟨0, hw⟩
  let Y : ℕ := Finset.univ.sup (phaseHeight w)
  have hb : ∀ i, phaseHeight w i ≤ Y := by
    intro i
    exact Finset.le_sup (Finset.mem_univ i)
  have hY : 0 < Y := (phaseHeight_pos w hd i₀).trans_le (hb i₀)
  have hpos : ∀ a ∈ w, 0 < a := by
    intro a ham
    rcases ha a ham with he | he <;> omega
  have hcount := binary_cycle_height_bound (finRotate w.length) (phaseExponent w) (phaseHeight w)
    (cycleRoot w).den Y (phaseExponent_binary w ha) (phaseHeight_edge w hd)
    (phaseHeight_injective w hd hpos hp) hb hY
  have hmain : ((w.length : ℝ) / 2) ^ alphabetExponent ≤ (Y : ℝ) := by
    simpa using hcount
  obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset (Fin w.length)) ⟨i₀, Finset.mem_univ i₀⟩ (phaseHeight w)
  have hdreal : (0 : ℝ) ≤ ((cycleRoot w).den : ℝ) := by positivity
  have hscaled : ((cycleRoot w).den : ℝ) * (phaseRoot w i : ℝ) = (phaseHeight w i : ℝ) := by
    exact_mod_cast den_mul_phaseRoot w hd i
  calc
    ((w.length : ℝ) / 2) ^ alphabetExponent ≤ (Y : ℝ) := hmain
    _ = (phaseHeight w i : ℝ) := by rw [show Y = phaseHeight w i from hmax]
    _ = ((cycleRoot w).den : ℝ) * (phaseRoot w i : ℝ) := hscaled.symm
    _ ≤ ((cycleRoot w).den : ℝ) * M := mul_le_mul_of_nonneg_left (hM i) hdreal

#print axioms phaseHeight_injective
#print axioms phaseHeight_edge
#print axioms primitive_binary_cycle_bound

end CollatzConjecture.BinaryAlphabet
