import Collatz.Ledger.CycleComparison
import Collatz.Community.Ledger.NearCriticalCounting
import Collatz.Community.Ledger.OneSidedShapes
import Collatz.Community.Ledger.OddStatePacking
import Collatz.Community.Ledger.CyclePackingFrontier

/-!
# Three cycle advances

HV12 near-critical matching obstruction; divisor-exact primitive reduction;
ninth-power actual odd-unit packing. These are partial cycle results.
The unrestricted cycle and divergence obligations remain open.
-/


namespace CollatzConjecture.NearCriticalWord

open scoped BigOperators

def exponentWord (k : ℕ) (ω : ZMod k → Bool) : List ℕ :=
  List.ofFn (fun i : Fin k => if ω (i.val : ZMod k) then 2 else 1)

theorem length_exponentWord (k : ℕ) (ω : ZMod k → Bool) :
    (exponentWord k ω).length = k := by simp [exponentWord]

theorem exponentWord_binary (k : ℕ) (ω : ZMod k → Bool) :
    ∀ a ∈ exponentWord k ω, a = 1 ∨ a = 2 := by
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  split <;> simp

theorem finEquiv_apply_nat (k : ℕ) [NeZero k] (i : Fin k) :
    (ZMod.finEquiv k) i = (i.val : ZMod k) := by
  cases k with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    apply Fin.ext
    change i.val = i.val % (n + 1)
    exact (Nat.mod_eq_of_lt i.isLt).symm

theorem sum_exponentWord (k : ℕ) [NeZero k] (ω : ZMod k → Bool) :
    (exponentWord k ω).sum = k + Set.ncard {i | ω i = true} := by
  classical
  have he : ∀ i : Fin k, (if ω (i.val : ZMod k) then 2 else 1 : ℕ) =
      1 + (if ω (i.val : ZMod k) then 1 else 0) := by
    intro i
    cases ω (i.val : ZMod k) <;> rfl
  unfold exponentWord
  rw [List.sum_ofFn]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  congr 1
  have hc : (∑ i : Fin k, if ω (i.val : ZMod k) then (1 : ℕ) else 0) =
      ∑ z : ZMod k, if ω z then (1 : ℕ) else 0 := by
    calc
      _ = ∑ i : Fin k, if ω ((ZMod.finEquiv k) i) then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [finEquiv_apply_nat]
      _ = _ := Equiv.sum_comp (ZMod.finEquiv k).toEquiv
        (fun z : ZMod k => if ω z then (1 : ℕ) else 0)
  rw [hc]
  have hset : {z : ZMod k | ω z = true} =
      ((Finset.univ.filter (fun z : ZMod k => ω z = true)) : Set (ZMod k)) := by
    ext z
    simp
  rw [hset, Set.ncard_coe_finset]
  simp

theorem rotate_get (k : ℕ) [NeZero k] (ω : ZMod k → Bool)
    (i : Fin k) (t : ℕ) (ht : t < k) :
    ((exponentWord k ω).rotate i.val)[t]? =
      some (if ω ((i.val : ZMod k) + (t : ZMod k)) then 2 else 1) := by
  rw [List.getElem?_rotate (by simpa only [length_exponentWord] using ht)]
  simp [exponentWord, Nat.mod_lt _ (NeZero.pos k), Nat.cast_add, add_comm]

theorem prefix_injective_of_blocks (k L : ℕ) [NeZero k] (hL : L ≤ k)
    (ω : ZMod k → Bool)
    (hw : Function.Injective (fun i : ZMod k =>
      fun t : Fin L => ω (i + (t.val : ZMod k)))) :
    Function.Injective (fun i : Fin k => ((exponentWord k ω).rotate i.val).take L) := by
  intro i j hij
  have hb : (i.val : ZMod k) = (j.val : ZMod k) := by
    apply hw
    funext t
    have he := congrArg (fun l : List ℕ => l[t.val]?) hij
    rw [List.getElem?_take_of_lt t.isLt, List.getElem?_take_of_lt t.isLt,
      rotate_get k ω i t.val (by omega), rotate_get k ω j t.val (by omega)] at he
    have he' := Option.some.inj he
    cases hi : ω ((i.val : ZMod k) + (t.val : ZMod k)) <;>
      cases hj : ω ((j.val : ZMod k) + (t.val : ZMod k)) <;> simp_all
  have hv := congrArg ZMod.val hb
  rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at hv
  exact Fin.ext hv

theorem rotations_injective_of_blocks (k L : ℕ) [NeZero k] (hL : L ≤ k)
    (ω : ZMod k → Bool)
    (hw : Function.Injective (fun i : ZMod k =>
      fun t : Fin L => ω (i + (t.val : ZMod k)))) :
    Function.Injective (fun i : Fin (exponentWord k ω).length =>
      (exponentWord k ω).rotate i.val) := by
  intro i j hij
  let i' : Fin k := ⟨i.val, by simpa only [length_exponentWord] using i.isLt⟩
  let j' : Fin k := ⟨j.val, by simpa only [length_exponentWord] using j.isLt⟩
  have he : i' = j' := prefix_injective_of_blocks k L hL ω hw
    (congrArg (List.take L) hij)
  exact Fin.ext (congrArg (fun x : Fin k => x.val) he)

#print axioms sum_exponentWord
#print axioms prefix_injective_of_blocks
#print axioms rotations_injective_of_blocks


theorem prefix_injective_length (k L : ℕ) [NeZero k] (hL : L ≤ k)
    (ω : ZMod k → Bool)
    (hw : Function.Injective (fun i : ZMod k =>
      fun t : Fin L => ω (i + (t.val : ZMod k)))) :
    Function.Injective (fun i : Fin (exponentWord k ω).length =>
      ((exponentWord k ω).rotate i.val).take L) := by
  intro i j hij
  let i' : Fin k := ⟨i.val, by simpa only [length_exponentWord] using i.isLt⟩
  let j' : Fin k := ⟨j.val, by simpa only [length_exponentWord] using j.isLt⟩
  have he : i' = j' := prefix_injective_of_blocks k L hL ω hw hij
  exact Fin.ext (congrArg (fun x : Fin k => x.val) he)


end CollatzConjecture.NearCriticalWord


namespace CollatzConjecture.NearCriticalGeometry

noncomputable def defect (k s : ℕ) : ℝ :=
  (s : ℝ) * Real.log 2 - k * Real.log 3

theorem exp_defect (k s : ℕ) :
    Real.exp (defect k s) = (2 : ℝ) ^ s / (3 : ℝ) ^ k := by
  rw [defect, Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log (by norm_num), Real.exp_log (by norm_num)]

theorem positive_power_gap (k s : ℕ) (h : 0 < defect k s) :
    (3 : ℝ) ^ k < 2 ^ s := by
  have he := Real.one_lt_exp_iff.mpr h
  rw [exp_defect] at he
  simpa only [one_mul] using (lt_div_iff₀ (by positivity : (0 : ℝ) < 3 ^ k)).mp he

theorem exp_defect_small (k s : ℕ) (hk : 2 ≤ k) (hpos : 0 < defect k s)
    (hgap : defect k s ≤ Real.log 2 / k) :
    Real.exp (defect k s) - 1 ≤ 2 / (k : ℝ) := by
  have hkQ : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk2Q : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hd : defect k s ≤ 1 / (k : ℝ) :=
    hgap.trans (div_le_div_of_nonneg_right hlog hkQ.le)
  have hhalf : defect k s ≤ 1 / 2 :=
    hd.trans (one_div_le_one_div_of_le (by norm_num) hk2Q)
  have he := Real.exp_bound_div_one_sub_of_interval hpos.le (by linarith : defect k s < 1)
  have hclear : Real.exp (defect k s) * (1 - defect k s) ≤ 1 :=
    (le_div_iff₀ (by linarith)).mp he
  have he0 := Real.exp_pos (defect k s)
  have he2 : Real.exp (defect k s) ≤ 2 := by nlinarith
  have hlin : Real.exp (defect k s) - 1 ≤ 2 * defect k s := by nlinarith
  calc
    _ ≤ 2 * defect k s := hlin
    _ ≤ 2 * (1 / (k : ℝ)) := by gcongr
    _ = _ := by ring

theorem denominator_lt_three_pow (k s : ℕ) (hk : 2 ≤ k)
    (hgap : defect k s ≤ Real.log 2 / k) :
    (2 : ℝ) ^ s - 3 ^ k < 3 ^ k := by
  have hkQ : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hd : defect k s < Real.log 2 := hgap.trans_lt (div_lt_self hlog hkQ)
  have he : Real.exp (defect k s) < 2 := by
    have h := Real.exp_lt_exp.mpr hd
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
    exact h
  rw [exp_defect] at he
  have hc := (div_lt_iff₀ (by positivity : (0 : ℝ) < 3 ^ k)).mp he
  linarith

theorem numerator_height_bound (k s N : ℕ) (hk : 2 ≤ k)
    (hpos : 0 < defect k s) (hgap : defect k s ≤ Real.log 2 / k)
    (hN : 3 ^ (k - 1) ≤ N) :
    (k : ℝ) / 6 ≤ (N : ℝ) / ((2 : ℝ) ^ s - 3 ^ k) := by
  have hkQ : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hD : (0 : ℝ) < (2 : ℝ) ^ s - 3 ^ k := sub_pos.mpr (positive_power_gap k s hpos)
  have he : (2 : ℝ) ^ s - 3 ^ k = 3 ^ k * (Real.exp (defect k s) - 1) := by
    rw [exp_defect]
    field_simp
  have hsmall := (le_div_iff₀ hkQ).mp (exp_defect_small k s hk hpos hgap)
  have hmul := mul_le_mul_of_nonneg_left hsmall
    (show (0 : ℝ) ≤ 3 ^ k by positivity)
  have hmul' : ((2 : ℝ) ^ s - 3 ^ k) * k ≤ 2 * 3 ^ k := by
    rw [he]
    nlinarith only [hmul]
  have hNQ : (3 : ℝ) ^ (k - 1) ≤ N := by exact_mod_cast hN
  have hpow : (3 : ℝ) ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [pow_succ]
    ring
  have hN3 : (3 : ℝ) ^ k ≤ 3 * N := by rw [hpow]; linarith
  apply (le_div_iff₀ hD).mpr
  nlinarith only [hmul', hN3]

theorem three_pow_lt_dyadic (h E : ℕ) (hE : 2 * h < E) :
    (3 : ℕ) ^ h < 2 ^ E := by
  calc
    _ ≤ 4 ^ h := by gcongr; omega
    _ = 2 ^ (2 * h) := by rw [pow_mul]; rfl
    _ < _ := Nat.pow_lt_pow_right (by decide) hE

theorem suffix_cost_gt_three_pow (k s h uSum : ℕ)
    (hh : h ≤ k) (hprefix : s ≤ 2 * h + uSum) (hshort : 3 * h < s - k) :
    (3 : ℕ) ^ k < 2 ^ (uSum - (k - h)) * 3 ^ (k - h) := by
  have hE : 2 * h < uSum - (k - h) := by omega
  have hp := three_pow_lt_dyadic h (uSum - (k - h)) hE
  calc
    _ = 3 ^ h * 3 ^ (k - h) := by rw [← pow_add, Nat.add_sub_of_le hh]
    _ < _ := Nat.mul_lt_mul_of_pos_right hp (by positivity)

theorem coarse_suffix_cost_gt_three_pow (k s h : ℕ)
    (hh : h ≤ k) (hshort : 3 * h < s - k) :
    (3 : ℕ) ^ k < 2 ^ (s - k) * 3 ^ (k - h) := by
  have hp := three_pow_lt_dyadic h (s - k) (by omega)
  calc
    _ = 3 ^ h * 3 ^ (k - h) := by rw [← pow_add, Nat.add_sub_of_le hh]
    _ < _ := Nat.mul_lt_mul_of_pos_right hp (by positivity)

#print axioms numerator_height_bound
#print axioms suffix_cost_gt_three_pow
#print axioms coarse_suffix_cost_gt_three_pow

end CollatzConjecture.NearCriticalGeometry


namespace CollatzConjecture.NearCriticalFamily

open NearCriticalWord NearCriticalGeometry NearCriticalCounting OneSidedShapes

theorem numerator_ge_first (w : List ℕ) (hw : w ≠ []) :
    3 ^ (w.length - 1) ≤ wordNumerator w := by
  cases w with
  | nil => contradiction
  | cons a u =>
    simp only [List.length_cons, Nat.add_sub_cancel, wordNumerator]
    omega

theorem denominator_positive (w : List ℕ)
    (hpos : 0 < defect w.length w.sum) : 0 < cycleDenominator w := by
  have h := positive_power_gap w.length w.sum hpos
  unfold cycleDenominator
  exact_mod_cast (sub_pos.mpr h)

theorem root_height (w : List ℕ) (hk : 2 ≤ w.length)
    (hpos : 0 < defect w.length w.sum)
    (hgap : defect w.length w.sum ≤ Real.log 2 / w.length) :
    (w.length : ℝ) / 6 ≤ (cycleRoot w : ℝ) := by
  have hw : w ≠ [] := by intro he; simp [he] at hk
  have h := numerator_height_bound w.length w.sum (wordNumerator w) hk hpos hgap
    (numerator_ge_first w hw)
  unfold cycleRoot cycleDenominator
  push_cast
  exact h

theorem rotated_root_height (w : List ℕ) (hk : 2 ≤ w.length)
    (hpos : 0 < defect w.length w.sum)
    (hgap : defect w.length w.sum ≤ Real.log 2 / w.length) (j : ℕ) :
    (w.length : ℝ) / 6 ≤ (cycleRoot (w.rotate j) : ℝ) := by
  have hlen : (w.rotate j).length = w.length := List.length_rotate w j
  have hsum : (w.rotate j).sum = w.sum := (List.rotate_perm w j).sum_eq
  have h := root_height (w.rotate j) (by simpa only [hlen] using hk)
    (by simpa only [hlen, hsum] using hpos) (by simpa only [hlen, hsum] using hgap)
  simpa only [hlen] using h

theorem nat_denominator_lt_three_pow (w : List ℕ) (hk : 2 ≤ w.length)
    (hpos : 0 < defect w.length w.sum)
    (hgap : defect w.length w.sum ≤ Real.log 2 / w.length) :
    cycleDenominatorNat w < 3 ^ w.length := by
  have h := denominator_lt_three_pow w.length w.sum hk hgap
  have hnat : 2 ^ w.sum < 2 * 3 ^ w.length := by
    exact_mod_cast (show (2 : ℝ) ^ w.sum < 2 * 3 ^ w.length by linarith)
  have hadd := cycleDenominatorNat_add w (denominator_positive w hpos)
  omega

theorem binary_sum_le (w : List ℕ) (hw : ∀ a ∈ w, a = 1 ∨ a = 2) :
    w.sum ≤ 2 * w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ha := hw a (by simp)
    have ht := ih (fun b hb => hw b (List.mem_cons_of_mem a hb))
    simp only [List.length_cons, List.sum_cons]
    omega

theorem suffix_screens_fail (w p u : List ℕ)
    (hw : ∀ a ∈ w, a = 1 ∨ a = 2) (hsplit : w = p ++ u)
    (hk : 2 ≤ w.length) (hpos : 0 < defect w.length w.sum)
    (hgap : defect w.length w.sum ≤ Real.log 2 / w.length)
    (hshort : 3 * p.length < w.sum - w.length) :
    cycleDenominatorNat w < 2 ^ (u.sum - u.length) * 3 ^ u.length ∧
      cycleDenominatorNat w < 2 ^ (w.sum - w.length) * 3 ^ u.length := by
  have hplen : p.length ≤ w.length := by rw [hsplit, List.length_append]; omega
  have hU : w.length - p.length = u.length := by rw [hsplit, List.length_append]; omega
  have hpbin : ∀ a ∈ p, a = 1 ∨ a = 2 := by
    intro a ha
    apply hw a
    rw [hsplit]
    exact List.mem_append_left u ha
  have hpsum := binary_sum_le p hpbin
  have hprefix : w.sum ≤ 2 * p.length + u.sum := by
    rw [hsplit, List.sum_append]
    omega
  have hsharp := suffix_cost_gt_three_pow w.length w.sum p.length u.sum hplen hprefix hshort
  have hcoarse := coarse_suffix_cost_gt_three_pow w.length w.sum p.length hplen hshort
  rw [hU] at hsharp hcoarse
  have hD := nat_denominator_lt_three_pow w hk hpos hgap
  exact ⟨hD.trans hsharp, hD.trans hcoarse⟩

theorem log_margin (t : ℕ) (ht : 13 ≤ t) : 288 * t < 2 ^ (t - 1) := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have he : 2 ^ (t + 1 - 1) = 2 * 2 ^ (t - 1) := by
      rw [show t + 1 - 1 = (t - 1) + 1 by omega, pow_succ]
      omega
    rw [he]
    omega

theorem prefix_budget (k m : ℕ) (hk : 4096 ≤ k) (hm : k ≤ 3 * m) :
    3 * blockLength k < m := by
  have hk0 : k ≠ 0 := by omega
  have hlog : 12 ≤ Nat.log2 k := (Nat.le_log2 hk0).mpr (by norm_num; exact hk)
  have hp : 2 ^ Nat.log2 k ≤ k := by
    rw [Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self 2 hk0
  have hmargin := log_margin (collisionScale k) (by dsimp [collisionScale]; omega)
  have he : collisionScale k - 1 = Nat.log2 k := by simp [collisionScale]
  rw [he] at hmargin
  dsimp [blockLength]
  omega

theorem blockLength_real_bound (k : ℕ) (hk : 2 ≤ k) :
    (blockLength k : ℝ) ≤ (64 / Real.log 2) * Real.log k := by
  have hk0 : k ≠ 0 := by omega
  have hp : (2 : ℝ) ^ Nat.log2 k ≤ k := by
    exact_mod_cast (by
      rw [Nat.log2_eq_log_two]
      exact Nat.pow_log_le_self 2 hk0 : 2 ^ Nat.log2 k ≤ k)
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ Nat.log2 k) hp
  rw [Real.log_pow] at hlog
  have hlogk : Real.log 2 ≤ Real.log k :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hk)
  simp only [blockLength, collisionScale, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
    Nat.cast_one]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ log_two_pos).mpr
  nlinarith

#print axioms rotated_root_height
#print axioms suffix_screens_fail
#print axioms prefix_budget
#print axioms blockLength_real_bound


structure Adversarial (w : List ℕ) : Prop where
  length_large : 4096 ≤ w.length
  binary : ∀ a ∈ w, a = 1 ∨ a = 2
  primitive : Function.Injective (fun i : Fin w.length => w.rotate i.val)
  coprime_shape : w.length.Coprime w.sum
  sum_range : w.length < w.sum ∧ w.sum < 2 * w.length
  composition : w.length ≤ 3 * (w.sum - w.length) ∧ 3 * (w.sum - w.length) ≤ 2 * w.length
  denominator_pos : 0 < cycleDenominator w
  defect_pos : 0 < defect w.length w.sum
  defect_small : defect w.length w.sum ≤ Real.log 2 / w.length
  high_phases : ∀ j : ℕ, (w.length : ℝ) / 6 ≤ (cycleRoot (w.rotate j) : ℝ)
  prefix_injective : Function.Injective (fun i : Fin w.length =>
    (w.rotate i.val).take (blockLength w.length))
  suffix_fail : ∀ j : ℕ, ∀ p u : List ℕ, w.rotate j = p ++ u →
    p.length ≤ blockLength w.length →
    cycleDenominatorNat w < 2 ^ (u.sum - u.length) * 3 ^ u.length ∧
      cycleDenominatorNat w < 2 ^ (w.sum - w.length) * 3 ^ u.length

theorem exists_adversarial (N : ℕ) :
    ∃ w : List ℕ, N < w.length ∧ Adversarial w := by
  classical
  obtain ⟨k, s, hNk, hk512, hcop, hslo, hshi, hmlo, hmhi, hδpos, hδsmall⟩ :=
    exists_positive_shapes (max N 4096)
  have hk4096 : 4096 ≤ k := by omega
  let : NeZero k := ⟨by omega⟩
  obtain ⟨ω, hcount, hblocks⟩ :=
    exists_logarithmic_distinct_blocks k (s - k) hk512 hmlo hmhi
  let w := exponentWord k ω
  have hlen : w.length = k := length_exponentWord k ω
  have hsum : w.sum = s := by
    dsimp [w]
    rw [sum_exponentWord, hcount]
    omega
  have hpos : 0 < defect w.length w.sum := by
    simpa only [hlen, hsum, defect] using hδpos
  have hsmall : defect w.length w.sum ≤ Real.log 2 / w.length := by
    simpa only [hlen, hsum, defect] using hδsmall
  have hbin : ∀ a ∈ w, a = 1 ∨ a = 2 := exponentWord_binary k ω
  refine ⟨w, (by omega), {
    length_large := by omega
    binary := hbin
    primitive := rotations_injective_of_blocks k (blockLength k) (blockLength_le k hk512) ω hblocks
    coprime_shape := by simpa only [hlen, hsum] using hcop
    sum_range := by simpa only [hlen, hsum] using And.intro hslo hshi
    composition := by simpa only [hlen, hsum] using And.intro hmlo hmhi
    denominator_pos := denominator_positive w hpos
    defect_pos := hpos
    defect_small := hsmall
    high_phases := rotated_root_height w (by omega) hpos hsmall
    prefix_injective := ?_
    suffix_fail := ?_
  }⟩
  · simpa only [hlen] using
      prefix_injective_length k (blockLength k) (blockLength_le k hk512) ω hblocks
  · intro j p u hsplit hp
    have hvl : (w.rotate j).length = w.length := List.length_rotate w j
    have hvs : (w.rotate j).sum = w.sum := (List.rotate_perm w j).sum_eq
    have hvbin : ∀ a ∈ w.rotate j, a = 1 ∨ a = 2 :=
      fun a ha => hbin a (List.mem_rotate.mp ha)
    have hbudget : 3 * blockLength w.length < w.sum - w.length := by
      apply prefix_budget w.length (w.sum - w.length) (by omega)
      simpa only [hlen, hsum] using hmlo
    have hshort : 3 * p.length < (w.rotate j).sum - (w.rotate j).length := by
      rw [hvl, hvs]
      omega
    have hscreen := suffix_screens_fail (w.rotate j) p u hvbin hsplit
      (by omega) (by simpa only [hvl, hvs] using hpos)
      (by simpa only [hvl, hvs] using hsmall) hshort
    simpa only [cycleDenominatorNat, hvl, hvs] using hscreen

theorem matching_prefix_bound (w : List ℕ) (hw : Adversarial w)
    (i j : Fin w.length) (hij : i ≠ j) (L : ℕ)
    (hmatch : (w.rotate i.val).take L = (w.rotate j.val).take L) :
    L < blockLength w.length := by
  by_contra! hge
  have h := congrArg (List.take (blockLength w.length)) hmatch
  simp only [List.take_take, Nat.min_eq_left hge] at h
  exact hij (hw.prefix_injective h)

theorem matching_prefix_log_bound (w : List ℕ) (hw : Adversarial w)
    (i j : Fin w.length) (hij : i ≠ j) (L : ℕ)
    (hmatch : (w.rotate i.val).take L = (w.rotate j.val).take L) :
    (L : ℝ) < (64 / Real.log 2) * Real.log w.length := by
  have hL : (L : ℝ) < (blockLength w.length : ℝ) := by
    exact_mod_cast matching_prefix_bound w hw i j hij L hmatch
  exact hL.trans_le (blockLength_real_bound w.length (by have := hw.length_large; omega))

theorem survives_fixed_height_screen (B : ℕ) :
    ∃ w : List ℕ, Adversarial w ∧ ∀ j : ℕ, (B : ℝ) < (cycleRoot (w.rotate j) : ℝ) := by
  obtain ⟨w, hlen, hw⟩ := exists_adversarial (6 * B)
  refine ⟨w, hw, ?_⟩
  intro j
  have hlenQ : 6 * (B : ℝ) < w.length := by exact_mod_cast hlen
  exact (show (B : ℝ) < (w.length : ℝ) / 6 by linarith).trans_le (hw.high_phases j)

theorem suffix_trigger_forces_linear_prefix (w p u : List ℕ)
    (hw : Adversarial w) (hsplit : w = p ++ u)
    (htrigger : 2 ^ (u.sum - u.length) * 3 ^ u.length ≤ cycleDenominatorNat w ∨
      2 ^ (w.sum - w.length) * 3 ^ u.length ≤ cycleDenominatorNat w) :
    w.length ≤ 9 * p.length := by
  by_contra! hlt
  have hc := hw.composition.1
  have hshort : 3 * p.length < w.sum - w.length := by omega
  have hfail := suffix_screens_fail w p u hw.binary hsplit
    (by have := hw.length_large; omega) hw.defect_pos hw.defect_small hshort
  rcases htrigger with h | h
  · exact (not_lt_of_ge h) hfail.1
  · exact (not_lt_of_ge h) hfail.2

#print axioms exists_adversarial
#print axioms matching_prefix_log_bound
#print axioms survives_fixed_height_screen
#print axioms suffix_trigger_forces_linear_prefix


end CollatzConjecture.NearCriticalFamily




/-!
# Primitive representatives with divisor-exact periods

The least positive rotation period divides the original word length.  Applying
the already proved actual closed-prefix construction at that period preserves
the integral root, and length descent retains divisibility at every stage.
-/

namespace CollatzConjecture.DivisorPrimitiveReduction

open BinaryAlphabet PrimitiveCycleReduction

theorem rotate_mul_of_period (w : List ℕ) (p : ℕ) (hp : w.rotate p = w)
    (m : ℕ) : w.rotate (p * m) = w := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, ← List.rotate_rotate, ih, hp]

theorem rotate_mod_of_periods (w : List ℕ) (p q : ℕ)
    (hp : w.rotate p = w) (hq : w.rotate q = w) : w.rotate (q % p) = w := by
  have hm := rotate_mul_of_period w p hp (q / p)
  have he := congrArg (fun v : List ℕ => v.rotate (q % p)) hm
  rw [List.rotate_rotate] at he
  have hsum : p * (q / p) + q % p = q := by
    simpa only [Nat.add_comm] using Nat.mod_add_div q p
  rw [hsum, hq] at he
  exact he.symm

theorem exists_dividing_rotation_period (w : List ℕ) (p : ℕ)
    (hp : 0 < p) (hrot : w.rotate p = w) :
    ∃ d : ℕ, 0 < d ∧ d ≤ p ∧ d ∣ w.length ∧ w.rotate d = w := by
  let P : ℕ → Prop := fun d => 0 < d ∧ w.rotate d = w
  have hex : ∃ d, P d := ⟨p, hp, hrot⟩
  let d := Nat.find hex
  have hd : 0 < d ∧ w.rotate d = w := Nat.find_spec hex
  have hdp : d ≤ p := Nat.find_min' hex ⟨hp, hrot⟩
  have hm := rotate_mod_of_periods w d w.length hd.2 (List.rotate_length w)
  have hz : w.length % d = 0 := by
    by_contra hn
    have he : P (w.length % d) := ⟨Nat.pos_of_ne_zero hn, hm⟩
    have hmin : d ≤ w.length % d := Nat.find_min' hex he
    exact (Nat.not_le_of_lt (Nat.mod_lt w.length hd.1)) hmin
  exact ⟨d, hd.1, hdp, Nat.dvd_of_mod_eq_zero hz, hd.2⟩

theorem shorter_dividing_integral_word (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hp : ¬PrimitiveRotations w) :
    ∃ u : List ℕ, u ≠ [] ∧ u.length < w.length ∧ u.length ∣ w.length ∧
      (∀ a ∈ u, 0 < a) ∧ 0 < cycleDenominator u ∧
      (cycleRoot u).den = 1 ∧ cycleRoot u = cycleRoot w := by
  obtain ⟨p, hp0, hpk, hrot⟩ := period_of_not_primitive w hp
  obtain ⟨d, hd0, hdp, hdiv, hdrot⟩ := exists_dividing_rotation_period w p hp0 hrot
  have hdk : d < w.length := lt_of_le_of_lt hdp hpk
  have hlen : (w.take d).length = d := by
    simp [List.length_take, Nat.min_eq_left hdk.le]
  have hne : w.take d ≠ [] := by
    intro he
    have hh := congrArg List.length he
    simp only [hlen, List.length_nil] at hh
    omega
  have hclosed := closed_prefix_of_rotation w d hdk hdrot hd hi
  have hdu := cycleDenominator_pos_of_affineWord hne hclosed
  have hroot : cycleRoot (w.take d) = cycleRoot w :=
    (cycleRoot_of_affineWord hne hclosed).trans (cycleRoot_eq_cycleValue hd hi).symm
  refine ⟨w.take d, hne, by omega, by rwa [hlen], ?_, hdu, ?_, hroot⟩
  · intro a ha
    exact hpos a (List.mem_of_mem_take ha)
  · rw [hroot]
    exact hi

theorem exists_primitive_divisor_representative (w : List ℕ)
    (hpos : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) :
    ∃ u : List ℕ, u ≠ [] ∧ u.length ∣ w.length ∧ (∀ a ∈ u, 0 < a) ∧
      PrimitiveRotations u ∧ 0 < cycleDenominator u ∧ (cycleRoot u).den = 1 ∧
      cycleRoot u = cycleRoot w := by
  classical
  have hall (n : ℕ) : ∀ w : List ℕ, w.length = n →
      (∀ a ∈ w, 0 < a) → 0 < cycleDenominator w → (cycleRoot w).den = 1 →
      ∃ u : List ℕ, u ≠ [] ∧ u.length ∣ n ∧ (∀ a ∈ u, 0 < a) ∧
        PrimitiveRotations u ∧ 0 < cycleDenominator u ∧ (cycleRoot u).den = 1 ∧
        cycleRoot u = cycleRoot w := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro w hlen hpos hd hi
      by_cases hp : PrimitiveRotations w
      · have hw : w ≠ [] := by rintro rfl; simp [cycleDenominator] at hd
        exact ⟨w, hw, hlen ▸ dvd_refl w.length, hpos, hp, hd, hi, rfl⟩
      · obtain ⟨u, hu, hult, hudiv, hupos, hud, hui, hur⟩ :=
          shorter_dividing_integral_word w hpos hd hi hp
        obtain ⟨v, hv, hvdiv, hvpos, hvp, hvd, hvi, hvr⟩ :=
          ih u.length (by omega) u rfl hupos hud hui
        exact ⟨v, hv, by simpa only [← hlen] using hvdiv.trans hudiv,
          hvpos, hvp, hvd, hvi, hvr.trans hur⟩
  exact hall w.length w rfl hpos hd hi

def PrimitivePeriodExclusion (k : ℕ) : Prop :=
  ∀ u : List ℕ, u.length = k → (∀ a ∈ u, 0 < a) → PrimitiveRotations u →
    0 < cycleDenominator u → (cycleRoot u).den = 1 → cycleRoot u = 1

theorem root_eq_one_of_divisor_exclusions (w : List ℕ)
    (hpos : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1)
    (hex : ∀ d : ℕ, d ∣ w.length → PrimitivePeriodExclusion d) : cycleRoot w = 1 := by
  obtain ⟨u, _, hdiv, hupos, hup, hud, hui, hur⟩ :=
    exists_primitive_divisor_representative w hpos hd hi
  exact hur.symm.trans (hex u.length hdiv u rfl hupos hup hud hui)

theorem root_eq_one_of_prime_period (p : ℕ) (hp : p.Prime)
    (h1 : PrimitivePeriodExclusion 1) (hprime : PrimitivePeriodExclusion p)
    (w : List ℕ) (hlen : w.length = p) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) :
    cycleRoot w = 1 := by
  apply root_eq_one_of_divisor_exclusions w hpos hd hi
  intro d hdiv
  rw [hlen] at hdiv
  rcases hp.eq_one_or_self_of_dvd d hdiv with rfl | rfl
  · exact h1
  · exact hprime

theorem primitive_period_one_exclusion : PrimitivePeriodExclusion 1 := by
  intro u hlen _ _ hd hi
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
  exact cycleRoot_singleton_den_one a hd hi

theorem root_eq_one_of_prime_primitive_exclusion (p : ℕ) (hp : p.Prime)
    (hprime : PrimitivePeriodExclusion p) (w : List ℕ) (hlen : w.length = p)
    (hpos : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) : cycleRoot w = 1 :=
  root_eq_one_of_prime_period p hp primitive_period_one_exclusion hprime w hlen hpos hd hi

theorem primitive_period_exclusion_of_packing_gap (p : ℕ)
    (hgap : (12826 + 2 * p) * 3 ^ (6 * p) ≤
      12826 * 2 ^ (6 * CycleHeightGap.firstSum p)) : PrimitivePeriodExclusion p := by
  intro w hlen hpos hp hd hi
  by_contra hne
  have hb := PackedCycleCounterexamples.nontrivial_packing_bound w hpos hp hd hi hne
  have hden : (3 : ℕ) ^ w.length < 2 ^ w.sum := by
    exact_mod_cast (sub_pos.mp hd)
  exact PackedCycleCounterexamples.not_packingBound_of_gap w.length w.sum hden
    (by simpa only [hlen] using hgap) hb

set_option exponentiation.threshold 30000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem firstSum_3001 : CycleHeightGap.firstSum 3001 = 4757 := by decide

set_option exponentiation.threshold 30000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem packing_gap_3001 :
    (12826 + 2 * 3001 : ℕ) * 3 ^ (6 * 3001) ≤ 12826 * 2 ^ (6 * 4757) := by decide

theorem primitive_period_3001_exclusion : PrimitivePeriodExclusion 3001 := by
  apply primitive_period_exclusion_of_packing_gap
  rw [firstSum_3001]
  exact packing_gap_3001

set_option maxRecDepth 100000 in
theorem root_eq_one_length_3001 (w : List ℕ) (hlen : w.length = 3001)
    (hpos : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) : cycleRoot w = 1 :=
  root_eq_one_of_prime_primitive_exclusion 3001 (by decide)
    primitive_period_3001_exclusion w hlen hpos hd hi

set_option maxRecDepth 100000 in
theorem root_eq_one_length_1453 (w : List ℕ) (hlen : w.length = 1453)
    (hpos : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) : cycleRoot w = 1 := by
  apply root_eq_one_of_prime_primitive_exclusion 1453 (by decide) ?_ w hlen hpos hd hi
  intro u hul hupos hup hud hui
  exact PackedCycleCounterexamples.root_eq_one_length_1453 u hul hupos hup hud hui

#print axioms exists_dividing_rotation_period
#print axioms exists_primitive_divisor_representative
#print axioms root_eq_one_of_divisor_exclusions
#print axioms root_eq_one_of_prime_period
#print axioms root_eq_one_of_prime_primitive_exclusion
#print axioms primitive_period_exclusion_of_packing_gap
#print axioms firstSum_3001
#print axioms packing_gap_3001
#print axioms root_eq_one_length_3001
#print axioms root_eq_one_length_1453

end CollatzConjecture.DivisorPrimitiveReduction



/-!
# Packing actual odd cycle states prime to three

The two possible residues modulo six give a ninth-power multiplier corridor.
The finite spacing argument and the absence of multiples of three are derived.
-/

namespace CollatzConjecture.NinthPowerPacking

open scoped BigOperators
open BinaryAlphabet

theorem scalar_eighteenth_bound (x : ℚ) (hx : 3 < x) :
    ((3 * x + 1) / (3 * x)) ^ 18 < (x + 3) / (x - 3) := by
  have hs := OddStatePacking.scalar_sixth_bound x (by linarith)
  have hc : (((3 * x + 1) / (3 * x)) ^ 6) ^ 3 < ((x + 1) / (x - 1)) ^ 3 := by
    gcongr
  have hr : ((x + 1) / (x - 1)) ^ 3 < (x + 3) / (x - 3) := by
    rw [div_pow]
    apply (div_lt_div_iff₀ (pow_pos (by linarith : 0 < x - 1) 3)
      (by linarith : 0 < x - 3)).mpr
    nlinarith
  simpa only [← pow_mul] using hc.trans hr

set_option maxHeartbeats 2000000 in
theorem residue_ratio_prod_le (S : Finset ℕ) (M r : ℕ) (hM : 3 < M)
    (hlow : ∀ x ∈ S, M ≤ x) (hres : ∀ x ∈ S, x % 6 = r) :
    (∏ x ∈ S, ((x : ℚ) + 3) / ((x : ℚ) - 3)) ≤
      1 + 6 * (S.card : ℚ) / ((M : ℚ) - 3) := by
  classical
  revert M hres
  refine Finset.strongInductionOn S ?_
  intro S ih M hM hlow hres
  by_cases he : S = ∅
  · simp [he]
  have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  let a := S.min' hne
  have ha : a ∈ S := Finset.min'_mem S hne
  have hMa := hlow a ha
  have haQ : (3 : ℚ) < a := by exact_mod_cast lt_of_lt_of_le hM hMa
  have htail : ∀ x ∈ S.erase a, a + 6 ≤ x := by
    intro x hx
    obtain ⟨hxa, hxS⟩ := Finset.mem_erase.mp hx
    have hax : a ≤ x := Finset.min'_le S x hxS
    have har := hres a ha
    have hxr := hres x hxS
    omega
  have ht := ih (S.erase a) (Finset.erase_ssubset ha) (a + 6) (by omega)
    htail (fun x hx => hres x (Finset.mem_of_mem_erase hx))
  have hc : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one ha
  have hcQ : ((S.erase a).card : ℚ) + 1 = S.card := by exact_mod_cast hc
  have hMpos : (0 : ℚ) < (M : ℚ) - 3 := by
    have hm : (3 : ℚ) < M := by exact_mod_cast hM
    linarith
  have hMaQ : (M : ℚ) - 3 ≤ (a : ℚ) - 3 :=
    sub_le_sub_right (by exact_mod_cast hMa) 3
  calc
    _ = (((a : ℚ) + 3) / ((a : ℚ) - 3)) *
        ∏ x ∈ S.erase a, ((x : ℚ) + 3) / ((x : ℚ) - 3) :=
      (Finset.mul_prod_erase S _ ha).symm
    _ ≤ (((a : ℚ) + 3) / ((a : ℚ) - 3)) *
        (1 + 6 * ((S.erase a).card : ℚ) / (((a + 6 : ℕ) : ℚ) - 3)) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = 1 + 6 * (S.card : ℚ) / ((a : ℚ) - 3) := by
      have ha1 : (a : ℚ) - 3 ≠ 0 := by linarith
      have ha2 : (a : ℚ) + 3 ≠ 0 := by positivity
      rw [← hcQ]
      push_cast
      have hae : (a : ℚ) + 6 - 3 = (a : ℚ) + 3 := by ring
      rw [hae]
      field_simp [ha1, ha2]
      ring
    _ ≤ _ := add_le_add (le_refl (1 : ℚ))
      (div_le_div_of_nonneg_left
        (by positivity : (0 : ℚ) ≤ 6 * (S.card : ℚ)) hMpos hMaQ)

theorem odd_unit_residue (x : ℕ) (ho : ¬Even x) (ht : ¬3 ∣ x) :
    x % 6 = 1 ∨ x % 6 = 5 := by
  rw [Nat.even_iff] at ho
  rw [Nat.dvd_iff_mod_eq_zero] at ht
  omega

theorem odd_unit_ratio_prod_le (S : Finset ℕ) (M : ℕ) (hM : 3 < M)
    (hlow : ∀ x ∈ S, M ≤ x) (hodd : ∀ x ∈ S, ¬Even x)
    (hthree : ∀ x ∈ S, ¬3 ∣ x) :
    (∏ x ∈ S, ((x : ℚ) + 3) / ((x : ℚ) - 3)) ≤
      (1 + 3 * (S.card : ℚ) / ((M : ℚ) - 3)) ^ 2 := by
  classical
  let S1 := S.filter (fun x => x % 6 = 1)
  let S5 := S.filter (fun x => x % 6 = 5)
  have hdis : Disjoint S1 S5 := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h1 := (Finset.mem_filter.mp hx).2
    have h5 := (Finset.mem_filter.mp hy).2
    omega
  have hu : S1 ∪ S5 = S := by
    ext x
    simp only [Finset.mem_union, S1, S5, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases odd_unit_residue x (hodd x hx) (hthree x hx) with h1 | h5
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr ⟨hx, h5⟩
  have hcard : S1.card + S5.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdis, hu]
  have hcardQ : (S1.card : ℚ) + S5.card = S.card := by exact_mod_cast hcard
  have h1 := residue_ratio_prod_le S1 M 1 hM
    (fun x hx => hlow x (Finset.mem_filter.mp hx).1)
    (fun x hx => (Finset.mem_filter.mp hx).2)
  have h5 := residue_ratio_prod_le S5 M 5 hM
    (fun x hx => hlow x (Finset.mem_filter.mp hx).1)
    (fun x hx => (Finset.mem_filter.mp hx).2)
  have hD : (0 : ℚ) < (M : ℚ) - 3 := by
    have hm : (3 : ℚ) < M := by exact_mod_cast hM
    linarith
  have hp5 : 0 ≤ ∏ x ∈ S5, ((x : ℚ) + 3) / ((x : ℚ) - 3) := by
    apply Finset.prod_nonneg
    intro x hx
    have hxm : (M : ℚ) ≤ x := by exact_mod_cast hlow x (Finset.mem_filter.mp hx).1
    apply div_nonneg (by positivity) (by linarith)
  calc
    _ = (∏ x ∈ S1, ((x : ℚ) + 3) / ((x : ℚ) - 3)) *
        ∏ x ∈ S5, ((x : ℚ) + 3) / ((x : ℚ) - 3) := by
      rw [← hu, Finset.prod_union hdis]
    _ ≤ (1 + 6 * (S1.card : ℚ) / ((M : ℚ) - 3)) *
        (1 + 6 * (S5.card : ℚ) / ((M : ℚ) - 3)) :=
      mul_le_mul h1 h5 hp5 (by positivity)
    _ ≤ _ := by
      rw [← hcardQ]
      have he :
          (1 + 6 * (S1.card : ℚ) / ((M : ℚ) - 3)) *
          (1 + 6 * (S5.card : ℚ) / ((M : ℚ) - 3)) =
          (1 + 3 * ((S1.card : ℚ) + S5.card) / ((M : ℚ) - 3)) ^ 2 -
          9 * (((S1.card : ℚ) - S5.card) / ((M : ℚ) - 3)) ^ 2 := by ring
      rw [he]
      nlinarith only [sq_nonneg (((S1.card : ℚ) - S5.card) / ((M : ℚ) - 3))]

theorem odd_unit_multiplier_prod_lt (S : Finset ℕ) (hne : S.Nonempty)
    (M : ℕ) (hM : 3 < M) (hlow : ∀ x ∈ S, M ≤ x)
    (hodd : ∀ x ∈ S, ¬Even x) (hthree : ∀ x ∈ S, ¬3 ∣ x) :
    (∏ x ∈ S, (3 * (x : ℚ) + 1) / (3 * (x : ℚ))) ^ 9 <
      1 + 3 * (S.card : ℚ) / ((M : ℚ) - 3) := by
  have hx : ∀ x ∈ S, (3 : ℚ) < x := by
    intro x hx
    exact_mod_cast lt_of_lt_of_le hM (hlow x hx)
  have h18 :
      (∏ x ∈ S, (3 * (x : ℚ) + 1) / (3 * (x : ℚ))) ^ 18 <
      (1 + 3 * (S.card : ℚ) / ((M : ℚ) - 3)) ^ 2 := by
    apply lt_of_lt_of_le _ (odd_unit_ratio_prod_le S M hM hlow hodd hthree)
    rw [← Finset.prod_pow]
    apply OddStatePacking.positive_prod_lt_prod S _ _
    · intro x hxS
      have hxx := hx x hxS
      positivity
    · intro x hxS
      exact scalar_eighteenth_bound x (hx x hxS)
    · exact hne
  have hD : (0 : ℚ) < (M : ℚ) - 3 := by
    have hm : (3 : ℚ) < M := by exact_mod_cast hM
    linarith
  have hc : 0 < 1 + 3 * (S.card : ℚ) / ((M : ℚ) - 3) := by positivity
  have hp : 0 ≤ (∏ x ∈ S, (3 * (x : ℚ) + 1) / (3 * (x : ℚ))) ^ 9 := by
    apply pow_nonneg
    apply Finset.prod_nonneg
    intro x _
    positivity
  rw [show 18 = 9 * 2 from rfl, pow_mul] at h18
  nlinarith only [h18, hc, hp]

theorem injective_odd_unit_multiplier_prod_lt {ι : Type*} [Fintype ι] [Nonempty ι]
    (y : ι → ℕ) (hy : Function.Injective y) (M : ℕ) (hM : 3 < M)
    (hlow : ∀ i, M ≤ y i) (hodd : ∀ i, ¬Even (y i)) (hthree : ∀ i, ¬3 ∣ y i) :
    (∏ i, (3 * (y i : ℚ) + 1) / (3 * (y i : ℚ))) ^ 9 <
      1 + 3 * (Fintype.card ι : ℚ) / ((M : ℚ) - 3) := by
  classical
  let S := Finset.univ.image y
  have hne : S.Nonempty :=
    ⟨y (Classical.arbitrary ι),
      Finset.mem_image.mpr ⟨Classical.arbitrary ι, Finset.mem_univ _, rfl⟩⟩
  have hc : S.card = Fintype.card ι := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ hy, Finset.card_univ]
  have hp : (∏ x ∈ S, (3 * (x : ℚ) + 1) / (3 * (x : ℚ))) =
      ∏ i, (3 * (y i : ℚ) + 1) / (3 * (y i : ℚ)) := by
    dsimp [S]
    rw [Finset.prod_image]
    intro i _ j _ hij
    exact hy hij
  have hb := odd_unit_multiplier_prod_lt S hne M hM
    (by intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hlow i)
    (by intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hodd i)
    (by intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hthree i)
  rwa [hp, hc] at hb

theorem phaseHeight_not_dvd_three (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (i : Fin w.length) : ¬3 ∣ phaseHeight w i := by
  have he := phaseHeight_edge w hd ((finRotate w.length).symm i)
  rw [Equiv.apply_symm_apply, hi] at he
  intro ht
  have hm := congrArg (fun n : ℕ => n % 3) he
  simp [Nat.mul_mod, Nat.dvd_iff_mod_eq_zero.mp ht] at hm

theorem primitive_packing_bound (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hp : PrimitiveRotations w) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (M : ℕ) (hM : 3 < M)
    (hlow : ∀ i : Fin w.length, M ≤ phaseHeight w i) :
    (M - 3) * 2 ^ (9 * w.sum) <
      (M - 3 + 3 * w.length) * 3 ^ (9 * w.length) := by
  have hw : w ≠ [] := by rintro rfl; simp [cycleDenominator] at hd
  have hk : 0 < w.length := List.length_pos_iff.mpr hw
  let : Nonempty (Fin w.length) := ⟨⟨0, hk⟩⟩
  have hb := injective_odd_unit_multiplier_prod_lt (phaseHeight w)
    (phaseHeight_injective w hd hpos hp) M hM hlow
    (PrimitiveCycleReduction.phaseHeight_not_even w hpos hd hi)
    (phaseHeight_not_dvd_three w hd hi)
  rw [Fintype.card_fin, OddStatePacking.phase_multiplier_eq w hd hi, div_pow] at hb
  have hMpos : (0 : ℚ) < (M : ℚ) - 3 := by
    have hm : (3 : ℚ) < M := by exact_mod_cast hM
    linarith
  have hc := (div_lt_iff₀ (by positivity : (0 : ℚ) < ((3 : ℚ) ^ w.length) ^ 9)).mp hb
  have hs := mul_lt_mul_of_pos_left hc hMpos
  have he : ((M : ℚ) - 3) *
      ((1 + 3 * (w.length : ℚ) / ((M : ℚ) - 3)) * ((3 : ℚ) ^ w.length) ^ 9) =
      ((M : ℚ) - 3 + 3 * (w.length : ℚ)) * ((3 : ℚ) ^ w.length) ^ 9 := by
    field_simp
  rw [he] at hs
  have hsub : ((M - 3 : ℕ) : ℚ) = (M : ℚ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ M), Nat.cast_ofNat]
  have hn : ((M - 3 : ℕ) : ℚ) * (2 : ℚ) ^ (9 * w.sum) <
      ((M - 3 + 3 * w.length : ℕ) : ℚ) * (3 : ℚ) ^ (9 * w.length) := by
    push_cast
    rw [hsub]
    simpa only [← pow_mul, Nat.mul_comm] using hs
  exact_mod_cast hn

#print axioms scalar_eighteenth_bound
#print axioms residue_ratio_prod_le
#print axioms odd_unit_ratio_prod_le
#print axioms odd_unit_multiplier_prod_lt
#print axioms phaseHeight_not_dvd_three
#print axioms primitive_packing_bound

end CollatzConjecture.NinthPowerPacking

namespace CollatzConjecture.UnitPackedCycleCounterexamples

open BinaryAlphabet CycleCounterexampleReduction

def PackingBound (B k s : ℕ) : Prop :=
  B * 2 ^ (9 * s) < (B + 3 * k) * 3 ^ (9 * k)

theorem multiplier_lt_two (B k s : ℕ) (hk : 3 * k ≤ 511 * B)
    (hb : PackingBound B k s) : 2 ^ s < 2 * 3 ^ k := by
  by_contra! hge
  have hp : (2 * 3 ^ k) ^ 9 ≤ (2 ^ s) ^ 9 := by gcongr
  have hp' : 512 * 3 ^ (9 * k) ≤ 2 ^ (9 * s) := by
    simpa only [mul_pow, ← pow_mul, Nat.mul_comm, show (2 : ℕ) ^ 9 = 512 from rfl] using hp
  have hc : B + 3 * k ≤ B * 512 := by omega
  have hf : (B * 512) * 3 ^ (9 * k) < (B * 512) * 3 ^ (9 * k) := by
    calc
      _ = B * (512 * 3 ^ (9 * k)) := by ring
      _ ≤ B * 2 ^ (9 * s) := Nat.mul_le_mul_left _ hp'
      _ < (B + 3 * k) * 3 ^ (9 * k) := hb
      _ ≤ _ := Nat.mul_le_mul_right _ hc
  exact (lt_irrefl _) hf

theorem counterexample_packing_bound (w : List ℕ) (hw : Counterexample w) :
    PackingBound 12824 w.length w.sum := by
  have hlower : ∀ i : Fin w.length, 12827 ≤ phaseHeight w i := by
    intro i
    have hb := hw.phase_above i
    have ho := hw.phase_odd i
    rw [Nat.even_iff] at ho
    omega
  simpa only [PackingBound, show 12827 - 3 = 12824 from rfl] using
    NinthPowerPacking.primitive_packing_bound w hw.exponents_pos hw.primitive
      hw.denominator_pos hw.integral 12827 (by decide) hlower

theorem nontrivial_packing_bound (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hp : PrimitiveRotations w) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1) :
    PackingBound 12824 w.length w.sum :=
  counterexample_packing_bound w (counterexample_of_primitive w hpos hp hd hi hne)

theorem counterexample_sum_eq_firstSum (w : List ℕ) (hw : Counterexample w)
    (hk : w.length ≤ 2184354) : w.sum = CycleHeightGap.firstSum w.length := by
  apply PackedCycleCounterexamples.sum_eq_firstSum_of_multiplier
  · exact_mod_cast (sub_pos.mp hw.denominator_pos)
  · exact multiplier_lt_two 12824 w.length w.sum (by omega) (counterexample_packing_bound w hw)

theorem nontrivial_sum_eq_firstSum (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hp : PrimitiveRotations w) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1)
    (hk : w.length ≤ 2184354) : w.sum = CycleHeightGap.firstSum w.length :=
  counterexample_sum_eq_firstSum w (counterexample_of_primitive w hpos hp hd hi hne) hk

theorem not_packingBound_of_gap (B k s : ℕ) (hd : (3 : ℕ) ^ k < 2 ^ s)
    (hgap : (B + 3 * k) * 3 ^ (9 * k) ≤
      B * 2 ^ (9 * CycleHeightGap.firstSum k)) : ¬PackingBound B k s := by
  intro hb
  have hs := CycleHeightGap.firstSum_le_of_denominator_positive hd
  have hp := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.mul_le_mul_left 9 hs)
  exact (not_lt_of_ge (hgap.trans (Nat.mul_le_mul_left B hp))) hb

theorem nontrivial_packing_bound_of_low_converges {B : ℕ} (hB : 2 < B)
    (hlow : CycleHeightGap.LowConverges B) (w : List ℕ)
    (hpos : ∀ a ∈ w, 0 < a) (hp : PrimitiveRotations w)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) : PackingBound (B - 2) w.length w.sum := by
  have hlower : ∀ i : Fin w.length, B + 1 ≤ phaseHeight w i := by
    intro i
    exact CyclePackingFrontier.nontrivial_phase_above hlow w hpos hd hi hne i
  simpa only [PackingBound, show B + 1 - 3 = B - 2 by omega] using
    NinthPowerPacking.primitive_packing_bound w hpos hp hd hi (B + 1) (by omega) hlower

theorem sum_eq_firstSum_of_low_converges {B : ℕ} (hB : 2 < B)
    (hlow : CycleHeightGap.LowConverges B) (w : List ℕ)
    (hpos : ∀ a ∈ w, 0 < a) (hp : PrimitiveRotations w)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) (hk : 3 * w.length ≤ 511 * (B - 2)) :
    w.sum = CycleHeightGap.firstSum w.length := by
  apply PackedCycleCounterexamples.sum_eq_firstSum_of_multiplier
  · exact_mod_cast (sub_pos.mp hd)
  · exact multiplier_lt_two (B - 2) w.length w.sum hk
      (nontrivial_packing_bound_of_low_converges hB hlow w hpos hp hd hi hne)

theorem primitive_period_exclusion_of_low_converges {B : ℕ} (hB : 2 < B)
    (hlow : CycleHeightGap.LowConverges B) (p : ℕ)
    (hgap : (B - 2 + 3 * p) * 3 ^ (9 * p) ≤
      (B - 2) * 2 ^ (9 * CycleHeightGap.firstSum p)) :
    DivisorPrimitiveReduction.PrimitivePeriodExclusion p := by
  intro w hlen hpos hp hd hi
  by_contra hne
  have hb := nontrivial_packing_bound_of_low_converges hB hlow w hpos hp hd hi hne
  have hden : (3 : ℕ) ^ w.length < 2 ^ w.sum := by exact_mod_cast (sub_pos.mp hd)
  exact not_packingBound_of_gap (B - 2) w.length w.sum hden
    (by simpa only [hlen] using hgap) hb

theorem primitive_period_exclusion_of_packing_gap (p : ℕ)
    (hgap : (12824 + 3 * p) * 3 ^ (9 * p) ≤
      12824 * 2 ^ (9 * CycleHeightGap.firstSum p)) :
    DivisorPrimitiveReduction.PrimitivePeriodExclusion p := by
  intro w hlen hpos hp hd hi
  by_contra hne
  have hb := nontrivial_packing_bound w hpos hp hd hi hne
  have hden : (3 : ℕ) ^ w.length < 2 ^ w.sum := by exact_mod_cast (sub_pos.mp hd)
  exact not_packingBound_of_gap 12824 w.length w.sum hden
    (by simpa only [hlen] using hgap) hb

set_option exponentiation.threshold 60000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem firstSum_3571 : CycleHeightGap.firstSum 3571 = 5660 := by decide

set_option exponentiation.threshold 60000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem ninth_gap_3571 :
    (12824 + 3 * 3571 : ℕ) * 3 ^ (9 * 3571) ≤ 12824 * 2 ^ (9 * 5660) := by decide

set_option exponentiation.threshold 60000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem sixth_allows_3571 :
    PackedCycleCounterexamples.PackingBound 3571 5660 := by
  unfold PackedCycleCounterexamples.PackingBound
  decide

set_option maxRecDepth 100000 in
theorem root_eq_one_length_3571 (w : List ℕ) (hlen : w.length = 3571)
    (hpos : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) : cycleRoot w = 1 := by
  apply DivisorPrimitiveReduction.root_eq_one_of_prime_primitive_exclusion
    3571 (by decide) ?_ w hlen hpos hd hi
  apply primitive_period_exclusion_of_packing_gap
  rw [firstSum_3571]
  exact ninth_gap_3571

structure UnitPackedCounterexample (w : List ℕ) : Prop extends
    PackedCycleCounterexamples.PackedCounterexample w where
  phase_not_dvd_three : ∀ i : Fin w.length, ¬3 ∣ phaseHeight w i
  unit_packing_bound : PackingBound 12824 w.length w.sum
  unique_unit_sum : w.length ≤ 2184354 → w.sum = CycleHeightGap.firstSum w.length
  length_ne_3571 : w.length ≠ 3571

theorem unit_packed_of_counterexample (w : List ℕ) (hw : Counterexample w) :
    UnitPackedCounterexample w :=
  { toPackedCounterexample := PackedCycleCounterexamples.packed_of_counterexample w hw
    phase_not_dvd_three := NinthPowerPacking.phaseHeight_not_dvd_three w
      hw.denominator_pos hw.integral
    unit_packing_bound := counterexample_packing_bound w hw
    unique_unit_sum := counterexample_sum_eq_firstSum w hw
    length_ne_3571 := fun he => hw.nontrivial
      (root_eq_one_length_3571 w he hw.exponents_pos hw.denominator_pos hw.integral) }

theorem exists_unit_packed_counterexample (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) :
    ∃ u : List ℕ, u.length ∣ w.length ∧ cycleRoot u = cycleRoot w ∧
      UnitPackedCounterexample u := by
  obtain ⟨u, _, hdiv, hupos, hup, hud, hui, hur⟩ :=
    DivisorPrimitiveReduction.exists_primitive_divisor_representative w hpos hd hi
  have hu : Counterexample u := counterexample_of_primitive u hupos hup hud hui
    (by rwa [hur])
  exact ⟨u, hdiv, hur, unit_packed_of_counterexample u hu⟩

theorem noNontrivialCycle_iff_no_unit_packed_counterexample :
    NoNontrivialCycle ↔ ¬∃ w : List ℕ, UnitPackedCounterexample w := by
  rw [noNontrivialCycle_iff_no_reduced_counterexample]
  constructor
  · intro hn ⟨w, hw⟩
    exact hn ⟨w, hw.toCounterexample⟩
  · intro hn ⟨w, hw⟩
    exact hn ⟨w, unit_packed_of_counterexample w hw⟩

#print axioms multiplier_lt_two
#print axioms nontrivial_packing_bound
#print axioms nontrivial_sum_eq_firstSum
#print axioms ninth_gap_3571
#print axioms sixth_allows_3571
#print axioms root_eq_one_length_3571
#print axioms exists_unit_packed_counterexample
#print axioms noNontrivialCycle_iff_no_unit_packed_counterexample
#print axioms nontrivial_packing_bound_of_low_converges
#print axioms sum_eq_firstSum_of_low_converges

end CollatzConjecture.UnitPackedCycleCounterexamples
