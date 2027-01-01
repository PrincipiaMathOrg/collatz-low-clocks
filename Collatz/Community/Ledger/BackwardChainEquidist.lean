import Mathlib
import Collatz.Community.Ledger.ShortcutBasics

/-!
# Backward chains are equidistributed modulo `3 ^ h`

From `notes/swarm/sqrt-cancel.md` §2–3 (confirmed in critic-156 §3).

1. `four_pow_eq_four_pow_iff`: `4 ^ s ≡ 4 ^ t [MOD 3 ^ (h+1)] ↔ s ≡ t [MOD 3 ^ h]`, hence
   `orderOf_four : orderOf (4 : ZMod (3 ^ (h + 1))) = 3 ^ h`, and
   `repunit4_bijective`: `t ↦ (4 ^ t - 1) / 3` is a bijection of `ZMod (3 ^ h)`.
2. Chain lemma. For `3 ∤ w` and `k₀` with `2 ^ k₀ * w ≡ 2 (mod 3)`, the fresh children
   `v t = (2 ^ (k₀ + 2 t + 1) * w - 1) / 3` along the even chain of `w` satisfy
   `shortcutStep^[k₀ + 2t + 1] (v t) = w` (`chainChild_iterate`), and `t ↦ v t mod 3 ^ h`
   hits every residue class mod `3 ^ h` exactly once for `t < 3 ^ h`
   (`chainChild_existsUnique`, `chainChild_bijective`).
3. Backward tree counts. `preds l y` is the finset `T^{-l}(y)` for the shortcut map,
   `N l y` its size, `B l y = 3 #{x ∈ T^{-l} y : x ≡ 2 (3)} - N l y`, and
   `three_mul_N_succ : 3 N_{l+1} = 4 N_l + B_l` (`N_succ_eq`: `N_{l+1} = (4/3) N_l + B_l / 3`).
-/

namespace CollatzConjecture
namespace BackwardChainEquidist

open Function

/-! ## 1. The order of 4 modulo powers of 3 -/

theorem three_pow_succ_dvd_four_pow_sub_one_iff (h d : ℕ) :
    3 ^ (h + 1) ∣ 4 ^ d - 1 ↔ 3 ^ h ∣ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hne : 4 ^ d - 1 ≠ 0 := by
    have : 1 < 4 ^ d := Nat.one_lt_pow hd.ne' (by norm_num)
    omega
  have hlte : multiplicity 3 (4 ^ d - 1 ^ d) = multiplicity 3 (4 - 1) + multiplicity 3 d :=
    Nat.multiplicity_pow_sub_pow (p := 3) (by decide) (by norm_num) (by norm_num) (by norm_num)
      hd.ne'
  rw [one_pow] at hlte
  have h3 : multiplicity 3 (4 - 1) = 1 := by
    norm_num
  rw [multiplicity_dvd_iff_le hne, multiplicity_dvd_iff_le hd.ne', hlte, h3]
  omega

theorem four_pow_modEq_one_iff (h d : ℕ) : 4 ^ d ≡ 1 [MOD 3 ^ (h + 1)] ↔ 3 ^ h ∣ d := by
  rw [← three_pow_succ_dvd_four_pow_sub_one_iff, Nat.ModEq.comm,
    Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))]

theorem four_pow_eq_four_pow_iff (h s t : ℕ) :
    4 ^ s ≡ 4 ^ t [MOD 3 ^ (h + 1)] ↔ s ≡ t [MOD 3 ^ h] := by
  wlog hst : s ≤ t generalizing s t
  · rw [Nat.ModEq.comm, this t s (by omega), Nat.ModEq.comm]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  have hcop : Nat.Coprime (4 ^ s) (3 ^ (h + 1)) :=
    Nat.Coprime.pow _ _ (by norm_num)
  constructor
  · intro hm
    have : 4 ^ s * 1 ≡ 4 ^ s * 4 ^ d [MOD 3 ^ (h + 1)] := by
      rw [mul_one, ← pow_add]; exact hm
    have h1 := Nat.ModEq.cancel_left_of_coprime (by
      rw [Nat.gcd_comm]; exact hcop) this
    have := (four_pow_modEq_one_iff h d).1 h1.symm
    exact (Nat.modEq_iff_dvd' (by omega)).2 (by simpa using this)
  · intro hm
    have hd : 3 ^ h ∣ d := by
      have := (Nat.modEq_iff_dvd' (by omega)).1 hm
      simpa using this
    have h1 := ((four_pow_modEq_one_iff h d).2 hd).symm
    have h2 := Nat.ModEq.mul_left (4 ^ s) h1
    rw [mul_one] at h2
    rw [pow_add 4 s d]
    exact h2

theorem four_pow_eq_one_iff (h d : ℕ) : (4 : ZMod (3 ^ (h + 1))) ^ d = 1 ↔ 3 ^ h ∣ d := by
  rw [← four_pow_modEq_one_iff]
  have : ((4 ^ d : ℕ) : ZMod (3 ^ (h + 1))) = ((1 : ℕ) : ZMod (3 ^ (h + 1))) ↔ _ :=
    ZMod.natCast_eq_natCast_iff _ _ _
  simpa using this

/-- `4` has multiplicative order exactly `3 ^ h` modulo `3 ^ (h + 1)`. -/
theorem orderOf_four (h : ℕ) : orderOf (4 : ZMod (3 ^ (h + 1))) = 3 ^ h := by
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_of_pow_eq_one ((four_pow_eq_one_iff h _).2 dvd_rfl)
  · exact (four_pow_eq_one_iff h _).1 (pow_orderOf_eq_one _)

/-- The repunit `(4 ^ t - 1) / 3`; it satisfies `3 * repunit4 t + 1 = 4 ^ t`. -/
def repunit4 (t : ℕ) : ℕ := (4 ^ t - 1) / 3

theorem three_mul_repunit4_add_one (t : ℕ) : 3 * repunit4 t + 1 = 4 ^ t := by
  unfold repunit4
  have h1 : 1 ≤ 4 ^ t := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 3 ∣ 4 ^ t - 1 := by
    have h3 := Nat.ModEq.pow t (show 1 ≡ 4 [MOD 3] by decide)
    rw [one_pow] at h3
    exact (Nat.modEq_iff_dvd' h1).1 h3
  omega

/-- Key transfer: if `3 a + 1 = c 4^s`, `3 b + 1 = c 4^t` with `3 ∤ c`, then
`a ≡ b (mod 3^h) ↔ s ≡ t (mod 3^h)`. -/
theorem modEq_iff_of_three_mul_add_one {c a b s t : ℕ} (hc : ¬ 3 ∣ c)
    (ha : 3 * a + 1 = c * 4 ^ s) (hb : 3 * b + 1 = c * 4 ^ t) (h : ℕ) :
    a ≡ b [MOD 3 ^ h] ↔ s ≡ t [MOD 3 ^ h] := by
  rw [← four_pow_eq_four_pow_iff h s t]
  have hcop : Nat.Coprime (3 ^ (h + 1)) c :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hc)
  have e1 : a ≡ b [MOD 3 ^ h] ↔ 3 * a + 1 ≡ 3 * b + 1 [MOD 3 ^ (h + 1)] := by
    rw [pow_succ, mul_comm (3 ^ h) 3]
    constructor
    · intro hab
      exact Nat.ModEq.add_right 1 (Nat.ModEq.mul_left' 3 hab)
    · intro hab
      exact Nat.ModEq.mul_left_cancel' (by norm_num) (Nat.ModEq.add_right_cancel' 1 hab)
  rw [e1, ha, hb]
  constructor
  · intro hm
    exact Nat.ModEq.cancel_left_of_coprime hcop hm
  · intro hm
    exact Nat.ModEq.mul_left c hm

theorem repunit4_modEq_iff (h s t : ℕ) :
    repunit4 s ≡ repunit4 t [MOD 3 ^ h] ↔ s ≡ t [MOD 3 ^ h] :=
  modEq_iff_of_three_mul_add_one (c := 1) (by norm_num)
    (by rw [one_mul, three_mul_repunit4_add_one]) (by rw [one_mul, three_mul_repunit4_add_one]) h

/-- `t ↦ (4 ^ t - 1) / 3 mod 3 ^ h` is a bijection of `ZMod (3 ^ h)` (period `3 ^ h`). -/
theorem repunit4_bijective (h : ℕ) :
    Bijective (fun t : ZMod (3 ^ h) => ((repunit4 t.val : ℕ) : ZMod (3 ^ h))) := by
  have : NeZero (3 ^ h) := ⟨by positivity⟩
  rw [← Finite.injective_iff_bijective]
  intro s t hst
  simp only at hst
  rw [ZMod.natCast_eq_natCast_iff, repunit4_modEq_iff] at hst
  rw [← ZMod.natCast_zmod_val s, ← ZMod.natCast_zmod_val t]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hst

/-! ## 2. The chain lemma -/

/-- The `t`-th fresh (odd) child along the even chain of `w`:
`(2 ^ (k₀ + 2 t + 1) * w - 1) / 3`. -/
def chainChild (k₀ w t : ℕ) : ℕ := (2 ^ (k₀ + 2 * t + 1) * w - 1) / 3

theorem three_mul_chainChild_add_one {k₀ w : ℕ} (hk : 2 ^ k₀ * w % 3 = 2) (t : ℕ) :
    3 * chainChild k₀ w t + 1 = 2 ^ (k₀ + 1) * w * 4 ^ t := by
  have e : 2 ^ (k₀ + 2 * t + 1) * w = 2 ^ (k₀ + 1) * w * 4 ^ t := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring
  have hm : (2 ^ (k₀ + 1) * w * 4 ^ t) % 3 = 1 := by
    have h4 : 4 ^ t % 3 = 1 := by rw [Nat.pow_mod]; norm_num
    have e2 : 2 ^ (k₀ + 1) * w * 4 ^ t = 2 * (2 ^ k₀ * w) * 4 ^ t := by ring
    rw [e2, Nat.mul_mod, Nat.mul_mod 2 (2 ^ k₀ * w), hk, h4]
  unfold chainChild
  rw [e]
  omega

theorem chainChild_odd {k₀ w : ℕ} (hk : 2 ^ k₀ * w % 3 = 2) (t : ℕ) :
    chainChild k₀ w t % 2 = 1 := by
  have := three_mul_chainChild_add_one hk t
  have h2 : (2 ^ (k₀ + 1) * w * 4 ^ t) % 2 = 0 := by
    rw [pow_succ]; simp [Nat.mul_mod, Nat.mul_assoc]
  omega

/-- `v_t` really is a depth-`(k₀ + 2t + 1)` predecessor of `w` under the shortcut map. -/
theorem chainChild_iterate {k₀ w : ℕ} (hk : 2 ^ k₀ * w % 3 = 2) (t : ℕ) :
    shortcutStep^[k₀ + 2 * t + 1] (chainChild k₀ w t) = w := by
  rw [Function.iterate_succ_apply]
  have h1 := three_mul_chainChild_add_one hk t
  have hs : shortcutStep (chainChild k₀ w t) = 2 ^ (k₀ + 2 * t) * w := by
    rw [shortcutStep_of_mod_two_eq_one (chainChild_odd hk t)]
    have e : 2 ^ (k₀ + 1) * w * 4 ^ t = 2 * (2 ^ (k₀ + 2 * t) * w) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring
    omega
  rw [hs, shortcutIterate_two_pow_mul]

theorem not_three_dvd_chainCoeff {k₀ w : ℕ} (hk : 2 ^ k₀ * w % 3 = 2) :
    ¬ 3 ∣ 2 ^ (k₀ + 1) * w := by
  rw [pow_succ, mul_comm (2 ^ k₀) 2, mul_assoc]
  omega

/-- `v_t − v_s` mod `3^h` vanishes iff `t ≡ s (mod 3^h)`. -/
theorem chainChild_modEq_iff {k₀ w : ℕ} (hk : 2 ^ k₀ * w % 3 = 2) (h s t : ℕ) :
    chainChild k₀ w s ≡ chainChild k₀ w t [MOD 3 ^ h] ↔ s ≡ t [MOD 3 ^ h] :=
  modEq_iff_of_three_mul_add_one (not_three_dvd_chainCoeff hk)
    (three_mul_chainChild_add_one hk s) (three_mul_chainChild_add_one hk t) h

/-- The chain is periodic mod `3 ^ h` with period `3 ^ h`. -/
theorem chainChild_periodic {k₀ w : ℕ} (hk : 2 ^ k₀ * w % 3 = 2) (h t : ℕ) :
    chainChild k₀ w (t + 3 ^ h) ≡ chainChild k₀ w t [MOD 3 ^ h] :=
  (chainChild_modEq_iff hk h _ _).2 (by simp [Nat.ModEq, Nat.add_mod_right])

/-- Chain lemma, `ZMod` form: `t ↦ v_t mod 3^h` is a bijection of `ZMod (3 ^ h)`. -/
theorem chainChild_bijective {k₀ w : ℕ} (hk : 2 ^ k₀ * w % 3 = 2) (h : ℕ) :
    Bijective (fun t : ZMod (3 ^ h) => ((chainChild k₀ w t.val : ℕ) : ZMod (3 ^ h))) := by
  have : NeZero (3 ^ h) := ⟨by positivity⟩
  rw [← Finite.injective_iff_bijective]
  intro s t hst
  simp only at hst
  rw [ZMod.natCast_eq_natCast_iff, chainChild_modEq_iff hk] at hst
  rw [← ZMod.natCast_zmod_val s, ← ZMod.natCast_zmod_val t]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hst

/-- Chain lemma, exact equidistribution: over `t ∈ [0, 3 ^ h)` each residue class mod `3 ^ h`
is hit by exactly one fresh child `v_t`. -/
theorem chainChild_existsUnique {k₀ w : ℕ} (hk : 2 ^ k₀ * w % 3 = 2) (h r : ℕ)
    (hr : r < 3 ^ h) :
    ∃! t, t < 3 ^ h ∧ chainChild k₀ w t % 3 ^ h = r := by
  have : NeZero (3 ^ h) := ⟨by positivity⟩
  obtain ⟨t, ht⟩ := (chainChild_bijective hk h).2 (r : ZMod (3 ^ h))
  simp only at ht
  refine ⟨t.val, ⟨ZMod.val_lt t, ?_⟩, ?_⟩
  · have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 ht
    rw [this, Nat.mod_eq_of_lt hr]
  · rintro s ⟨hs, hsr⟩
    have hst : chainChild k₀ w s ≡ chainChild k₀ w t.val [MOD 3 ^ h] := by
      have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 ht
      unfold Nat.ModEq; rw [hsr, this, Nat.mod_eq_of_lt hr]
    have := (chainChild_modEq_iff hk h s t.val).1 hst
    unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt (ZMod.val_lt t)] at this

/-- Without a choice of `k₀`: any `w` with `3 ∤ w` admits `k₀ ∈ {0, 1}` with
`2 ^ k₀ * w ≡ 2 (mod 3)`. -/
theorem exists_k₀ {w : ℕ} (hw : ¬ 3 ∣ w) : ∃ k₀, k₀ ≤ 1 ∧ 2 ^ k₀ * w % 3 = 2 := by
  rcases (by omega : w % 3 = 1 ∨ w % 3 = 2) with h | h
  · exact ⟨1, le_refl _, by rw [pow_one]; omega⟩
  · exact ⟨0, by norm_num, by rw [pow_zero, one_mul]; exact h⟩

/-! ## 3. Backward-tree counts and `3 N_{l+1} = 4 N_l + B_l` -/

/-- The shortcut-map parents of `u`: `2 u`, and `(2 u - 1) / 3` when `u ≡ 2 (mod 3)`. -/
def children (u : ℕ) : Finset ℕ :=
  insert (2 * u) (if u % 3 = 2 then {(2 * u - 1) / 3} else ∅)

theorem mem_children {u x : ℕ} : x ∈ children u ↔ shortcutStep x = u := by
  rw [shortcutStep_eq_iff_parents]
  unfold children
  split_ifs with h <;> simp [h]

theorem card_children (u : ℕ) : (children u).card = if u % 3 = 2 then 2 else 1 := by
  unfold children
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp; omega)]; rfl
  · rfl

/-- `preds l y = T^{-l}(y)` for the shortcut map `T`. -/
def preds : ℕ → ℕ → Finset ℕ
  | 0, y => {y}
  | l + 1, y => (preds l y).biUnion children

theorem mem_preds {l y x : ℕ} : x ∈ preds l y ↔ shortcutStep^[l] x = y := by
  induction l generalizing x with
  | zero => simp [preds]
  | succ l ih =>
    simp only [preds, Finset.mem_biUnion, ih, mem_children, Function.iterate_succ_apply]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · intro hx; exact ⟨_, hx, rfl⟩

/-- The chain children of `w` lie in the backward tree of `w` at depth `k₀ + 2 t + 1`. -/
theorem chainChild_mem_preds {k₀ w : ℕ} (hk : 2 ^ k₀ * w % 3 = 2) (t : ℕ) :
    chainChild k₀ w t ∈ preds (k₀ + 2 * t + 1) w :=
  mem_preds.2 (chainChild_iterate hk t)

/-- `N_l(y) = #T^{-l}(y)`. -/
def N (l y : ℕ) : ℕ := (preds l y).card

/-- `#₂ = #{x ∈ T^{-l}(y) : x ≡ 2 (mod 3)}`. -/
def numTwo (l y : ℕ) : ℕ := ((preds l y).filter (fun x => x % 3 = 2)).card

/-- The next-trit bias `B_l(y) = 3 #₂ - N_l`. -/
def B (l y : ℕ) : ℤ := 3 * (numTwo l y : ℤ) - N l y

theorem N_succ (l y : ℕ) : N (l + 1) y = N l y + numTwo l y := by
  unfold N numTwo
  rw [preds, Finset.card_biUnion]
  · simp_rw [card_children]
    rw [Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> rfl
  · intro u _ u' _ huu'
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    rw [mem_children] at hx hx'
    exact huu' (hx.symm.trans hx')

/-- `3 N_{l+1} = 4 N_l + B_l`. -/
theorem three_mul_N_succ (l y : ℕ) : 3 * (N (l + 1) y : ℤ) = 4 * N l y + B l y := by
  rw [N_succ, B]; push_cast; ring

/-- `N_{l+1} = (4/3) N_l + B_l / 3`. -/
theorem N_succ_eq (l y : ℕ) : (N (l + 1) y : ℚ) = 4 / 3 * N l y + B l y / 3 := by
  have := three_mul_N_succ l y
  have h' : (3 : ℚ) * N (l + 1) y = 4 * N l y + (B l y : ℚ) := by exact_mod_cast this
  linarith

end BackwardChainEquidist
end CollatzConjecture

#print axioms CollatzConjecture.BackwardChainEquidist.orderOf_four
#print axioms CollatzConjecture.BackwardChainEquidist.repunit4_bijective
#print axioms CollatzConjecture.BackwardChainEquidist.chainChild_existsUnique
#print axioms CollatzConjecture.BackwardChainEquidist.chainChild_iterate
#print axioms CollatzConjecture.BackwardChainEquidist.N_succ_eq
#print axioms CollatzConjecture.BackwardChainEquidist.chainChild_mem_preds
#print axioms CollatzConjecture.BackwardChainEquidist.chainChild_bijective
