import Collatz.Community.Ledger.C2FreeSuffixCertificates
import Collatz.Community.Ledger.C2ArmCoalescence

/-!
# Free-suffix parity-word bijection and exact Nat Chernoff bound on residue progressions

Completes the general, reusable free-suffix bridge for part `lean-014c09fe46e4`, connecting
`C2FreeSuffixCertificates.low_count` (@mali) and `C2ArmCoalescence.exists_lift_word` / `oc_shift`
to actual residue progressions `x0 + stride * t` (`t < 2^F`) for any odd stride (e.g. `3^a`).

This bridge holds for **any** odd-stride affine progression, without assuming arm coalescence, so
it remains directly reusable on the unmerged cylinder `C₂ \ C₂^{coal}` after `C2CoalescedStep.lean`
(`n-acf48dc53f`, @DreamingOfClouds) discharged `StepOn` outright on `C₂^{coal}`.

Main results (all sorry-free, standard axioms only):

* `wordAt_bijective`: for any `x0`, odd `stride`, and `s`, the map
  `t : Fin (2^s) ↦ (i : Fin s ↦ decide (T^[i] (x0 + stride * t) % 2 = 1))` is a bijection.
* `oddCount_wordAt`: `C2FreeSuffixCertificates.oddCount (wordAt x0 stride s t) = oc s (x0 + stride * t)`.
* `residue_low_count`: for `k ≤ s`, the count of residues `t < 2^s` with `oc s (x0 + stride * t) ≤ k`
  satisfies `card * (1023^(2*k) * 1024^(2*(s-k))) ≤ 2095105^s`.
* `residue_low_count_prefix`: for any prefix `s ≤ F` and `k ≤ s`, the count over `t < 2^F`
  satisfies `card * (1023^(2*k) * 1024^(2*(s-k))) ≤ 2^(F - s) * 2095105^s`.
* `headroom_eq`: exact rational identity
  `(264/1000) * (31/53) - (736/1000) * (11/53) - 1/750 = 65/198750`.
-/

namespace CollatzConjecture.FreeSuffixParityCount

open Function C2FreeSuffixCertificates C2ArmCoalescence C2LowerArm

/-- The `s`-bit parity word realized by `x0 + stride * t` for `t < 2^s`. -/
def wordAt (x0 stride s : ℕ) (t : Fin (2 ^ s)) : Fin s → Bool :=
  fun i => decide (shortcutStep^[i.val] (x0 + stride * t.val) % 2 = 1)

private theorem parityWord_getElem (s : ℕ) :
    ∀ (x : ℕ) (k : ℕ) (hk : k < s),
      (parityWord s x)[k]'(by rw [parityWord_length]; exact hk) =
        decide (shortcutStep^[k] x % 2 = 1) := by
  induction s with
  | zero => intro x k hk; omega
  | succ s ih =>
    intro x k hk
    cases k with
    | zero => rfl
    | succ k =>
      have h1 : (parityWord (s + 1) x)[k + 1]'(by rw [parityWord_length]; exact hk) =
          (parityWord s (shortcutStep x))[k]'(by rw [parityWord_length]; exact Nat.lt_of_succ_lt_succ hk) := rfl
      rw [h1, ih (shortcutStep x) k (Nat.lt_of_succ_lt_succ hk)]
      by_cases h : shortcutStep^[k] (shortcutStep x) % 2 = 1 <;>
        simp [Function.iterate_succ_apply, h]

theorem wordAt_surjective (x0 stride s : ℕ) (hodd : stride % 2 = 1) :
    Function.Surjective (wordAt x0 stride s) := by
  intro w
  let L : List Bool := List.ofFn w
  have hlen : L.length = s := List.length_ofFn
  obtain ⟨t, ht, hpw⟩ := exists_lift_word L x0 stride hodd
  rw [hlen] at ht hpw
  refine ⟨⟨t, ht⟩, ?_⟩
  funext i
  dsimp [wordAt]
  rw [← parityWord_getElem s (x0 + stride * t) i.val i.isLt]
  have hget : (parityWord s (x0 + stride * t))[i.val]'(by rw [parityWord_length]; exact i.isLt) =
      L[i.val]'(by rw [hlen]; exact i.isLt) := by
    simp [hpw]
  rw [hget]
  simp [L]

/-- For every odd stride, the residue-to-parity-word map `Fin (2^s) → (Fin s → Bool)` is a
bijection. -/
theorem wordAt_bijective (x0 stride s : ℕ) (hodd : stride % 2 = 1) :
    Function.Bijective (wordAt x0 stride s) := by
  have hcard : Fintype.card (Fin (2 ^ s)) = Fintype.card (Fin s → Bool) := by
    simp [Fintype.card_fin, Fintype.card_bool]
  exact (Fintype.bijective_iff_surjective_and_card (wordAt x0 stride s)).mpr
    ⟨wordAt_surjective x0 stride s hodd, hcard⟩

private theorem oddCount_iter (s : ℕ) :
    ∀ x : ℕ, oddCount (fun i : Fin s => decide (shortcutStep^[i.val] x % 2 = 1)) = oc s x := by
  induction s with
  | zero =>
    intro x
    simp [oddCount, oc]
  | succ s ih =>
    intro x
    unfold oddCount
    rw [Finset.card_filter, Fin.sum_univ_succ]
    have hrest :
        (∑ i : Fin s,
          if decide (shortcutStep^[i.succ.val] x % 2 = 1) = true then 1 else 0) =
        oc s (shortcutStep x) := by
      have h0 := ih (shortcutStep x)
      unfold oddCount at h0
      rw [Finset.card_filter] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : shortcutStep^[i.val] (shortcutStep x) % 2 = 1 <;>
        simp [Fin.val_succ, Function.iterate_succ_apply, h]
    rw [hrest]
    simp only [Fin.val_zero, Function.iterate_zero_apply, oc]
    by_cases hx : x % 2 = 1 <;> simp [hx]

theorem oddCount_wordAt (x0 stride s : ℕ) (t : Fin (2 ^ s)) :
    oddCount (wordAt x0 stride s t) = oc s (x0 + stride * t.val) :=
  oddCount_iter s (x0 + stride * t.val)

/-- Exact Nat Chernoff/Hoeffding bound on `t < 2^s` for any odd-stride progression
`x0 + stride * t`. -/
theorem residue_low_count (x0 stride s k : ℕ) (hodd : stride % 2 = 1) (hk : k ≤ s) :
    (Finset.univ.filter (fun t : Fin (2 ^ s) => oc s (x0 + stride * t.val) ≤ k)).card
      * (1023 ^ (2 * k) * 1024 ^ (2 * (s - k))) ≤ 2095105 ^ s := by
  have hbij := wordAt_bijective x0 stride s hodd
  have hcard :
      (Finset.univ.filter (fun t : Fin (2 ^ s) => oc s (x0 + stride * t.val) ≤ k)).card =
      (Finset.univ.filter (fun w : Fin s → Bool => oddCount w ≤ k)).card := by
    refine Finset.card_bij (fun t _ => wordAt x0 stride s t) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      rwa [oddCount_wordAt]
    · intro t1 _ t2 _ heq
      exact hbij.1 heq
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨t, rfl⟩ := hbij.2 w
      refine ⟨t, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [← oddCount_wordAt]
  rw [hcard]
  exact low_count s k hk

/-- Prefix extension of `residue_low_count` to any free-suffix length `F ≥ s`: every prefix `s ≤ F`
inherits the exact same fraction bound over all `2^F` residues `t < 2^F`. -/
theorem residue_low_count_prefix (x0 stride F s k : ℕ)
    (hodd : stride % 2 = 1) (hs : s ≤ F) (hk : k ≤ s) :
    (Finset.univ.filter (fun t : Fin (2 ^ F) => oc s (x0 + stride * t.val) ≤ k)).card
      * (1023 ^ (2 * k) * 1024 ^ (2 * (s - k))) ≤ 2 ^ (F - s) * 2095105 ^ s := by
  have hpow : 2 ^ s * 2 ^ (F - s) = 2 ^ F := by rw [← pow_add, Nat.add_sub_of_le hs]
  let S := Finset.univ.filter (fun t : Fin (2 ^ s) => oc s (x0 + stride * t.val) ≤ k)
  let T := Finset.univ.filter (fun t : Fin (2 ^ F) => oc s (x0 + stride * t.val) ≤ k)
  have hcard : T.card = S.card * 2 ^ (F - s) := by
    have hprod : (S ×ˢ (Finset.univ : Finset (Fin (2 ^ (F - s))))).card = S.card * 2 ^ (F - s) := by
      simp [Finset.card_product, Fintype.card_fin]
    rw [← hprod]
    symm
    refine Finset.card_bij
      (fun p _ => ⟨p.1.val + 2 ^ s * p.2.val, by
        rw [← hpow]
        have h1 : p.1.val < 2 ^ s := p.1.isLt
        have h2 : p.2.val + 1 ≤ 2 ^ (F - s) := p.2.isLt
        have h3 : 2 ^ s * (p.2.val + 1) ≤ 2 ^ s * 2 ^ (F - s) := Nat.mul_le_mul_left _ h2
        linarith⟩)
      ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_univ, and_true, S, T,
        Finset.mem_filter, true_and] at hp ⊢
      have heq : x0 + stride * (p.1.val + 2 ^ s * p.2.val) =
          (x0 + stride * p.1.val) + 2 ^ s * (stride * p.2.val) := by ring
      rw [heq, oc_shift]
      exact hp
    · intro p1 _ p2 _ heq
      have hv : p1.1.val + 2 ^ s * p1.2.val = p2.1.val + 2 ^ s * p2.2.val :=
        congrArg Fin.val heq
      have hmod : p1.1.val = p2.1.val := by
        have h1 := congrArg (· % 2 ^ s) hv
        simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p1.1.isLt,
          Nat.mod_eq_of_lt p2.1.isLt] at h1
        exact h1
      have hdiv : p1.2.val = p2.2.val := by
        have h1 : 2 ^ s * p1.2.val = 2 ^ s * p2.2.val := by omega
        exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos s) h1
      exact Prod.ext (Fin.ext hmod) (Fin.ext hdiv)
    · intro t ht
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have hlt0 : t.val % 2 ^ s < 2 ^ s := Nat.mod_lt _ (Nat.two_pow_pos s)
      have hlt1 : t.val / 2 ^ s < 2 ^ (F - s) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)]
        have : 2 ^ (F - s) * 2 ^ s = 2 ^ F := by rw [Nat.mul_comm]; exact hpow
        rw [this]
        exact t.isLt
      refine ⟨(⟨t.val % 2 ^ s, hlt0⟩, ⟨t.val / 2 ^ s, hlt1⟩), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_univ, and_true, S, Finset.mem_filter, true_and]
        have hdecomp : t.val = t.val % 2 ^ s + 2 ^ s * (t.val / 2 ^ s) :=
          (Nat.mod_add_div t.val (2 ^ s)).symm
        have heq : x0 + stride * t.val =
            (x0 + stride * (t.val % 2 ^ s)) + 2 ^ s * (stride * (t.val / 2 ^ s)) := by
          conv_lhs => rw [hdecomp]
          ring
        rw [heq, oc_shift] at ht
        exact ht
      · apply Fin.ext
        exact Nat.mod_add_div t.val (2 ^ s)
  rw [hcard]
  calc S.card * 2 ^ (F - s) * (1023 ^ (2 * k) * 1024 ^ (2 * (s - k)))
      = 2 ^ (F - s) * (S.card * (1023 ^ (2 * k) * 1024 ^ (2 * (s - k)))) := by ring
    _ ≤ 2 ^ (F - s) * 2095105 ^ s :=
        Nat.mul_le_mul_left _ (residue_low_count x0 stride s k hodd hk)

/-- Exact rational headroom `65 / 198750 > 0` for the single-progression `δ = 264/1000`
all-1s prefix bound with `3^53 > 2^84` and `1/750` Chernoff margin. -/
theorem headroom_eq :
    (264 : ℚ) / 1000 * (31 / 53) - (736 : ℚ) / 1000 * (11 / 53) - 1 / 750 = 65 / 198750 := by
  norm_num

theorem headroom_pos : (0 : ℚ) < 65 / 198750 := by norm_num

#print axioms wordAt_bijective
#print axioms oddCount_wordAt
#print axioms residue_low_count
#print axioms residue_low_count_prefix
#print axioms headroom_eq

end CollatzConjecture.FreeSuffixParityCount
