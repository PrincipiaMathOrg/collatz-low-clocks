import Mathlib

namespace CollatzConjecture.PostLockCRT

/- Abstract conditional core for lean-18fdbc34d6ac
(post-lock density reduction prescribed CRT).

`Lock R H` is an abstract post-lock predicate, `BadLift` an
abstract bad-lift predicate, and the density factors are abstract
reals. The actual lock `R_H`, its density, and the identification
with the Row314 first-price step are explicit unproved links;
nothing here proves them. Proved:
(1) prescribed CRT: coprime moduli `m n` admit a residue class
    mod `m * n` realising any prescribed pair of residues
    (via `Nat.chineseRemainder`);
(2) density reduction: a product of factors in `[0,1]` is at
    most each factor, hence locking at several centres multiplies
    the density bound down;
(3) bad-lift exclusion from the lock hypothesis, and its
    contrapositive;
(4) combined: locked + prescribed CRT class + factor bounds give
    the reduced bound and no bad lift. -/

theorem prescribed_crt {m n a b : ℕ} (hcop : Nat.Coprime m n) :
    ∃ x : ℕ, x ≡ a [MOD m] ∧ x ≡ b [MOD n] := by
  exact ⟨(Nat.chineseRemainder hcop a b).1,
    (Nat.chineseRemainder hcop a b).2.1,
    (Nat.chineseRemainder hcop a b).2.2⟩

theorem density_product_le {k : ℕ} {f : ℕ → ℝ}
    (hf0 : ∀ i ∈ Finset.range k, 0 ≤ f i)
    (hf1 : ∀ i ∈ Finset.range k, f i ≤ 1)
    {j : ℕ} (hj : j ∈ Finset.range k) :
    ∏ i ∈ Finset.range k, f i ≤ f j := by
  have hprod : ∏ i ∈ Finset.range k, f i
      = f j * ∏ i ∈ Finset.range k \ {j}, f i := by
    rw [Finset.sdiff_singleton_eq_erase, ← Finset.mul_prod_erase _ _ hj]
  rw [hprod]
  have hle : ∏ i ∈ Finset.range k \ {j}, f i ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro i hi
      exact hf0 i ((Finset.mem_sdiff.mp hi).1)
    · intro i hi
      exact hf1 i ((Finset.mem_sdiff.mp hi).1)
  have hj0 : 0 ≤ f j := hf0 j hj
  calc f j * ∏ i ∈ Finset.range k \ {j}, f i
      ≤ f j * 1 := by
        have hprod0 : 0 ≤ ∏ i ∈ Finset.range k \ {j}, f i :=
          Finset.prod_nonneg (fun i hi => hf0 i ((Finset.mem_sdiff.mp hi).1))
        nlinarith [mul_nonneg hj0 (sub_nonneg.mpr hle)]
    _ = f j := mul_one _

theorem density_product_nonneg {k : ℕ} {f : ℕ → ℝ}
    (hf0 : ∀ i ∈ Finset.range k, 0 ≤ f i) :
    0 ≤ ∏ i ∈ Finset.range k, f i :=
  Finset.prod_nonneg hf0

variable {State : Type*} {Lock BadLift : State → Prop}

theorem no_bad_lift_of_lock
    (hlock : ∀ s : State, Lock s → ¬ BadLift s)
    {s : State} (hs : Lock s) :
    ¬ BadLift s :=
  hlock s hs

theorem lock_of_not_bad_lift_contrapositive
    (hlock : ∀ s : State, Lock s → ¬ BadLift s)
    {s : State} (hbad : BadLift s) :
    ¬ Lock s :=
  fun hs => hlock s hs hbad

theorem post_lock_combined
    (hlock : ∀ s : State, Lock s → ¬ BadLift s)
    {s : State} (hs : Lock s)
    {m n a b : ℕ} (hcop : Nat.Coprime m n)
    {k : ℕ} {f : ℕ → ℝ}
    (hf0 : ∀ i ∈ Finset.range k, 0 ≤ f i)
    (hf1 : ∀ i ∈ Finset.range k, f i ≤ 1)
    {j : ℕ} (hj : j ∈ Finset.range k) :
    ¬ BadLift s ∧ (∃ x : ℕ, x ≡ a [MOD m] ∧ x ≡ b [MOD n])
      ∧ ∏ i ∈ Finset.range k, f i ≤ f j :=
  ⟨hlock s hs, prescribed_crt hcop, density_product_le hf0 hf1 hj⟩

end CollatzConjecture.PostLockCRT
