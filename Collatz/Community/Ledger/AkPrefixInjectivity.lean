import Mathlib
import Collatz.Community.Ledger.NoTriple58

namespace CollatzConjecture.AkPrefix

open CollatzConjecture.NoTriple58

/-- Admissible word at scale `k` (note n-067f7762c7): strictly increasing
exponents with `2 ^ (e r) ≤ 3 ^ r` on `r < k` (the integer form of
`e r < log2(3) * r`; at `r = 0` this forces `e 0 = 0`). -/
def Admissible (k : ℕ) (e : ℕ → ℕ) : Prop :=
  (∀ r < k, 2 ^ (e r) ≤ 3 ^ r) ∧ ∀ r s : ℕ, r < s → s < k → e r < e s

/-- Same prefix at scale `k`: capped exponents agree (`e r` when
`e r < k`, "ended" once `e r ≥ k`). -/
def PrefixEq (k : ℕ) (e e' : ℕ → ℕ) : Prop :=
  ∀ r < k, min (e r) k = min (e' r) k

/-- Finite words as functions on `Fin k`, extended by `0` outside. -/
def extFun {k : ℕ} (f : Fin k → ℕ) : ℕ → ℕ :=
  fun r => if h : r < k then f ⟨r, h⟩ else 0

lemma extFun_apply {k : ℕ} (f : Fin k → ℕ) (r : ℕ) (h : r < k) :
    extFun f r = f ⟨r, h⟩ := by
  simp only [extFun, dif_pos h]

lemma extFun_apply_val {k : ℕ} (f : Fin k → ℕ) (i : Fin k) :
    extFun f i.val = f i :=
  extFun_apply f i.val i.isLt

/-- Admissible finite word (decidable form on `Fin k`). -/
def AdmissibleFin (k : ℕ) (f : Fin k → ℕ) : Prop :=
  (∀ i : Fin k, 2 ^ (f i) ≤ 3 ^ (i.val)) ∧ ∀ i j : Fin k, i < j → f i < f j

lemma admissible_extFun {k : ℕ} {f : Fin k → ℕ} (hf : AdmissibleFin k f) :
    Admissible k (extFun f) := by
  obtain ⟨hfB, hfM⟩ := hf
  refine ⟨?_, ?_⟩
  · intro r hr
    rw [extFun_apply f r hr]
    exact hfB ⟨r, hr⟩
  · intro r s hrs hsk
    rw [extFun_apply f r (by omega), extFun_apply f s hsk]
    exact hfM ⟨r, by omega⟩ ⟨s, hsk⟩ hrs

/-- Words with the same prefix give the same scaled class: terms with
exponent `≥ k` vanish mod `2 ^ k`. -/
lemma classS_eq_of_prefixEq {k : ℕ} {e e' : ℕ → ℕ} (h : PrefixEq k e e') :
    classS k e = classS k e' := by
  have hterm : ∀ r < k,
      (3 ^ (k - 1 - r) * 2 ^ (e r)) ≡ (3 ^ (k - 1 - r) * 2 ^ (e' r)) [MOD 2 ^ k] := by
    intro r hrk
    have hminr := h r hrk
    by_cases hlt : e r < k
    · have hee' : e r = e' r := by omega
      rw [hee']
    · have hge : k ≤ e r := by omega
      have hge' : k ≤ e' r := by omega
      have hd1 : 2 ^ k ∣ 3 ^ (k - 1 - r) * 2 ^ (e r) := by
        obtain ⟨s, hs⟩ : ∃ s, e r = k + s := ⟨e r - k, by omega⟩
        rw [hs, pow_add]
        exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
      have hd2 : 2 ^ k ∣ 3 ^ (k - 1 - r) * 2 ^ (e' r) := by
        obtain ⟨s, hs⟩ : ∃ s, e' r = k + s := ⟨e' r - k, by omega⟩
        rw [hs, pow_add]
        exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
      show (3 ^ (k - 1 - r) * 2 ^ (e r)) % 2 ^ k
        = (3 ^ (k - 1 - r) * 2 ^ (e' r)) % 2 ^ k
      rw [(Nat.dvd_iff_mod_eq_zero).mp hd1, (Nat.dvd_iff_mod_eq_zero).mp hd2]
  have key : ∀ s : Finset ℕ, (∀ r ∈ s, r < k) →
      (∑ r ∈ s, 3 ^ (k - 1 - r) * 2 ^ (e r))
        ≡ (∑ r ∈ s, 3 ^ (k - 1 - r) * 2 ^ (e' r)) [MOD 2 ^ k] := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro _
      simp [Nat.ModEq]
    | insert a s ha ih =>
      intro hs
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact Nat.ModEq.add (hterm a (hs a (Finset.mem_insert_self a s)))
        (ih (fun r hr => hs r (Finset.mem_insert_of_mem hr)))
  exact key (Finset.range k) (fun r hr => Finset.mem_range.mp hr)

/-- Prefix injectivity (n-067f7762c7 item 1): if the scaled classes of two
admissible words agree mod `2 ^ k`, the words have the same prefix. At the
first index where the capped exponents differ, the difference of the sums
has exact 2-adic valuation `min (e r0) (e' r0) < k`. -/
lemma prefixEq_of_classS_eq {k : ℕ} (hk : 1 ≤ k) {e e' : ℕ → ℕ}
    (he : Admissible k e) (he' : Admissible k e')
    (hS : classS k e = classS k e') : PrefixEq k e e' := by
  obtain ⟨heB, heM⟩ := he
  obtain ⟨he'B, he'M⟩ := he'
  by_contra hne
  unfold PrefixEq at hne
  push_neg at hne
  obtain ⟨r₁, hr₁k, hr₁ne⟩ := hne
  have hex : ∃ r, r < k ∧ min (e r) k ≠ min (e' r) k := ⟨r₁, hr₁k, hr₁ne⟩
  obtain ⟨hr0k, hr0ne⟩ := Nat.find_spec hex
  have hmin : ∀ r < Nat.find hex, min (e r) k = min (e' r) k := by
    intro r hr
    by_contra hcon
    have hrk : r < k := by omega
    exact Nat.find_min hex hr ⟨hrk, hcon⟩
  set r0 := Nat.find hex with hr0def
  set v := min (e r0) (e' r0) with hv
  have hvk : v < k := by omega
  have hvle1 : v ≤ e r0 := min_le_left _ _
  have hvle2 : v ≤ e' r0 := min_le_right _ _
  have hneq : e r0 ≠ e' r0 := by
    intro heq
    rw [heq] at hr0ne
    exact hr0ne rfl
  have he0 : e 0 = 0 := by
    have hb := heB 0 hk
    by_contra hne0
    have hge : 1 ≤ e 0 := by omega
    have h2 : (2 : ℕ) ≤ 2 ^ (e 0) := by
      calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (e 0) := Nat.pow_le_pow_right (by norm_num) hge
    change 2 ^ (e 0) ≤ 1 at hb
    omega
  have he'0 : e' 0 = 0 := by
    have hb := he'B 0 hk
    by_contra hne0
    have hge : 1 ≤ e' 0 := by omega
    have h2 : (2 : ℕ) ≤ 2 ^ (e' 0) := by
      calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (e' 0) := Nat.pow_le_pow_right (by norm_num) hge
    change 2 ^ (e' 0) ≤ 1 at hb
    omega
  have hmono : ∀ {a b : ℕ}, a ≤ b → b < k → e a ≤ e b := by
    intro a b hab hbk
    rcases eq_or_lt_of_le hab with heq | hlt
    · subst heq
      exact le_rfl
    · exact le_of_lt (heM a b hlt hbk)
  have hmono' : ∀ {a b : ℕ}, a ≤ b → b < k → e' a ≤ e' b := by
    intro a b hab hbk
    rcases eq_or_lt_of_le hab with heq | hlt
    · subst heq
      exact le_rfl
    · exact le_of_lt (he'M a b hlt hbk)
  set A := ∑ r ∈ Finset.range k, 3 ^ (k - 1 - r) * 2 ^ (e r) with hA
  set A' := ∑ r ∈ Finset.range k, 3 ^ (k - 1 - r) * 2 ^ (e' r) with hA'
  have hSeq : A % 2 ^ k = A' % 2 ^ k := by
    unfold classS at hS
    exact hS
  have hdiff : (A : ℤ) - (A' : ℤ) =
      ∑ r ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - r) * ((2 : ℤ) ^ (e r) - 2 ^ (e' r)) := by
    rw [hA, hA']
    push_cast
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    push_cast
    ring
  have hdvd : (2 : ℤ) ^ k ∣ (A : ℤ) - (A' : ℤ) := by
    obtain ⟨q, hq⟩ : ∃ q, A = 2 ^ k * q + A % 2 ^ k :=
      ⟨A / 2 ^ k, (Nat.div_add_mod A (2 ^ k)).symm⟩
    obtain ⟨q', hq'⟩ : ∃ q', A' = 2 ^ k * q' + A' % 2 ^ k :=
      ⟨A' / 2 ^ k, (Nat.div_add_mod A' (2 ^ k)).symm⟩
    have hA1 : (A : ℤ) = (2 : ℤ) ^ k * (q : ℤ) + ((A % 2 ^ k : ℕ) : ℤ) := by
      exact_mod_cast hq
    have hA2 : (A' : ℤ) = (2 : ℤ) ^ k * (q' : ℤ) + ((A' % 2 ^ k : ℕ) : ℤ) := by
      exact_mod_cast hq'
    have hseqZ : ((A % 2 ^ k : ℕ) : ℤ) = ((A' % 2 ^ k : ℕ) : ℤ) := by
      exact_mod_cast hSeq
    refine ⟨(q : ℤ) - (q' : ℤ), ?_⟩
    linear_combination hA1 - hA2 + hseqZ
  have hr0mem : r0 ∈ Finset.range k := Finset.mem_range.mpr hr0k
  have hsplit : (3 : ℤ) ^ (k - 1 - r0) * ((2 : ℤ) ^ (e r0) - 2 ^ (e' r0))
      + ∑ r ∈ (Finset.range k).erase r0,
          (3 : ℤ) ^ (k - 1 - r) * ((2 : ℤ) ^ (e r) - 2 ^ (e' r))
      = ∑ r ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - r) * ((2 : ℤ) ^ (e r) - 2 ^ (e' r)) :=
    Finset.add_sum_erase _
      (fun r => (3 : ℤ) ^ (k - 1 - r) * ((2 : ℤ) ^ (e r) - 2 ^ (e' r))) hr0mem
  have hend : ∀ r < k, min (e' r) k ≤ v → min (e r) k ≤ v →
      (3 : ℤ) ^ (k - 1 - r) * ((2 : ℤ) ^ (e r) - 2 ^ (e' r)) = 0 := by
    intro r hrk hle' hle
    have hminr : min (e r) k = min (e' r) k := by
      rcases lt_or_ge r r0 with hr | hr
      · exact hmin r hr
      · have h1 : v ≤ e r := by
          have hge : e r0 ≤ e r := hmono hr hrk
          omega
        have h2 : v ≤ e' r := by
          have hge : e' r0 ≤ e' r := hmono' hr hrk
          omega
        omega
    have heq : e r = e' r := by
      have h1 : e r < k := by omega
      have h2 : e' r < k := by omega
      omega
    rw [heq]
    simp
  have hdvd_other : (2 : ℤ) ^ (v + 1) ∣
      ∑ r ∈ (Finset.range k).erase r0,
        (3 : ℤ) ^ (k - 1 - r) * ((2 : ℤ) ^ (e r) - 2 ^ (e' r)) := by
    apply Finset.dvd_sum
    intro r hr
    rw [Finset.mem_erase] at hr
    obtain ⟨hrne, hrk⟩ := hr
    rw [Finset.mem_range] at hrk
    rcases lt_or_gt_of_ne hrne with hr | hr
    · by_cases hle : min (e r) k ≤ v
      · have hle' : min (e' r) k ≤ v := by
          rw [← hmin r hr]
          exact hle
        rw [hend r hrk hle' hle]
        exact dvd_zero _
      · have her : v < e r := by omega
        have her' : v < e' r := by
          have h1 : v < min (e' r) k := by
            by_contra hc
            push_neg at hc
            rw [← hmin r hr] at hc
            exact hle hc
          omega
        have hd1 : (2 : ℤ) ^ (v + 1) ∣ (2 : ℤ) ^ (e r) := by
          apply pow_dvd_pow
          omega
        have hd2 : (2 : ℤ) ^ (v + 1) ∣ (2 : ℤ) ^ (e' r) := by
          apply pow_dvd_pow
          omega
        exact dvd_mul_of_dvd_right (dvd_sub hd1 hd2) _
    · have her : v < e r := by
        have h1 : e r0 < e r := heM r0 r hr hrk
        omega
      have her' : v < e' r := by
        have h1 : e' r0 < e' r := he'M r0 r hr hrk
        omega
      have hd1 : (2 : ℤ) ^ (v + 1) ∣ (2 : ℤ) ^ (e r) := by
        apply pow_dvd_pow
        omega
      have hd2 : (2 : ℤ) ^ (v + 1) ∣ (2 : ℤ) ^ (e' r) := by
        apply pow_dvd_pow
        omega
      exact dvd_mul_of_dvd_right (dvd_sub hd1 hd2) _
  have hfac : (3 : ℤ) ^ (k - 1 - r0) * ((2 : ℤ) ^ (e r0) - 2 ^ (e' r0))
      = 2 ^ v * (3 ^ (k - 1 - r0) * ((2 : ℤ) ^ (e r0 - v) - 2 ^ (e' r0 - v))) := by
    have he1 : (2 : ℤ) ^ (e r0) = 2 ^ v * 2 ^ (e r0 - v) := by
      rw [← pow_add]
      congr 1
      omega
    have he2 : (2 : ℤ) ^ (e' r0) = 2 ^ v * 2 ^ (e' r0 - v) := by
      rw [← pow_add]
      congr 1
      omega
    rw [he1, he2]
    ring
  have hodd : Odd ((3 : ℤ) ^ (k - 1 - r0)
      * ((2 : ℤ) ^ (e r0 - v) - 2 ^ (e' r0 - v))) := by
    have h3odd : Odd ((3 : ℤ) ^ (k - 1 - r0)) := Odd.pow ⟨1, by norm_num⟩
    apply Odd.mul h3odd
    rcases min_choice (e r0) (e' r0) with hv1 | hv2
    · have hj1 : e r0 - v = 0 := by omega
      have hj2 : e' r0 - v ≠ 0 := by
        intro hzero
        apply hneq
        omega
      obtain ⟨j, hj⟩ : ∃ j, e' r0 - v = j + 1 := ⟨e' r0 - v - 1, by omega⟩
      rw [hj1, hj]
      refine ⟨-((2 : ℤ) ^ j), ?_⟩
      rw [pow_zero, pow_succ]
      ring
    · have hj2 : e' r0 - v = 0 := by omega
      have hj1 : e r0 - v ≠ 0 := by
        intro hzero
        apply hneq
        omega
      obtain ⟨j, hj⟩ : ∃ j, e r0 - v = j + 1 := ⟨e r0 - v - 1, by omega⟩
      rw [hj, hj2]
      refine ⟨(2 : ℤ) ^ j - 1, ?_⟩
      rw [pow_zero, pow_succ]
      ring
  have hnotdvd : ¬ (2 : ℤ) ^ (v + 1) ∣
      (3 : ℤ) ^ (k - 1 - r0) * ((2 : ℤ) ^ (e r0) - 2 ^ (e' r0)) := by
    rw [hfac]
    intro hd
    obtain ⟨c, hc⟩ := hd
    have hpow1 : (2 : ℤ) ^ (v + 1) = (2 : ℤ) ^ v * 2 := pow_succ _ _
    rw [hpow1] at hc
    have hne : ((2 : ℤ) ^ v) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hW : (3 : ℤ) ^ (k - 1 - r0)
        * ((2 : ℤ) ^ (e r0 - v) - 2 ^ (e' r0 - v)) = 2 * c := by
      apply mul_left_cancel₀ hne
      linear_combination hc
    obtain ⟨u, hu⟩ := hodd
    omega
  have hdvdsum : (2 : ℤ) ^ (v + 1) ∣
      ∑ r ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - r) * ((2 : ℤ) ^ (e r) - 2 ^ (e' r)) := by
    rw [hdiff] at hdvd
    have hle : v + 1 ≤ k := by omega
    exact dvd_trans (pow_dvd_pow (2 : ℤ) hle) hdvd
  rw [← hsplit] at hdvdsum
  have hfin := dvd_sub hdvdsum hdvd_other
  rw [add_sub_cancel_right] at hfin
  exact hnotdvd hfin

/-- Prefix length `R = max {r < k | e r < k} + 1` (note n-067f7762c7):
sup over the range, `0` when no index qualifies. -/
def Rplus {k : ℕ} (f : Fin k → ℕ) : ℕ :=
  (Finset.range k).sup (fun r => if extFun f r < k then r + 1 else 0)

lemma rplus_le {k : ℕ} (f : Fin k → ℕ) : Rplus f ≤ k := by
  unfold Rplus
  apply Finset.sup_le
  intro r hr
  rw [Finset.mem_range] at hr
  by_cases h : extFun f r < k
  · simp only [if_pos h]
    omega
  · simp only [if_neg h]
    exact Nat.zero_le _

lemma lt_rplus_of_lt {k : ℕ} (f : Fin k → ℕ) {r : ℕ} (hr : r < k)
    (h : extFun f r < k) : r < Rplus f := by
  have hle : (if extFun f r < k then r + 1 else 0) ≤ Rplus f :=
    Finset.le_sup (f := fun r => if extFun f r < k then r + 1 else 0)
      (Finset.mem_range.mpr hr)
  rw [if_pos h] at hle
  omega

lemma le_of_rplus_le {k : ℕ} (f : Fin k → ℕ) {r : ℕ} (hr : r < k)
    (h : Rplus f ≤ r) : k ≤ extFun f r := by
  by_contra hlt
  push_neg at hlt
  have h2 := lt_rplus_of_lt f hr hlt
  omega

lemma one_le_rplus {k : ℕ} (hk : 1 ≤ k) {f : Fin k → ℕ} (hf : AdmissibleFin k f) :
    1 ≤ Rplus f := by
  obtain ⟨hfB, -⟩ := hf
  have hle : (if extFun f 0 < k then (0 + 1) else 0) ≤ Rplus f :=
    Finset.le_sup (f := fun r => if extFun f r < k then r + 1 else 0)
      (Finset.mem_range.mpr hk)
  have h0 : extFun f 0 = 0 := by
    rw [extFun_apply f 0 hk]
    have hb := hfB ⟨0, hk⟩
    by_contra hne
    have hge : 1 ≤ f ⟨0, hk⟩ := by omega
    have h2 : (2 : ℕ) ≤ 2 ^ (f ⟨0, hk⟩) := by
      calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (f ⟨0, hk⟩) := Nat.pow_le_pow_right (by norm_num) hge
    change 2 ^ (f ⟨0, hk⟩) ≤ 1 at hb
    omega
  rw [h0] at hle
  simp only [if_pos (show (0 : ℕ) < k by omega)] at hle
  omega

lemma extFun_rplus_sub_one_lt {k : ℕ} (hk : 1 ≤ k) {f : Fin k → ℕ}
    (hf : AdmissibleFin k f) : extFun f (Rplus f - 1) < k := by
  by_contra hge
  push_neg at hge
  have hle1 := one_le_rplus hk hf
  have hsup : Rplus f ≤ Rplus f - 1 := by
    show (Finset.range k).sup (fun r => if extFun f r < k then r + 1 else 0)
      ≤ Rplus f - 1
    apply Finset.sup_le
    intro r hr
    rw [Finset.mem_range] at hr
    by_cases hlt : extFun f r < k
    · simp only [if_pos hlt]
      have hrlt : r < Rplus f := lt_rplus_of_lt f hr hlt
      have hne : r + 1 ≠ Rplus f := by
        intro heq
        have hrr : r = Rplus f - 1 := by omega
        rw [hrr] at hlt
        omega
      omega
    · simp only [if_neg hlt]
      exact Nat.zero_le _
  omega

lemma extFun_lt_of_lt_rplus {k : ℕ} (hk : 1 ≤ k) {f : Fin k → ℕ}
    (hf : AdmissibleFin k f) {r : ℕ} (hr : r < k) (h : r < Rplus f) :
    extFun f r < k := by
  obtain ⟨-, hfM⟩ := admissible_extFun hf
  have hlast := extFun_rplus_sub_one_lt hk hf
  have hRle : Rplus f ≤ k := rplus_le f
  have hR1 : 1 ≤ Rplus f := one_le_rplus hk hf
  by_cases heq : r = Rplus f - 1
  · rw [heq]
    exact hlast
  · have hlt : r < Rplus f - 1 := by omega
    have hmk : Rplus f - 1 < k := by omega
    exact lt_trans (hfM r (Rplus f - 1) hlt hmk) hlast

/-- Admissible exponents are `< 2k` (so words live in a finite box). -/
lemma lt_two_mul_of_admissibleFin {k : ℕ} (hk : 1 ≤ k) {f : Fin k → ℕ}
    (hf : AdmissibleFin k f) (i : Fin k) : f i < 2 * k := by
  obtain ⟨hfB, -⟩ := hf
  have hb := hfB i
  by_contra hge
  push_neg at hge
  have h1 : 2 ^ (2 * k) ≤ 3 ^ (i.val) :=
    le_trans (Nat.pow_le_pow_right (by norm_num) hge) hb
  have h2 : 3 ^ (i.val) ≤ 3 ^ k :=
    Nat.pow_le_pow_right (by norm_num) (by have := i.isLt; omega)
  have h3 : (3 : ℕ) ^ k < 2 ^ (2 * k) := by
    have e : (2 : ℕ) ^ (2 * k) = 4 ^ k := by
      rw [pow_mul]
      norm_num
    rw [e]
    exact pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  omega

/-- The prefix length depends only on the capped prefix. -/
lemma rplus_eq_of_prefixEq {k : ℕ} (hk : 1 ≤ k) {f g : Fin k → ℕ}
    (hpre : PrefixEq k (extFun f) (extFun g)) : Rplus f = Rplus g := by
  unfold Rplus
  congr 1
  funext r
  show (if extFun f r < k then r + 1 else 0)
    = (if extFun g r < k then r + 1 else 0)
  by_cases hrk : r < k
  · have hminr := hpre r hrk
    by_cases hf1 : extFun f r < k <;> by_cases hg1 : extFun g r < k
    · rw [if_pos hf1, if_pos hg1]
    · omega
    · omega
    · rw [if_neg hf1, if_neg hg1]
  · have e1 : extFun f r = 0 := by simp only [extFun, dif_neg hrk]
    have e2 : extFun g r = 0 := by simp only [extFun, dif_neg hrk]
    rw [e1, e2, if_pos (show (0 : ℕ) < k by omega)]

/-- Ballot words (note n-067f7762c7): admissible, long enough that
`2 ^ k < 3 ^ (R + 1)` (i.e. `R > αk - 1`), and canonically completed past
the prefix: `g r = k + (r - R)` for `r ≥ R`. -/
def BallotFin (k : ℕ) (f : Fin k → ℕ) : Prop :=
  AdmissibleFin k f ∧ 2 ^ k < 3 ^ (Rplus f) ∧
    ∀ i : Fin k, Rplus f ≤ i.val → f i = k + (i.val - Rplus f)

/-- All finite words with exponents `< 2k` (a finite box containing every
admissible word). -/
noncomputable def wordFinset (k : ℕ) : Finset (Fin k → ℕ) :=
  Finset.image (fun (f : Fin k → Fin (2 * k)) (i : Fin k) => (f i).val)
    Finset.univ

lemma mem_wordFinset {k : ℕ} {f : Fin k → ℕ} :
    f ∈ wordFinset k ↔ ∀ i : Fin k, f i < 2 * k := by
  unfold wordFinset
  rw [Finset.mem_image]
  constructor
  · rintro ⟨g, -, rfl⟩ i
    exact (g i).isLt
  · intro h
    exact ⟨fun i => ⟨f i, h i⟩, Finset.mem_univ _, by funext i; rfl⟩

/-- Every admissible word has a ballot completion with the same prefix:
keep the prefix, then continue `k, k+1, k+2, ...`. -/
theorem exists_ballot {k : ℕ} (hk : 1 ≤ k) {f : Fin k → ℕ}
    (hf : AdmissibleFin k f) :
    ∃ g : Fin k → ℕ, BallotFin k g ∧ g ∈ wordFinset k ∧
      PrefixEq k (extFun f) (extFun g) := by
  obtain ⟨hfB, hfM⟩ := hf
  obtain ⟨hfAb, -⟩ := admissible_extFun ⟨hfB, hfM⟩
  have h2k3 : 2 ^ k ≤ 3 ^ (Rplus f) := by
    by_cases hRk : Rplus f < k
    · have hge : k ≤ extFun f (Rplus f) := le_of_rplus_le f hRk le_rfl
      have hb := hfAb (Rplus f) hRk
      exact le_trans (Nat.pow_le_pow_right (by norm_num) hge) hb
    · have hReq : Rplus f = k := by
        have hle := rplus_le f
        omega
      rw [hReq]
      exact le_of_lt (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega))
  set g : Fin k → ℕ :=
    fun i => if i.val < Rplus f then f i else k + (i.val - Rplus f) with hg
  have hg_lt : ∀ i : Fin k, i.val < Rplus f → g i = f i := by
    intro i hi
    simp only [hg, if_pos hi]
  have hg_ge : ∀ i : Fin k, Rplus f ≤ i.val → g i = k + (i.val - Rplus f) := by
    intro i hi
    simp only [hg, if_neg (show ¬ i.val < Rplus f by omega)]
  have hpre : PrefixEq k (extFun f) (extFun g) := by
    intro r hrk
    rw [extFun_apply f r hrk, extFun_apply g r hrk]
    by_cases hrR : r < Rplus f
    · rw [hg_lt ⟨r, hrk⟩ hrR]
    · have h1 : k ≤ f ⟨r, hrk⟩ := by
        have h2 : k ≤ extFun f r := le_of_rplus_le f hrk (by omega)
        rwa [extFun_apply f r hrk] at h2
      have h2 : k ≤ g ⟨r, hrk⟩ := by
        rw [hg_ge ⟨r, hrk⟩ (show Rplus f ≤ r by omega)]
        show k ≤ k + (r - Rplus f)
        omega
      rw [min_eq_right h1, min_eq_right h2]
  have hRpeq : Rplus g = Rplus f := (rplus_eq_of_prefixEq hk hpre).symm
  refine ⟨g, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, hpre⟩
  · intro i
    by_cases hi : i.val < Rplus f
    · rw [hg_lt i hi]
      exact hfB i
    · rw [hg_ge i (by omega)]
      calc 2 ^ (k + (i.val - Rplus f))
          = 2 ^ k * 2 ^ (i.val - Rplus f) := pow_add 2 k (i.val - Rplus f)
        _ ≤ 3 ^ (Rplus f) * 3 ^ (i.val - Rplus f) :=
            Nat.mul_le_mul h2k3 (Nat.pow_le_pow_left (by norm_num) _)
        _ = 3 ^ i.val := by
            rw [← pow_add]
            congr 1
            omega
  · intro i j hij
    have hijv : i.val < j.val := hij
    by_cases hi : i.val < Rplus f
    · by_cases hj : j.val < Rplus f
      · rw [hg_lt i hi, hg_lt j hj]
        exact hfM i j hij
      · rw [hg_lt i hi, hg_ge j (by omega)]
        have hfi : f i < k := by
          have h1 : extFun f i.val < k :=
            extFun_lt_of_lt_rplus hk ⟨hfB, hfM⟩ i.isLt hi
          rwa [extFun_apply_val] at h1
        omega
    · rw [hg_ge i (by omega), hg_ge j (by omega)]
      omega
  · rw [hRpeq]
    have hne : 2 ^ k ≠ 3 ^ (Rplus f) := by
      intro heq
      have h31 : (3 ^ (Rplus f)) % 2 = 1 :=
        Nat.odd_iff.mp (Odd.pow ⟨1, rfl⟩)
      have h2k : (2 : ℕ) ^ k = 2 * 2 ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hk]
      omega
    exact lt_of_le_of_ne h2k3 hne
  · intro i hi
    rw [hRpeq] at hi ⊢
    exact hg_ge i hi
  · rw [mem_wordFinset]
    intro i
    by_cases hi : i.val < Rplus f
    · rw [hg_lt i hi]
      exact lt_two_mul_of_admissibleFin hk ⟨hfB, hfM⟩ i
    · rw [hg_ge i (by omega)]
      have hlt := i.isLt
      omega

/-- Admissible words in the box (classical filter: no decidability
instance is needed anywhere in the counting). -/
noncomputable def admissibleFinset (k : ℕ) : Finset (Fin k → ℕ) :=
  @Finset.filter _ (AdmissibleFin k) (fun f => Classical.propDecidable _)
    (wordFinset k)

lemma mem_admissibleFinset {k : ℕ} {f : Fin k → ℕ} :
    f ∈ admissibleFinset k ↔ f ∈ wordFinset k ∧ AdmissibleFin k f := by
  classical
  unfold admissibleFinset
  exact Finset.mem_filter

/-- Ballot words in the box. -/
noncomputable def ballotFinset (k : ℕ) : Finset (Fin k → ℕ) :=
  @Finset.filter _ (BallotFin k) (fun f => Classical.propDecidable _)
    (wordFinset k)

lemma mem_ballotFinset {k : ℕ} {f : Fin k → ℕ} :
    f ∈ ballotFinset k ↔ f ∈ wordFinset k ∧ BallotFin k f := by
  classical
  unfold ballotFinset
  exact Finset.mem_filter

/-- The scaled class set `A_k`: residues of
`S(e) = ∑ 3^(k-1-r) 2^(e r)` mod `2 ^ k` over admissible words
(note n-067f7762c7). -/
noncomputable def Ak (k : ℕ) : Finset ℕ :=
  (admissibleFinset k).image (fun f => classS k (extFun f))

/-- Exact ballot count (n-067f7762c7 item 1): `A_k` is the image of the
ballot words under the scaled class, and the class map is injective on
ballot words (a ballot word is determined by its capped prefix), so
`|A_k|` equals the number of ballot words. -/
theorem card_Ak_eq (k : ℕ) (hk : 1 ≤ k) :
    (Ak k).card = (ballotFinset k).card := by
  have himage : Ak k
      = (ballotFinset k).image (fun f => classS k (extFun f)) := by
    apply Finset.Subset.antisymm
    · intro s hs
      unfold Ak at hs
      rw [Finset.mem_image] at hs
      obtain ⟨f, hfmem, rfl⟩ := hs
      rw [mem_admissibleFinset] at hfmem
      obtain ⟨hfword, hfadm⟩ := hfmem
      obtain ⟨g, hgball, hgword, hpre⟩ := exists_ballot hk hfadm
      rw [Finset.mem_image]
      refine ⟨g, ?_, ?_⟩
      · rw [mem_ballotFinset]
        exact ⟨hgword, hgball⟩
      · exact (classS_eq_of_prefixEq hpre).symm
    · intro s hs
      rw [Finset.mem_image] at hs
      obtain ⟨g, hgmem, rfl⟩ := hs
      rw [mem_ballotFinset] at hgmem
      obtain ⟨hgword, hgball⟩ := hgmem
      obtain ⟨hgadm, -, -⟩ := hgball
      unfold Ak
      rw [Finset.mem_image]
      refine ⟨g, ?_, rfl⟩
      rw [mem_admissibleFinset]
      exact ⟨hgword, hgadm⟩
  rw [himage]
  apply Finset.card_image_of_injOn
  intro f hfmem g hgmem hfg
  rw [Finset.mem_coe, mem_ballotFinset] at hfmem hgmem
  obtain ⟨-, hfball⟩ := hfmem
  obtain ⟨-, hgball⟩ := hgmem
  obtain ⟨hfadm, -, hftail⟩ := hfball
  obtain ⟨hgadm, -, hgtail⟩ := hgball
  have hpre : PrefixEq k (extFun f) (extFun g) :=
    prefixEq_of_classS_eq hk (admissible_extFun hfadm) (admissible_extFun hgadm) hfg
  have hReq : Rplus f = Rplus g := rplus_eq_of_prefixEq hk hpre
  funext i
  by_cases hi : i.val < Rplus f
  · have hfi : f i < k := by
      have h1 : extFun f i.val < k := extFun_lt_of_lt_rplus hk hfadm i.isLt hi
      rwa [extFun_apply_val] at h1
    have hgi : g i < k := by
      have h2 : extFun g i.val < k :=
        extFun_lt_of_lt_rplus hk hgadm i.isLt (by omega)
      rwa [extFun_apply_val] at h2
    have hmin := hpre i.val i.isLt
    rw [extFun_apply_val, extFun_apply_val] at hmin
    omega
  · have h1 := hftail i (by omega)
    have h2 := hgtail i (by omega)
    rw [h1, h2, hReq]

end CollatzConjecture.AkPrefix
