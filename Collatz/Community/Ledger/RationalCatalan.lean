import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Rational Catalan lemma, stage (1) of Principia part `lean-cc4683a5f0f8`,
formalizing jackrichardson's statement in findings note `n-88b3126571`:
for coprime `o e`, exactly `Nat.choose (o+e) e / (o+e)` words with `o`
letters `O` (`true`) and `e` letters `E` (`false`) satisfy
`e * o_j - o * e_j > 0` for every proper prefix `j`.
Words are functions `ZMod (o+e) → Bool`; the prefix score at `j` is
`∑ i ∈ range j, step (f i)`.  Stages (2)-(3) (E exponent bounds) are
not included.
-/

namespace RationalCatalan

open Finset

/-- Step value: `O` contributes `e`, `E` contributes `-o`. -/
def step (o e : ℕ) (b : Bool) : ℤ := if b then e else -o

/-- Prefix score `s_j = e * o_j - o * e_j`. -/
def score (o e : ℕ) (f : ZMod (o + e) → Bool) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range k, step o e (f i)

/-- Good word: every proper prefix has positive score. -/
def Good (o e : ℕ) (f : ZMod (o + e) → Bool) : Prop :=
  ∀ j ∈ Finset.range (o + e), 1 ≤ j → 0 < score o e f j

/-- Cyclic shift of a word. -/
def rot {o e : ℕ} (m : ZMod (o + e)) (f : ZMod (o + e) → Bool) :
    ZMod (o + e) → Bool :=
  fun i => f (i + m)

/-- A word with exactly `o` letters `O`. -/
def Word (o e : ℕ) [NeZero (o + e)] (f : ZMod (o + e) → Bool) : Prop :=
  (Finset.univ.filter fun i => f i = true).card = o

instance (o e : ℕ) [NeZero (o + e)] : DecidablePred (Word o e) :=
  fun f => inferInstanceAs (Decidable (_ = o))

instance (o e : ℕ) : DecidablePred (Good o e) :=
  fun f => inferInstanceAs (Decidable (∀ j ∈ Finset.range (o + e), 1 ≤ j →
    0 < score o e f j))

instance (o e : ℕ) [NeZero (o + e)] (f : ZMod (o + e) → Bool) : Decidable (Word o e f) :=
  inferInstanceAs (Decidable (_ = o))

instance (o e : ℕ) (f : ZMod (o + e) → Bool) : Decidable (Good o e f) :=
  inferInstanceAs (Decidable (∀ j ∈ Finset.range (o + e), 1 ≤ j →
    0 < score o e f j))

section Core

variable {o e : ℕ} [NeZero (o + e)] (ho : 0 < o) (he : 0 < e) (hcop : Nat.Coprime o e)

private lemma score_add (f : ZMod (o + e) → Bool) (a b : ℕ) :
    score o e f (a + b) =
      score o e f a + ∑ i ∈ Finset.range b, step o e (f ((a + i : ℕ) : ZMod (o + e))) := by
  simp only [score, Finset.sum_range_add]

/-- Number of `O` letters in the first `k` positions. -/
private def oCount (f : ZMod (o + e) → Bool) (k : ℕ) : ℕ :=
  ((Finset.range k).filter fun i : ℕ => f (i : ZMod (o + e)) = true).card

private lemma oCount_le (f : ZMod (o + e) → Bool) (k : ℕ) : oCount f k ≤ k := by
  unfold oCount
  exact le_trans (Finset.card_filter_le _ _) (le_of_eq (Finset.card_range k))

private lemma oCount_mono (f : ZMod (o + e) → Bool) {a b : ℕ} (h : a ≤ b) :
    oCount f a ≤ oCount f b := by
  apply Finset.card_le_card
  apply Finset.filter_subset_filter
  intro x hx
  simp only [Finset.mem_range] at hx ⊢
  omega

private lemma falseCount_mono (f : ZMod (o + e) → Bool) {a b : ℕ} (h : a ≤ b) :
    a - oCount f a ≤ b - oCount f b := by
  have h1 : ((Finset.range a).filter fun i : ℕ => ¬ f (i : ZMod (o + e)) = true).card ≤
      ((Finset.range b).filter fun i : ℕ => ¬ f (i : ZMod (o + e)) = true).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (by
      intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega))
  have h2 := Finset.card_filter_add_card_filter_not
    (fun i : ℕ => f (i : ZMod (o + e)) = true) (s := Finset.range a)
  have h3 := Finset.card_filter_add_card_filter_not
    (fun i : ℕ => f (i : ZMod (o + e)) = true) (s := Finset.range b)
  simp only [Finset.card_range] at h2 h3
  unfold oCount
  omega

private lemma score_eq (f : ZMod (o + e) → Bool) (k : ℕ) :
    score o e f k = e * oCount f k - o * (k - oCount f k : ℕ) := by
  induction k with
  | zero => simp [score, oCount]
  | succ k ih =>
    have hle : oCount f k ≤ k := oCount_le f k
    rw [score, Finset.sum_range_succ, ← score]
    by_cases hb : f (k : ZMod (o + e)) = true
    · have hoc : oCount f (k + 1) = oCount f k + 1 := by
        unfold oCount
        rw [Finset.range_add_one, Finset.filter_insert]
        simp [hb]
      rw [ih, hoc]
      have : ((k + 1 - (oCount f k + 1) : ℕ) : ℤ) = (k - oCount f k : ℕ) := by
        rw [Nat.add_sub_add_right]
      rw [this]
      simp [step, hb]
      ring
    · have hoc : oCount f (k + 1) = oCount f k := by
        unfold oCount
        rw [Finset.range_add_one, Finset.filter_insert]
        simp [hb]
      rw [ih, hoc]
      have h1 : ((k + 1 - oCount f k : ℕ) : ℤ) = (k - oCount f k : ℕ) + 1 := by
        rw [Nat.cast_sub (by omega : oCount f k ≤ k + 1),
          Nat.cast_sub hle]
        push_cast
        ring
      rw [h1]
      have hb' : f (k : ZMod (o + e)) = false := by
        cases h : f (k : ZMod (o + e)) with
        | false => rfl
        | true => exact absurd h hb
      simp [step, hb']
      ring

private lemma oCount_full (ho : 0 < o) (he : 0 < e) {f : ZMod (o + e) → Bool} (hf : Word o e f) :
    oCount f (o + e) = o := by
  haveI : NeZero (o + e) := ⟨by omega⟩
  unfold oCount
  have hf' : (Finset.univ.filter fun i => f i = true).card = o := hf
  conv_rhs => rw [← hf']
  apply Finset.card_bij (fun (i : ℕ) _ => (i : ZMod (o + e)))
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    simp [hi.2]
  · intro i hi j hj hij
    simp only [Finset.mem_filter, Finset.mem_range] at hi hj
    have := congrArg ZMod.val hij
    rwa [ZMod.val_natCast_of_lt hi.1, ZMod.val_natCast_of_lt hj.1] at this
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨y.val, ?_, ZMod.natCast_zmod_val y⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨ZMod.val_lt y, by rw [ZMod.natCast_zmod_val]; exact hy⟩

private lemma score_full (ho : 0 < o) (he : 0 < e) {f : ZMod (o + e) → Bool} (hf : Word o e f) :
    score o e f (o + e) = 0 := by
  rw [score_eq, oCount_full ho he hf]
  have : o + e - o = e := by omega
  rw [this]
  ring

/-- Prefix scores `s_0, …, s_{o+e-1}` are pairwise distinct. -/
private lemma score_inj (ho : 0 < o) (he : 0 < e) (hcop : Nat.Coprime o e)
    {f : ZMod (o + e) → Bool} (hf : Word o e f)
    {i j : ℕ} (hi : i < o + e) (hj : j < o + e)
    (h : score o e f i = score o e f j) : i = j := by
  wlog hlt : i < j generalizing i j with H
  · rcases lt_trichotomy i j with h1 | h1 | h1
    · exact H hi hj h h1
    · exact h1
    · exact (H hj hi h.symm h1).symm
  exfalso
  set A := oCount f j - oCount f i with hA
  set B := (j - oCount f j) - (i - oCount f i) with hB
  have hmono1 : oCount f i ≤ oCount f j := oCount_mono f hlt.le
  have hmono2 : i - oCount f i ≤ j - oCount f j := falseCount_mono f hlt.le
  have hAeq : oCount f j = oCount f i + A := by omega
  have hBeq : j - oCount f j = (i - oCount f i) + B := by omega
  have hAB : A + B = j - i := by
    have h1 := oCount_le f i
    have h2 := oCount_le f j
    omega
  have hAle : A ≤ o := by
    have h1 : oCount f j ≤ oCount f (o + e) := oCount_mono f hj.le
    rw [oCount_full ho he hf] at h1
    omega
  have hBle : B ≤ e := by
    have h1 : j - oCount f j ≤ (o + e) - oCount f (o + e) :=
      falseCount_mono f hj.le
    rw [oCount_full ho he hf] at h1
    omega
  have hkey : e * A = o * B := by
    have hi_eq := score_eq f i
    have hj_eq := score_eq f j
    have hAeqZ : (oCount f j : ℤ) = oCount f i + A := by exact_mod_cast hAeq
    have hBeqZ : ((j - oCount f j : ℕ) : ℤ) = (i - oCount f i : ℕ) + B := by
      exact_mod_cast hBeq
    have hmul1 : (e : ℤ) * oCount f j = e * oCount f i + e * A := by
      rw [hAeqZ]; ring
    have hmul2 : (o : ℤ) * ((j - oCount f j : ℕ) : ℤ) =
        o * ((i - oCount f i : ℕ) : ℤ) + o * B := by
      rw [hBeqZ]; ring
    have h3 : ((e * A : ℕ) : ℤ) = ((o * B : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast h3
  have hdvd : o ∣ A := by
    apply Nat.Coprime.dvd_of_dvd_mul_left hcop
    exact ⟨B, hkey⟩
  rcases Nat.eq_zero_or_pos A with hA0 | hApos
  · rw [hA0, Nat.mul_zero] at hkey
    have hB0 : B = 0 := by
      rcases Nat.mul_eq_zero.1 hkey.symm with h1 | h1
      · omega
      · exact h1
    omega
  · have hAo : A = o := by
      obtain ⟨c, hc⟩ := hdvd
      rcases Nat.eq_zero_or_pos c with hc0 | hcpos
      · simp [hc0] at hc; omega
      · have hc2 : c < 2 := by
          by_contra hcon
          push_neg at hcon
          have hle : o * 2 ≤ o * c := Nat.mul_le_mul_left o hcon
          omega
        have hc1 : c = 1 := by omega
        rw [hc, hc1, Nat.mul_one]
    rw [hAo] at hkey hAB
    have hBe : B = e := by
      have : o * e = o * B := by rw [← hkey]; ring
      exact (Nat.mul_left_cancel ho this).symm
    omega

/-- Prefix score of a cyclic shift, in terms of the original scores. -/
private lemma score_rot (ho : 0 < o) (he : 0 < e) {f : ZMod (o + e) → Bool} (hf : Word o e f)
    {k j : ℕ} (hk : k < o + e) (hj : j < o + e) :
    score o e (rot (k : ZMod (o + e)) f) j =
      score o e f ((k + j) % (o + e)) - score o e f k := by
  have hterm : ∀ i : ℕ, step o e (rot (k : ZMod (o + e)) f (i : ZMod (o + e))) =
      step o e (f (((k + i) % (o + e) : ℕ) : ZMod (o + e))) := by
    intro i
    unfold rot
    congr 2
    rw [ZMod.natCast_mod]
    push_cast
    ring
  have hsum : score o e (rot (k : ZMod (o + e)) f) j =
      ∑ i ∈ Finset.range j, step o e (f (((k + i) % (o + e) : ℕ) : ZMod (o + e))) := by
    unfold score
    exact Finset.sum_congr rfl fun i _ => hterm i
  rw [hsum]
  rcases lt_trichotomy (k + j) (o + e) with hcase | hcase | hcase
  · have hmod : (k + j) % (o + e) = k + j := Nat.mod_eq_of_lt hcase
    rw [hmod, score_add f k j]
    have : (∑ i ∈ Finset.range j,
        step o e (f (((k + i) % (o + e) : ℕ) : ZMod (o + e)))) =
        ∑ i ∈ Finset.range j, step o e (f ((k + i : ℕ) : ZMod (o + e))) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [this]
    ring
  · have hmod : (k + j) % (o + e) = 0 := by rw [← hcase]; exact Nat.mod_self _
    rw [hmod]
    have h0 : score o e f 0 = 0 := by simp [score]
    rw [h0]
    have hsum2 : (∑ i ∈ Finset.range j,
        step o e (f (((k + i) % (o + e) : ℕ) : ZMod (o + e)))) =
        ∑ i ∈ Finset.range j, step o e (f ((k + i : ℕ) : ZMod (o + e))) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [hsum2]
    have h2 := score_add f k j
    rw [hcase, score_full ho he hf] at h2
    linarith
  · have hmod : (k + j) % (o + e) = k + j - (o + e) := by
      have h1 : k + j = (k + j - (o + e)) + (o + e) := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have hsplit : j = (o + e - k) + (k + j - (o + e)) := by omega
    conv_lhs => rw [hsplit, Finset.sum_range_add]
    have hfirst : (∑ i ∈ Finset.range (o + e - k),
        step o e (f (((k + i) % (o + e) : ℕ) : ZMod (o + e)))) =
        -score o e f k := by
      have h1 : (∑ i ∈ Finset.range (o + e - k),
          step o e (f (((k + i) % (o + e) : ℕ) : ZMod (o + e)))) =
          ∑ i ∈ Finset.range (o + e - k),
            step o e (f ((k + i : ℕ) : ZMod (o + e))) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        rw [Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have h2 := score_add f k (o + e - k)
      have h3 : k + (o + e - k) = o + e := by omega
      rw [h3, score_full ho he hf] at h2
      linarith
    have hsecond : (∑ i ∈ Finset.range (k + j - (o + e)),
        step o e (f (((k + (o + e - k + i)) % (o + e) : ℕ) : ZMod (o + e)))) =
        score o e f (k + j - (o + e)) := by
      unfold score
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have h1 : k + (o + e - k + i) = (o + e) + i := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hfirst, hsecond]
    ring

/-- Exactly one cyclic shift of a word is good. -/
private lemma existsUnique_good_rot (ho : 0 < o) (he : 0 < e)
    (hcop : Nat.Coprime o e) {f : ZMod (o + e) → Bool} (hf : Word o e f) :
    ∃! m : ZMod (o + e), Good o e (rot m f) := by
  haveI : NeZero (o + e) := ⟨by omega⟩
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (Finset.range (o + e))
    (score o e f) ⟨0, Finset.mem_range.2 (by omega)⟩
  rw [Finset.mem_range] at hk
  have hgood : Good o e (rot (k : ZMod (o + e)) f) := by
    intro j hj hj1
    rw [Finset.mem_range] at hj
    rw [score_rot ho he hf hk hj]
    have ht : (k + j) % (o + e) < o + e := Nat.mod_lt _ (by omega)
    have hne : (k + j) % (o + e) ≠ k := by
      intro hcon
      have hmod : (k + j) % (o + e) = k % (o + e) := by
        rw [hcon, Nat.mod_eq_of_lt hk]
      have hdvd : o + e ∣ j := by
        have h1 : k + j ≡ k [MOD o + e] := hmod
        have h2 : j ≡ 0 [MOD o + e] := by
          have h1' : k + j ≡ k + 0 [MOD o + e] := by simpa using h1
          exact Nat.ModEq.add_left_cancel' k h1'
        exact Nat.modEq_zero_iff_dvd.1 h2
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    have hle := hmin _ (Finset.mem_range.2 ht)
    have hne2 : score o e f ((k + j) % (o + e)) ≠ score o e f k := by
      intro hcon
      exact hne (score_inj ho he hcop hf ht hk hcon)
    omega
  refine ⟨(k : ZMod (o + e)), hgood, ?_⟩
  intro m hm
  set k' := m.val with hk'
  have hk'lt : k' < o + e := ZMod.val_lt m
  have hm_eq : m = (k' : ZMod (o + e)) := (ZMod.natCast_zmod_val m).symm
  have hstrict : ∀ t : ℕ, t < o + e → t ≠ k' → score o e f k' < score o e f t := by
    intro t ht htne
    rcases lt_trichotomy t k' with hcase | hcase | hcase
    · set j := t + (o + e) - k' with hj
      have hjlt : j < o + e := by omega
      have hj1 : 1 ≤ j := by omega
      have hpos := hm j (Finset.mem_range.2 hjlt) hj1
      rw [hm_eq, score_rot ho he hf hk'lt hjlt] at hpos
      have hmod : (k' + j) % (o + e) = t := by
        have h1 : k' + j = t + (o + e) := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
      rw [hmod] at hpos
      omega
    · exact absurd hcase htne
    · set j := t - k' with hj
      have hjlt : j < o + e := by omega
      have hj1 : 1 ≤ j := by omega
      have hpos := hm j (Finset.mem_range.2 hjlt) hj1
      rw [hm_eq, score_rot ho he hf hk'lt hjlt] at hpos
      have hmod : (k' + j) % (o + e) = t := by
        have h1 : k' + j = t := by omega
        rw [h1, Nat.mod_eq_of_lt ht]
      rw [hmod] at hpos
      omega
  have hk'eq : k' = k := by
    by_contra hcon
    have h1 := hstrict k hk (Ne.symm hcon)
    have h2 := hmin k' (Finset.mem_range.2 hk'lt)
    omega
  rw [hm_eq, hk'eq]

private lemma rot_rot (a b : ZMod (o + e)) (f : ZMod (o + e) → Bool) :
    rot a (rot b f) = rot (a + b) f := by
  funext i
  simp only [rot, add_assoc]

private lemma rot_zero (f : ZMod (o + e) → Bool) : rot 0 f = f := by
  funext i
  simp [rot]

private lemma word_rot (m : ZMod (o + e)) (f : ZMod (o + e) → Bool) :
    Word o e (rot m f) ↔ Word o e f := by
  unfold Word rot
  have hcard : (Finset.univ.filter fun i => f (i + m) = true).card =
      (Finset.univ.filter fun i => f i = true).card := by
    apply Finset.card_bij (fun i _ => i + m)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · intro i _ j _ hij
      exact add_right_cancel hij
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact ⟨y - m, by simpa using hy, by simp⟩
  rw [hcard]

/-- The unique good rotation of a word (identity off words). -/
private noncomputable def goodRot (ho : 0 < o) (he : 0 < e) (hcop : Nat.Coprime o e)
    (f : ZMod (o + e) → Bool) : ZMod (o + e) → Bool :=
  if h : Word o e f then
    rot (Classical.choose (existsUnique_good_rot ho he hcop h)) f
  else f

private lemma goodRot_eq_of_good {f : ZMod (o + e) → Bool} (hf : Word o e f)
    {m : ZMod (o + e)} (hm : Good o e (rot m f)) :
    goodRot ho he hcop f = rot m f := by
  unfold goodRot
  rw [dif_pos hf]
  have hspec := Classical.choose_spec (existsUnique_good_rot ho he hcop hf)
  have : Classical.choose (existsUnique_good_rot ho he hcop hf) = m :=
    (hspec.2 m hm).symm
  rw [this]

private lemma goodRot_word_good {f : ZMod (o + e) → Bool} (hf : Word o e f) :
    Word o e (goodRot ho he hcop f) ∧ Good o e (goodRot ho he hcop f) := by
  unfold goodRot
  rw [dif_pos hf]
  have hspec := Classical.choose_spec (existsUnique_good_rot ho he hcop hf)
  exact ⟨(word_rot _ f).2 hf, hspec.1⟩

private lemma card_words :
    (Finset.univ.filter (Word o e)).card = Nat.choose (o + e) o := by
  have hequiv : {f : ZMod (o + e) → Bool // Word o e f} ≃
      {S : Finset (ZMod (o + e)) // S.card = o} := by
    refine ⟨fun f => ⟨Finset.univ.filter fun i => f.1 i = true,
        by have h2 := f.2; unfold Word at h2; exact h2⟩,
      fun S => ⟨fun i => decide (i ∈ S.1), ?_⟩, ?_, ?_⟩
    · unfold Word
      have h1 : (Finset.univ.filter fun i => decide (i ∈ S.1) = true) = S.1 := by
        ext i
        simp
      rw [h1]
      exact S.2
    · intro f
      apply Subtype.ext
      funext i
      cases hb : f.1 i <;> simp [hb]
    · intro S
      apply Subtype.ext
      ext i
      simp
  calc (Finset.univ.filter (Word o e)).card
      = Fintype.card {f : ZMod (o + e) → Bool // Word o e f} :=
        (Fintype.card_subtype (Word o e)).symm
    _ = Fintype.card {S : Finset (ZMod (o + e)) // S.card = o} :=
        Fintype.card_congr hequiv
    _ = (Finset.powersetCard o (Finset.univ : Finset (ZMod (o + e)))).card := by
        rw [Fintype.card_subtype]
        congr 1
        ext S
        simp [Finset.mem_powersetCard]
    _ = Nat.choose (o + e) o := by
        rw [Finset.card_powersetCard, Finset.card_univ, ZMod.card]

/-- Rational Catalan count, positive case. -/
theorem card_good_of_pos (ho : 0 < o) (he : 0 < e) (hcop : Nat.Coprime o e) :
    (Finset.univ.filter fun f => Word o e f ∧ Good o e f).card =
      Nat.choose (o + e) e / (o + e) := by
  set W := Finset.univ.filter (Word o e) with hW
  set G := Finset.univ.filter fun f => Word o e f ∧ Good o e f with hG
  have hmaps : Set.MapsTo (goodRot ho he hcop) W G := by
    intro f hf
    simp only [hW, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hf
    simp only [hG, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    exact goodRot_word_good ho he hcop hf
  have hfiber : ∀ g ∈ G,
      {f ∈ W | goodRot ho he hcop f = g}.card = o + e := by
    intro g hg
    simp only [hG, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    obtain ⟨hgword, hggood⟩ := hg
    have himage : {f ∈ W | goodRot ho he hcop f = g} =
        Finset.univ.image fun k : ZMod (o + e) => rot k g := by
      ext f
      simp only [Finset.mem_filter, hW, Finset.mem_univ, true_and,
        Finset.mem_image]
      constructor
      · rintro ⟨hfword, hfgood⟩
        -- f is a rotation of g: goodRot f = rot m f = g for the chosen m
        have hspec := Classical.choose_spec (existsUnique_good_rot ho he hcop hfword)
        set m := Classical.choose (existsUnique_good_rot ho he hcop hfword) with hm
        have hfeq : goodRot ho he hcop f = rot m f :=
          goodRot_eq_of_good ho he hcop hfword hspec.1
        refine ⟨-m, ?_⟩
        simp [← hfgood, hfeq, rot_rot, rot_zero]
      · rintro ⟨k, rfl⟩
        refine ⟨(word_rot k g).2 hgword, ?_⟩
        have hgood : Good o e (rot (-k) (rot k g)) := by
          rw [rot_rot]
          simp [rot_zero, hggood]
        rw [goodRot_eq_of_good ho he hcop ((word_rot k g).2 hgword) hgood,
          rot_rot]
        simp [rot_zero]
    rw [himage]
    have hinj : Set.InjOn (fun k : ZMod (o + e) => rot k g) ↑(Finset.univ : Finset (ZMod (o + e))) := by
      intro a _ b _ hab
      simp only at hab
      have hgood0 : Good o e (rot (0 : ZMod (o + e)) g) := by
        rw [rot_zero]; exact hggood
      have hgoodba : Good o e (rot (b - a) g) := by
        have h1 : rot (-a) (rot b g) = rot (-a) (rot a g) := by rw [hab]
        rw [rot_rot, rot_rot] at h1
        have h2 : -a + b = b - a := by ring
        have h3 : -a + a = 0 := by simp
        rw [h2, h3, rot_zero] at h1
        rw [h1]
        exact hggood
      have : b - a = 0 := (existsUnique_good_rot ho he hcop hgword).unique hgoodba hgood0
      exact eq_of_sub_eq_zero this |>.symm
    rw [Finset.card_image_of_injOn hinj, Finset.card_univ, ZMod.card]
  have hcount : W.card = G.card * (o + e) := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    rw [Finset.sum_congr rfl hfiber]
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hchoose : Nat.choose (o + e) o = Nat.choose (o + e) e := by
    have h1 : o + e - o = e := by omega
    have h2 := Nat.choose_symm (show o ≤ o + e by omega)
    rw [h1] at h2
    exact h2.symm
  have hWcard : W.card = Nat.choose (o + e) e := by
    rw [hW, card_words, hchoose]
  rw [hWcard] at hcount
  have hpos : 0 < o + e := by omega
  calc G.card = (o + e) * G.card / (o + e) :=
        (Nat.mul_div_cancel_left G.card hpos).symm
    _ = Nat.choose (o + e) e / (o + e) := by rw [mul_comm, ← hcount]

end Core

/-- Rational Catalan lemma (jackrichardson, n-88b3126571, stage (1)):
exactly `Nat.choose (o+e) e / (o+e)` words with `o` letters `O` and
`e` letters `E` have all proper-prefix scores positive, when
`Nat.Coprime o e`. -/
theorem card_good {o e : ℕ} [NeZero (o + e)] (hcop : Nat.Coprime o e) :
    (Finset.univ.filter fun f => Word o e f ∧ Good o e f).card =
      Nat.choose (o + e) e / (o + e) := by
  rcases Nat.eq_zero_or_pos o with ho | ho
  · subst ho
    have he : e = 1 := by
      simpa using hcop
    subst he
    have hset : (Finset.univ.filter fun f => Word 0 1 f ∧ Good 0 1 f) =
        {fun _ => false} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hword, -⟩
        funext i
        cases hb : f i with
        | false => rfl
        | true =>
          exfalso
          have hi : i ∈ Finset.univ.filter fun i => f i = true :=
            Finset.mem_filter.2 ⟨Finset.mem_univ i, hb⟩
          have hcard := Finset.card_pos.2 ⟨i, hi⟩
          unfold Word at hword
          omega
      · intro hf
        subst hf
        constructor
        · unfold Word
          simp
        · intro j hj hj1
          rw [Finset.mem_range] at hj
          omega
    rw [hset]
    simp
  · rcases Nat.eq_zero_or_pos e with he | he
    · subst he
      have ho1 : o = 1 := by
        simpa using hcop
      subst ho1
      have hset : (Finset.univ.filter fun f => Word 1 0 f ∧ Good 1 0 f) =
          {fun _ => true} := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hword, -⟩
          funext i
          by_contra hb
          have hb' : f i = false := by
            cases h : f i with
            | false => rfl
            | true => exact absurd h hb
          have hsub : Finset.univ.filter (fun i => f i = true) ⊆
              Finset.univ \ {i} := by
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton,
              true_and]
            intro hxi
            subst hxi
            rw [hb'] at hx
            exact Bool.false_ne_true hx
          have hcard := Finset.card_le_card hsub
          have huniv : (Finset.univ : Finset (ZMod (1 + 0))).card = 1 := by
            rw [Finset.card_univ, ZMod.card]
          have hsdiff : (Finset.univ \ {i} : Finset (ZMod (1 + 0))).card = 0 := by
            have hempty : (Finset.univ \ {i} : Finset (ZMod (1 + 0))) = ∅ := by
              ext x
              simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton,
                true_and, Finset.notMem_empty, iff_false]
              intro hx
              apply hx
              apply ZMod.val_injective
              have hx1 := ZMod.val_lt x
              have hi1 := ZMod.val_lt i
              omega
            rw [hempty]
            simp
          unfold Word at hword
          omega
        · intro hf
          subst hf
          constructor
          · unfold Word
            simp [Finset.card_univ, ZMod.card]
          · intro j hj hj1
            rw [Finset.mem_range] at hj
            omega
      rw [hset]
      simp
    · exact card_good_of_pos ho he hcop

end RationalCatalan
