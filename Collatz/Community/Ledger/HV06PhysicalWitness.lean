import Collatz.Community.Ledger.AdaptiveRestartCounting
import Collatz.Community.Ledger.HV06BridgeCostCancellation
import Collatz.Community.Ledger.PhysicalFirstHitTransfer

/-!
# HV06 physical counting across an unequal bridge

Supporting finite counting for the existing Last Exit/HV06 project.
The imported spacing theorem counts distinct entrances. This file retains
all actual source-pair multiplicity and supplies finite backward composition.
No exceptional-set estimate or global HV06 conclusion is assumed or asserted.
-/

set_option maxHeartbeats 2000000

namespace CollatzConjecture.HV06PhysicalWitness

open Finset Function
open HV06BridgeSpacing

/-- The actual affine offset, measured in the output state. -/
noncomputable def wordOffset (w : List ℕ) : ℝ :=
  (wordNumerator w : ℝ) / (2 : ℝ) ^ w.sum

theorem wordOffset_nonneg (w : List ℕ) : 0 ≤ wordOffset w := by
  unfold wordOffset
  positivity

theorem word_affine_real {w : List ℕ} {x y s j : ℕ}
    (hw : AffineWord w x y) (hs : w.sum = s) (hj : w.length = j) :
    (y : ℝ) = AdaptiveRestart.scale s j * x + wordOffset w := by
  have h : (2 : ℝ) ^ s * y = 3 ^ j * x + wordNumerator w := by
    exact_mod_cast (show 2 ^ s * y = 3 ^ j * x + wordNumerator w by
      simpa only [hs, hj] using affineWord_formula hw)
  unfold AdaptiveRestart.scale wordOffset
  rw [hs]
  have hn : (2 : ℝ) ^ s ≠ 0 := by positivity
  apply (mul_left_cancel₀ hn)
  field_simp
  nlinarith [h]

/-- An actual common run, with its shape and affine-offset budget explicit. -/
def CommonRun (s j : ℕ) (R : ℝ) (v o : ℕ × ℕ) : Prop :=
  ∃ w : List ℕ, (∀ e ∈ w, 0 < e) ∧ w.sum = s ∧ w.length = j ∧
    AffineWord w v.1 o.1 ∧ AffineWord w v.2 o.2 ∧ wordOffset w ≤ R

/-- For a fixed common run output and first input, the second input is
unique. The word may vary across the family; its uniqueness is derived. -/
theorem common_run_second_unique {s j : ℕ} {R : ℝ} {v v' o : ℕ × ℕ}
    (hv : CommonRun s j R v o) (hv' : CommonRun s j R v' o)
    (ho : Odd o.1) (hfirst : v.1 = v'.1) : v.2 = v'.2 := by
  obtain ⟨w, hp, hs, _, hw, hwr, _⟩ := hv
  obtain ⟨w', hp', hs', _, hw', hwr', _⟩ := hv'
  have heq : w = w' :=
    FirstHitOddWords.positive_affineWord_unique_of_sum hw
      (by simpa only [hfirst] using hw') hp hp' ho (hs.trans hs'.symm)
  subst w'
  exact FirstHitOddWords.source_unique_of_formula
    (affineWord_formula hwr) (affineWord_formula hwr')

/-- Every actual input pair is counted, including merged first-coordinate
fibers; only the actual-word second-coordinate uniqueness is used. -/
theorem common_run_card (S : Finset (ℕ × ℕ)) {s j : ℕ} {R : ℝ}
    {o : ℕ × ℕ} (hR : 0 ≤ R) (ho : Odd o.1)
    (hS : ∀ v ∈ S, CommonRun s j R v o) :
    (S.card : ℝ) ≤ 1 + R / AdaptiveRestart.scale s j := by
  classical
  let X := S.image Prod.fst
  have hinj : Set.InjOn (Prod.fst : ℕ × ℕ → ℕ) (↑S : Set (ℕ × ℕ)) := by
    intro v hv v' hv' heq
    exact Prod.ext heq (common_run_second_unique (hS v hv) (hS v' hv') ho heq)
  have hc : X.card = S.card := card_image_of_injOn hinj
  have hf := AdaptiveRestart.finite_affine_fiber
    (S := X) (a := AdaptiveRestart.scale s j) (e := R) (y := o.1)
    (AdaptiveRestart.scale_pos s j) hR
    (by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      obtain ⟨w, _, hs, hj, hw, _, he⟩ := hS v hv
      exact ⟨wordOffset w, wordOffset_nonneg w, he, word_affine_real hw hs hj⟩)
  rw [hc] at hf
  have hd := (le_div_iff₀ (AdaptiveRestart.scale_pos s j)).mpr
    (by nlinarith : (S.card : ℝ) * AdaptiveRestart.scale s j ≤ AdaptiveRestart.scale s j + R)
  simpa only [add_div, div_self (AdaptiveRestart.scale_pos s j).ne'] using hd

/-- With a fixed entrance to B and a fixed first source, both original
sources of the complete A/U,V/B block are unique. -/
theorem trace_sources_unique {A A' U V B B' : List ℕ} {p q : ℕ}
    (r : PairedWordTrace A U V B p q)
    (r' : PairedWordTrace A' U V B' p q)
    (hp : Odd p)
    (hA : ∀ e ∈ A, 0 < e) (hA' : ∀ e ∈ A', 0 < e)
    (hU : ∀ e ∈ U, 0 < e) (hB : ∀ e ∈ B, 0 < e)
    (hAs : A.sum = A'.sum)
    (hBs : B.sum = B'.sum) (hBj : B.length = B'.length)
    (hz : r.z = r'.z) (ha : r.a = r'.a) :
    r.b = r'.b := by
  have hx : r.x = r'.x := FirstHitOddWords.source_unique_of_formula
    (affineWord_formula r.leftBridge)
    (by simpa only [hz] using affineWord_formula r'.leftBridge)
  have hgap := paired_input_difference_eq_of_shape
    r.leftB r.rightB r'.leftB r'.rightB hBs hBj
  have hw : r.w = r'.w := by
    rw [hz] at hgap
    exact_mod_cast (by linarith : (r.w : ℤ) = r'.w)
  have hy : r.y = r'.y := FirstHitOddWords.source_unique_of_formula
    (affineWord_formula r.rightBridge)
    (by simpa only [hw] using affineWord_formula r'.rightBridge)
  have hxo : Odd r.x := FirstHitOddWords.positive_affineWord_source_odd
    r.leftBridge hU
    (FirstHitOddWords.positive_affineWord_source_odd r.leftB hB hp)
  have hword : A = A' :=
    FirstHitOddWords.positive_affineWord_unique_of_sum r.leftA
      (by simpa only [← ha, ← hx] using r'.leftA) hA hA' hxo hAs
  exact FirstHitOddWords.source_unique_of_formula (affineWord_formula r.rightA)
    (by simpa only [← hword, ← hy] using affineWord_formula r'.rightA)

/-- A bounded output offset bounds the diameter of all first inputs,
without requiring equal parity words. -/
theorem input_diameter {ι : Type*} (F : Finset ι)
    (B : ι → List ℕ) (z : ι → ℕ) (p s j W : ℕ) (R : ℝ)
    (hclock : ∀ i ∈ F, (B i).sum = s)
    (hodds : ∀ i ∈ F, (B i).length = j)
    (hword : ∀ i ∈ F, AffineWord (B i) (z i) p)
    (hoff : ∀ i ∈ F, wordOffset (B i) ≤ R)
    (hW : R ≤ AdaptiveRestart.scale s j * W) :
    ∀ i ∈ F, ∀ i' ∈ F, ((z i : ℤ) - z i').natAbs ≤ W := by
  intro i hi i' hi'
  have h1 := word_affine_real (hword i hi) (hclock i hi) (hodds i hi)
  have h2 := word_affine_real (hword i' hi') (hclock i' hi') (hodds i' hi')
  have he1 := wordOffset_nonneg (B i)
  have he2 := wordOffset_nonneg (B i')
  have hu1 := hoff i hi
  have hu2 := hoff i' hi'
  have ha := AdaptiveRestart.scale_pos s j
  have habs : |(z i : ℝ) - z i'| ≤ W := by
    apply abs_le.mpr
    constructor <;> nlinarith
  have hz : |(z i : ℤ) - z i'| ≤ (W : ℤ) := by exact_mod_cast habs
  have hn : (((z i : ℤ) - z i').natAbs : ℤ) ≤ (W : ℤ) := by
    simpa only [Int.natCast_natAbs] using hz
  exact_mod_cast hn

/-- All physical input pairs across a fixed unequal bridge. The lattice
factor counts entrances, and the A factor counts EVERY source fiber. -/
theorem witness_family_card {ι : Type*} (F : Finset ι)
    (A B : ι → List ℕ) (U V : List ℕ) (p q : ℕ)
    (r : ∀ i, PairedWordTrace (A i) U V (B i) p q)
    (sA jA sB jB W : ℕ) (RA RB : ℝ)
    (hRA : 0 ≤ RA) (hp : Odd p)
    (hApos : ∀ i ∈ F, ∀ e ∈ A i, 0 < e)
    (hUpos : ∀ e ∈ U, 0 < e)
    (hBpos : ∀ i ∈ F, ∀ e ∈ B i, 0 < e)
    (hAs : ∀ i ∈ F, (A i).sum = sA)
    (hAj : ∀ i ∈ F, (A i).length = jA)
    (hBs : ∀ i ∈ F, (B i).sum = sB)
    (hBj : ∀ i ∈ F, (B i).length = jB)
    (hAo : ∀ i ∈ F, wordOffset (A i) ≤ RA)
    (hBo : ∀ i ∈ F, wordOffset (B i) ≤ RB)
    (hW : RB ≤ AdaptiveRestart.scale sB jB * W)
    (hinj : Set.InjOn (fun i => ((r i).a, (r i).b)) F) :
    (F.card : ℝ) ≤
      (1 + RA / AdaptiveRestart.scale sA jA) *
      (W / bridgeIndex jA U.sum V.sum U.length V.length + 1 : ℕ) := by
  classical
  let z : ι → ℤ := fun i => (r i).z
  let Z := F.image z
  have hdiam := input_diameter F B (fun i => (r i).z) p sB jB W RB hBs hBj
    (fun i _ => (r i).leftB) hBo hW
  have hZ : Z.card ≤ W / bridgeIndex jA U.sum V.sum U.length V.length + 1 :=
    card_actual_bridge_entrances_le F A B U V p q r jA sB jB W hAj hBs hBj hdiam
  have hf : ∀ zz ∈ Z,
      ((F.filter (fun i => z i = zz)).card : ℝ) ≤
        1 + RA / AdaptiveRestart.scale sA jA := by
    intro zz _
    let T := F.filter (fun i => z i = zz)
    let X := T.image (fun i => (r i).a)
    have hxinj : Set.InjOn (fun i => (r i).a) T := by
      intro i hi i' hi' ha
      obtain ⟨hiF, hiz⟩ := mem_filter.mp hi
      obtain ⟨hiF', hiz'⟩ := mem_filter.mp hi'
      have hz : (r i).z = (r i').z := by
        have hzZ : ((r i).z : ℤ) = (r i').z := hiz.trans hiz'.symm
        exact_mod_cast hzZ
      have hb := trace_sources_unique (r i) (r i') hp (hApos i hiF) (hApos i' hiF')
        hUpos (hBpos i hiF)
        ((hAs i hiF).trans (hAs i' hiF').symm)
        ((hBs i hiF).trans (hBs i' hiF').symm)
        ((hBj i hiF).trans (hBj i' hiF').symm) hz ha
      exact hinj hiF hiF' (Prod.ext ha hb)
    have hc : X.card = T.card := card_image_of_injOn hxinj
    change (T.card : ℝ) ≤ _
    obtain hTempty | hTne := T.eq_empty_or_nonempty
    · simp only [hTempty, card_empty, Nat.cast_zero]
      exact add_nonneg (by norm_num) (div_nonneg hRA (AdaptiveRestart.scale_pos sA jA).le)
    obtain ⟨i0, hi0⟩ := hTne
    have hi0F := (mem_filter.mp hi0).1
    have hxx : ∀ i ∈ T, (r i).x = (r i0).x := by
      intro i hi
      have hiF := (mem_filter.mp hi).1
      have hzz : (r i).z = (r i0).z := by
        have hzzZ : ((r i).z : ℤ) = (r i0).z :=
          (mem_filter.mp hi).2.trans (mem_filter.mp hi0).2.symm
        exact_mod_cast hzzZ
      exact FirstHitOddWords.source_unique_of_formula
        (affineWord_formula (r i).leftBridge)
        (by simpa only [hzz] using affineWord_formula (r i0).leftBridge)
    have hbound := AdaptiveRestart.finite_affine_fiber
      (S := X) (a := AdaptiveRestart.scale sA jA) (e := RA) (y := (r i0).x)
      (AdaptiveRestart.scale_pos sA jA) hRA
      (by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
        have hiF := (mem_filter.mp hi).1
        exact ⟨wordOffset (A i), wordOffset_nonneg _, hAo i hiF, by
          rw [← hxx i hi]
          exact word_affine_real (r i).leftA (hAs i hiF) (hAj i hiF)⟩)
    rw [hc] at hbound
    have hd := (le_div_iff₀ (AdaptiveRestart.scale_pos sA jA)).mpr
      (by nlinarith : (T.card : ℝ) * AdaptiveRestart.scale sA jA ≤ AdaptiveRestart.scale sA jA + RA)
    simpa only [add_div, div_self (AdaptiveRestart.scale_pos sA jA).ne'] using hd
  have hcard := Finset.card_eq_sum_card_fiberwise (f := z)
    (s := F) (t := Z) (by intro i hi; exact mem_image.mpr ⟨i, hi, rfl⟩)
  have hcardR : (F.card : ℝ) =
      ∑ zz ∈ Z, ((F.filter (fun i => z i = zz)).card : ℝ) := by
    exact_mod_cast hcard
  rw [hcardR]
  calc
    _ ≤ ∑ _zz ∈ Z, (1 + RA / AdaptiveRestart.scale sA jA) :=
      sum_le_sum hf
    _ = (Z.card : ℝ) * (1 + RA / AdaptiveRestart.scale sA jA) := by simp; ring
    _ ≤ _ := by
      have hZR : (Z.card : ℝ) ≤
          (W / bridgeIndex jA U.sum V.sum U.length V.length + 1 : ℕ) := by
        exact_mod_cast hZ
      nlinarith [div_nonneg hRA (AdaptiveRestart.scale_pos sA jA).le]


/-- A finite backward transition with its proved input multiplicity. -/
structure CountingStep where
  accepts : (ℕ × ℕ) → (ℕ × ℕ) → Prop
  cost : ℝ
  cost_nonneg : 0 ≤ cost
  count : ∀ (S : Finset (ℕ × ℕ)) (o : ℕ × ℕ),
    (∀ v ∈ S, accepts v o) → (S.card : ℝ) ≤ cost

theorem card_le_image_mul (S : Finset (ℕ × ℕ)) (f : (ℕ × ℕ) → (ℕ × ℕ))
    (K : ℝ)
    (hf : ∀ o ∈ S.image f, ((S.filter (fun v => f v = o)).card : ℝ) ≤ K) :
    (S.card : ℝ) ≤ ((S.image f).card : ℝ) * K := by
  classical
  have hcard := Finset.card_eq_sum_card_fiberwise (f := f)
    (s := S) (t := S.image f) (by intro v hv; exact mem_image.mpr ⟨v, hv, rfl⟩)
  have hcardR : (S.card : ℝ) =
      ∑ o ∈ S.image f, ((S.filter (fun v => f v = o)).card : ℝ) := by
    exact_mod_cast hcard
  rw [hcardR]
  calc
    _ ≤ ∑ _o ∈ S.image f, K := sum_le_sum hf
    _ = _ := by simp

/-- Backward composition multiplies proved multiplicities and retains every
input pair. A physical many-to-one transition is never declared injective. -/
noncomputable def CountingStep.comp (a b : CountingStep) : CountingStep where
  accepts v o := ∃ m, a.accepts v m ∧ b.accepts m o
  cost := a.cost * b.cost
  cost_nonneg := mul_nonneg a.cost_nonneg b.cost_nonneg
  count := by
    classical
    intro S o hS
    let mid : (ℕ × ℕ) → (ℕ × ℕ) := fun v =>
      if h : v ∈ S then Classical.choose (hS v h) else (0, 0)
    have hmid (v) (hv : v ∈ S) :
        a.accepts v (mid v) ∧ b.accepts (mid v) o := by
      simpa only [mid, dite_eq_left hv] using Classical.choose_spec (hS v hv)
    have hm := b.count (S.image mid) o (by
      intro m hm
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hm
      exact (hmid v hv).2)
    have hc := card_le_image_mul S mid a.cost (by
      intro m _
      apply a.count
      intro v hv
      obtain ⟨hvS, hvm⟩ := mem_filter.mp hv
      simpa only [hvm] using (hmid v hvS).1)
    exact hc.trans (by nlinarith [a.cost_nonneg])

noncomputable def CountingStep.common (s j : ℕ) (R : ℝ) (hR : 0 ≤ R) : CountingStep where
  accepts v o := CommonRun s j R v o ∧ Odd o.1
  cost := 1 + R / AdaptiveRestart.scale s j
  cost_nonneg := add_nonneg (by norm_num) (div_nonneg hR (AdaptiveRestart.scale_pos s j).le)
  count := by
    intro S o hS
    by_cases h : S.Nonempty
    · obtain ⟨v, hv⟩ := h
      exact common_run_card S hR (hS v hv).2 (fun v hv => (hS v hv).1)
    · simp only [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero]
      exact add_nonneg (by norm_num) (div_nonneg hR (AdaptiveRestart.scale_pos s j).le)

/-- Fixed actual words invert uniquely on both arms, including edited
columns and all already enumerated bridge words. -/
noncomputable def CountingStep.fixed (U V : List ℕ) : CountingStep where
  accepts v o := AffineWord U v.1 o.1 ∧ AffineWord V v.2 o.2
  cost := 1
  cost_nonneg := by norm_num
  count := by
    intro S o hS
    have hc : S.card ≤ 1 := Finset.card_le_one.mpr (by
      intro v hv v' hv'
      exact Prod.ext
        (FirstHitOddWords.source_unique_of_formula
          (affineWord_formula (hS v hv).1) (affineWord_formula (hS v' hv').1))
        (FirstHitOddWords.source_unique_of_formula
          (affineWord_formula (hS v hv).2) (affineWord_formula (hS v' hv').2)))
    exact_mod_cast hc

/-- Full actual data for the two-run witness. First-hit and edit constraints
can restrict this predicate; they are not needed for its upper count. -/
structure WitnessCertificate (sA jA sB jB : ℕ) (RA RB : ℝ)
    (U V : List ℕ) (v o : ℕ × ℕ) where
  A : List ℕ
  B : List ℕ
  r : PairedWordTrace A U V B o.1 o.2
  source_left : r.a = v.1
  source_right : r.b = v.2
  positive_A : ∀ e ∈ A, 0 < e
  positive_B : ∀ e ∈ B, 0 < e
  clock_A : A.sum = sA
  odds_A : A.length = jA
  clock_B : B.sum = sB
  odds_B : B.length = jB
  offset_A : wordOffset A ≤ RA
  offset_B : wordOffset B ≤ RB

noncomputable def CountingStep.witness (sA jA sB jB W : ℕ) (RA RB : ℝ)
    (U V : List ℕ) (hRA : 0 ≤ RA)
    (hU : ∀ e ∈ U, 0 < e) (hW : RB ≤ AdaptiveRestart.scale sB jB * W) :
    CountingStep where
  accepts v o := Nonempty (WitnessCertificate sA jA sB jB RA RB U V v o) ∧ Odd o.1
  cost := (1 + RA / AdaptiveRestart.scale sA jA) *
    (W / bridgeIndex jA U.sum V.sum U.length V.length + 1 : ℕ)
  cost_nonneg := mul_nonneg
    (add_nonneg (by norm_num) (div_nonneg hRA (AdaptiveRestart.scale_pos sA jA).le))
    (Nat.cast_nonneg _)
  count := by
    classical
    intro S o hS
    by_cases hne : S.Nonempty
    · let cert : (v : S) → WitnessCertificate sA jA sB jB RA RB U V v.val o :=
        fun v => Classical.choice (hS v.val v.property).1
      obtain ⟨v0, hv0⟩ := hne
      have ho := (hS v0 hv0).2
      have hc := witness_family_card (Finset.univ : Finset S)
        (fun v => (cert v).A) (fun v => (cert v).B) U V o.1 o.2
        (fun v => (cert v).r) sA jA sB jB W RA RB hRA ho
        (fun v _ => (cert v).positive_A) hU (fun v _ => (cert v).positive_B)
        (fun v _ => (cert v).clock_A) (fun v _ => (cert v).odds_A)
        (fun v _ => (cert v).clock_B) (fun v _ => (cert v).odds_B)
        (fun v _ => (cert v).offset_A) (fun v _ => (cert v).offset_B) hW
        (by
          intro v _ v' _ h
          apply Subtype.ext
          have hl := congrArg Prod.fst h
          have hr := congrArg Prod.snd h
          change (cert v).r.a = (cert v').r.a at hl
          change (cert v).r.b = (cert v').r.b at hr
          rw [(cert v).source_left, (cert v').source_left] at hl
          rw [(cert v).source_right, (cert v').source_right] at hr
          exact Prod.ext hl hr)
      simpa only [Finset.card_univ, Fintype.card_coe] using hc
    · simp only [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]
      exact mul_nonneg
        (add_nonneg (by norm_num) (div_nonneg hRA (AdaptiveRestart.scale_pos sA jA).le))
        (Nat.cast_nonneg _)

/-- The identity transition, used for empty prefixes and suffixes. -/
noncomputable def CountingStep.identity : CountingStep where
  accepts v o := v = o
  cost := 1
  cost_nonneg := by norm_num
  count := by
    intro S o hS
    have hc : S.card ≤ 1 := Finset.card_le_one.mpr (by
      intro v hv v' hv'
      exact (hS v hv).trans (hS v' hv').symm)
    exact_mod_cast hc

/-- An arbitrary finite actual alignment skeleton, read backwards. -/
noncomputable def chain : List CountingStep → CountingStep
  | [] => CountingStep.identity
  | a :: rest => a.comp (chain rest)

theorem chain_cost (xs : List CountingStep) :
    (chain xs).cost = (xs.map CountingStep.cost).prod := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [chain, CountingStep.comp, List.map_cons, List.prod_cons, ih]

/-- Uniform bound after arbitrary preceding and following actual stages. -/
theorem witness_composition (pre post : List CountingStep) (w : CountingStep)
    (S : Finset (ℕ × ℕ)) (o : ℕ × ℕ)
    (hS : ∀ v ∈ S, (chain (pre ++ w :: post)).accepts v o) :
    (S.card : ℝ) ≤
      (pre.map CountingStep.cost).prod * w.cost * (post.map CountingStep.cost).prod := by
  have h := (chain (pre ++ w :: post)).count S o hS
  simpa only [chain_cost, List.map_append, List.map_cons, List.prod_append,
    List.prod_cons, mul_assoc] using h

/-- Summing over arbitrary terminal states preserves every input fiber. -/
theorem terminal_count (a : CountingStep) (S O : Finset (ℕ × ℕ))
    (hS : ∀ v ∈ S, ∃ o ∈ O, a.accepts v o) :
    (S.card : ℝ) ≤ (O.card : ℝ) * a.cost := by
  classical
  let terminal : (ℕ × ℕ) → (ℕ × ℕ) := fun v =>
    if h : v ∈ S then Classical.choose (hS v h) else (0, 0)
  have ht (v) (hv : v ∈ S) : terminal v ∈ O ∧ a.accepts v (terminal v) := by
    simpa only [terminal, dite_eq_left hv] using Classical.choose_spec (hS v hv)
  have him : S.image terminal ⊆ O := by
    intro o ho
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ho
    exact (ht v hv).1
  have hc := card_le_image_mul S terminal a.cost (by
    intro o _
    apply a.count
    intro v hv
    obtain ⟨hvS, hvo⟩ := mem_filter.mp hv
    simpa only [hvo] using (ht v hvS).2)
  have himR : ((S.image terminal).card : ℝ) ≤ O.card := by
    exact_mod_cast card_le_card him
  exact hc.trans (mul_le_mul_of_nonneg_right himR a.cost_nonneg)

/-- A finite union of skeletons; the cost is the SUM of their proved costs,
so choosing a script separately for each edge introduces no hidden uniformity. -/
noncomputable def CountingStep.alternatives {ι : Type*}
    (I : Finset ι) (k : ι → CountingStep) : CountingStep where
  accepts v o := ∃ i ∈ I, (k i).accepts v o
  cost := ∑ i ∈ I, (k i).cost
  cost_nonneg := sum_nonneg (fun i _ => (k i).cost_nonneg)
  count := by
    classical
    intro S o hS
    have hsub : S ⊆ I.biUnion (fun i => S.filter (fun v => (k i).accepts v o)) := by
      intro v hv
      obtain ⟨i, hi, hvi⟩ := hS v hv
      exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hv, hvi⟩⟩
    have hcard := (card_le_card hsub).trans
      (card_biUnion_le (s := I) (t := fun i => S.filter (fun v => (k i).accepts v o)))
    have hR : (S.card : ℝ) ≤
        ∑ i ∈ I, ((S.filter (fun v => (k i).accepts v o)).card : ℝ) := by
      exact_mod_cast hcard
    apply hR.trans
    apply sum_le_sum
    intro i _
    exact (k i).count _ o (fun v hv => (mem_filter.mp hv).2)

/-- Every possible original dyadic lift on BOTH arms is retained. -/
noncomputable def CountingStep.dyadic (E : ℕ) : CountingStep where
  accepts v o := ∃ e ≤ E, ∃ f ≤ E, v.1 = 2 ^ e * o.1 ∧ v.2 = 2 ^ f * o.2
  cost := ((E + 1 : ℕ) : ℝ) ^ 2
  cost_nonneg := sq_nonneg _
  count := by
    classical
    intro S o hS
    let X := (range (E + 1)).product (range (E + 1))
    let lift := fun ef : ℕ × ℕ => (2 ^ ef.1 * o.1, 2 ^ ef.2 * o.2)
    have hsub : S ⊆ X.image lift := by
      intro v hv
      obtain ⟨e, he, f, hf, hleft, hright⟩ := hS v hv
      exact mem_image.mpr ⟨(e, f), mem_product.mpr
        ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, Prod.ext hleft hright |>.symm⟩
    have hc : S.card ≤ (E + 1) ^ 2 := by
      calc
        _ ≤ (X.image lift).card := card_le_card hsub
        _ ≤ X.card := card_image_le
        _ = _ := by simp [X, pow_two]
    exact_mod_cast hc

/-- One row marginal cap implies an edge cap for a nonnegative pairing. -/
theorem edge_le_marginal (P : Finset (ℕ × ℕ)) (π : (ℕ × ℕ) → ℝ)
    (D : ℝ) (hπ : ∀ e ∈ P, 0 ≤ π e)
    (hrow : ∀ x, ∑ e ∈ P.filter (fun e => e.1 = x), π e ≤ D)
    {e : ℕ × ℕ} (he : e ∈ P) : π e ≤ D := by
  classical
  have hmem : e ∈ P.filter (fun f => f.1 = e.1) := mem_filter.mpr ⟨he, rfl⟩
  exact (single_le_sum (fun f hf => hπ f (mem_filter.mp hf).1) hmem).trans (hrow e.1)

/-- Physical capacity after all scripts, terminal states and dyadic lifts.
All multiplicities are obtained from the actual transitions above. -/
theorem physical_capacity {ι : Type*} (I : Finset ι) (k : ι → CountingStep)
    (E N : ℕ) (hN : 0 < N) (P O : Finset (ℕ × ℕ))
    (π : (ℕ × ℕ) → ℝ) (hπ : ∀ e ∈ P, 0 ≤ π e)
    (hrow : ∀ x, ∑ e ∈ P.filter (fun e => e.1 = x), π e ≤ 1 / (N : ℝ))
    (hP : ∀ v ∈ P, ∃ o ∈ O,
      ((CountingStep.dyadic E).comp (CountingStep.alternatives I k)).accepts v o) :
    ∑ e ∈ P, π e ≤
      ((E + 1 : ℕ) : ℝ) ^ 2 * O.card * (∑ i ∈ I, (k i).cost) / N := by
  have hc := terminal_count
    ((CountingStep.dyadic E).comp (CountingStep.alternatives I k)) P O hP
  have hm : ∑ e ∈ P, π e ≤ (P.card : ℝ) / N := by
    calc
      _ ≤ ∑ _e ∈ P, 1 / (N : ℝ) :=
        sum_le_sum (fun e he => edge_le_marginal P π _ hπ hrow he)
      _ = _ := by simp [div_eq_mul_inv]
  apply hm.trans
  apply (div_le_div_iff_of_pos_right (by exact_mod_cast hN : (0 : ℝ) < N)).mpr
  simpa only [CountingStep.comp, CountingStep.dyadic, CountingStep.alternatives,
    mul_assoc, mul_comm, mul_left_comm] using hc


/-- A fixed edit skeleton with every edited gap value specified. Copies
remain variable, so this represents the entire bridge family for that skeleton. -/
inductive BridgeTemplate where
  | done
  | copy (tail : BridgeTemplate)
  | substitute (left right : ℕ) (tail : BridgeTemplate)
  | deleteLeft (left : ℕ) (tail : BridgeTemplate)
  | insertRight (right : ℕ) (tail : BridgeTemplate)

inductive BridgeTemplate.Applies : BridgeTemplate → List ℕ → List ℕ → Prop where
  | done : Applies .done [] []
  | copy {t U V a} (h : Applies t U V) : Applies (.copy t) (a :: U) (a :: V)
  | substitute {t U V a b} (h : Applies t U V) :
      Applies (.substitute a b t) (a :: U) (b :: V)
  | deleteLeft {t U V a} (h : Applies t U V) :
      Applies (.deleteLeft a t) (a :: U) V
  | insertRight {t U V b} (h : Applies t U V) :
      Applies (.insertRight b t) U (b :: V)

/-- Once all edits are fixed, U determines V; the second bridge is NOT
enumerated independently. -/
theorem BridgeTemplate.right_unique {t : BridgeTemplate} {U V V' : List ℕ}
    (h : t.Applies U V) (h' : t.Applies U V') : V = V' := by
  induction h generalizing V' with
  | done => cases h'; rfl
  | copy h ih => cases h' with | copy h' => exact congrArg (List.cons _) (ih h')
  | substitute h ih =>
    cases h' with | substitute h' => exact congrArg (List.cons _) (ih h')
  | deleteLeft h ih => cases h' with | deleteLeft h' => exact ih h'
  | insertRight h ih =>
    cases h' with | insertRight h' => exact congrArg (List.cons _) (ih h')

/-- Positive odd-gap words with total shortcut clock r are compositions
of r. Thus even allowing every such bridge costs at most 2^r. -/
theorem positive_word_family_card (K : Finset (List ℕ)) (r : ℕ)
    (hpos : ∀ U ∈ K, ∀ e ∈ U, 0 < e) (hsum : ∀ U ∈ K, U.sum = r) :
    K.card ≤ 2 ^ r := by
  classical
  let f : K → Composition r := fun U =>
    ⟨U.val, fun he => hpos U.val U.property _ he, hsum U.val U.property⟩
  have hinj : Function.Injective f := by
    intro U V h
    apply Subtype.ext
    exact congrArg Composition.blocks h
  have hc := Fintype.card_le_of_injective f hinj
  have hc' : K.card ≤ 2 ^ (r - 1) := by
    simpa only [Fintype.card_coe, composition_card] using hc
  exact hc'.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le r 1))

theorem bridge_template_family_card (K : Finset (List ℕ × List ℕ))
    (t : BridgeTemplate) (r : ℕ)
    (ht : ∀ UV ∈ K, t.Applies UV.1 UV.2)
    (hpos : ∀ UV ∈ K, ∀ e ∈ UV.1, 0 < e)
    (hsum : ∀ UV ∈ K, UV.1.sum = r) :
    K.card ≤ 2 ^ r := by
  classical
  have hinj : Set.InjOn (Prod.fst : List ℕ × List ℕ → List ℕ)
      (↑K : Set (List ℕ × List ℕ)) := by
    intro UV hUV UV' hUV' heq
    exact Prod.ext heq (BridgeTemplate.right_unique (ht UV hUV)
      (by simpa only [heq] using ht UV' hUV'))
  rw [← card_image_of_injOn hinj]
  apply positive_word_family_card
  · intro U hU e he
    obtain ⟨UV, hUV, rfl⟩ := mem_image.mp hU
    exact hpos UV hUV e he
  · intro U hU
    obtain ⟨UV, hUV, rfl⟩ := mem_image.mp hU
    exact hsum UV hUV

set_option maxHeartbeats 200000 in
/-- Convert the exact integer entrance count to a real inverse-slope bound. -/
theorem entrance_factor_le (W m : ℕ) (hm : 0 < m) {P : ℝ} {j u : ℕ}
    (hPm : (3 : ℝ) ^ (j + u) ≤ P * m) :
    ((W / m + 1 : ℕ) : ℝ) ≤ 1 + (W : ℝ) * P / 3 ^ (j + u) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hpow : (0 : ℝ) < 3 ^ (j + u) := by positivity
  have hquot : (W : ℝ) / m ≤ (W : ℝ) * P / 3 ^ (j + u) := by
    apply (div_le_div_iff₀ hmR hpow).mpr
    calc
      _ ≤ (W : ℝ) * (P * m) := mul_le_mul_of_nonneg_left hPm (Nat.cast_nonneg W)
      _ = _ := by ring
  calc
    _ = ((W / m : ℕ) : ℝ) + 1 := by simp only [Nat.cast_add, Nat.cast_one]
    _ ≤ (W : ℝ) / m + 1 := add_le_add (show ((W / m : ℕ) : ℝ) ≤ (W : ℝ) / (m : ℝ) from Nat.cast_div_le) le_rfl
    _ ≤ _ := by linarith

/-- The bridge enumeration cost 2^r cancels the ordinary omitted inverse
slope 2^r/3^u. This is the finite quantitative witness saving. -/
theorem bridge_cost_cancellation (r u j : ℕ) {a R P W : ℝ}
    (ha : 0 < a) (hW : W * a ≤ 2 * R) (hP : 0 ≤ P) :
    (2 : ℝ) ^ r * (1 + W * P / 3 ^ (j + u)) ≤
      ((2 : ℝ) ^ r / 3 ^ u) / a *
        (3 ^ u * a + 2 * R * P / 3 ^ j) := by
  have h3j : (0 : ℝ) < 3 ^ j := by positivity
  have h3u : (0 : ℝ) < 3 ^ u := by positivity
  have heq : ((2 : ℝ) ^ r / 3 ^ u) / a *
      (3 ^ u * a + 2 * R * P / 3 ^ j) =
      (2 : ℝ) ^ r * (1 + (2 * R / a) * P / 3 ^ (j + u)) := by
    rw [pow_add]
    field_simp
  rw [heq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ ha).mpr hW) hP

/-- Costs of ALL compatible bridges in a fixed edited skeleton, using the
proven <=2^r enumeration and a uniform polynomial lattice-loss certificate. -/
theorem bridge_family_cost (K : Finset (List ℕ × List ℕ))
    (t : BridgeTemplate) (r u j W : ℕ) {a R P : ℝ}
    (ha : 0 < a) (hP : 0 ≤ P)
    (hWa : (W : ℝ) * a ≤ 2 * R)
    (ht : ∀ UV ∈ K, t.Applies UV.1 UV.2)
    (hpos : ∀ UV ∈ K, ∀ e ∈ UV.1, 0 < e)
    (hclock : ∀ UV ∈ K, UV.1.sum = r)
    (hindex : ∀ UV ∈ K, (3 : ℝ) ^ (j + u) ≤
      P * bridgeIndex j UV.1.sum UV.2.sum UV.1.length UV.2.length) :
    (∑ UV ∈ K,
      ((W / bridgeIndex j UV.1.sum UV.2.sum UV.1.length UV.2.length + 1 : ℕ) : ℝ)) ≤
      ((2 : ℝ) ^ r / 3 ^ u) / a *
        (3 ^ u * a + 2 * R * P / 3 ^ j) := by
  have hK : (K.card : ℝ) ≤ (2 : ℝ) ^ r := by
    exact_mod_cast bridge_template_family_card K t r ht hpos hclock
  have hcommon : 0 ≤ 1 + (W : ℝ) * P / 3 ^ (j + u) := by positivity
  calc
    _ ≤ ∑ _UV ∈ K, (1 + (W : ℝ) * P / 3 ^ (j + u)) := by
      apply sum_le_sum
      intro UV hUV
      exact entrance_factor_le W _ (bridgeIndex_pos _ _ _ _ _) (hindex UV hUV)
    _ = (K.card : ℝ) * (1 + (W : ℝ) * P / 3 ^ (j + u)) := by simp; ring
    _ ≤ (2 : ℝ) ^ r * (1 + (W : ℝ) * P / 3 ^ (j + u)) :=
      mul_le_mul_of_nonneg_right hK hcommon
    _ ≤ _ := bridge_cost_cancellation r u j ha hWa hP


/-- The natural diameter parameter can always be chosen within twice the
ordinary inverse width, whenever the common offset budget dominates aB. -/
theorem exists_diameter {a R : ℝ} (ha : 0 < a) (hR : a ≤ R) :
    ∃ W : ℕ, R ≤ a * W ∧ (W : ℝ) * a ≤ 2 * R := by
  let W := ⌈R / a⌉₊
  have hRn : 0 ≤ R := ha.le.trans hR
  have hlo := Nat.le_ceil (R / a)
  have hhi := Nat.ceil_lt_add_one (div_nonneg hRn ha.le)
  have hdiv : R / a * a = R := div_mul_cancel₀ R ha.ne'
  refine ⟨W, ?_, ?_⟩
  · have hm := mul_le_mul_of_nonneg_right hlo ha.le
    nlinarith
  · have hm := mul_lt_mul_of_pos_right hhi ha
    dsimp [W]
    nlinarith

/-- All bridges in one edited skeleton, including arbitrary actual
prefix/suffix stages. The index is a bridge PAIR, counted only once. -/
noncomputable def witnessSkeleton (pre post : List CountingStep)
    (K : Finset (List ℕ × List ℕ)) (sA jA sB jB W : ℕ) (RA RB : ℝ)
    (hRA : 0 ≤ RA) (hU : ∀ UV ∈ K, ∀ e ∈ UV.1, 0 < e)
    (hW : RB ≤ AdaptiveRestart.scale sB jB * W) : CountingStep := by
  classical
  exact CountingStep.alternatives (Finset.univ : Finset K) (fun UV =>
    chain (pre ++
      CountingStep.witness sA jA sB jB W RA RB UV.val.1 UV.val.2 hRA
        (hU UV.val UV.property) hW :: post))

theorem witnessSkeleton_cost (pre post : List CountingStep)
    (K : Finset (List ℕ × List ℕ)) (sA jA sB jB W : ℕ) (RA RB : ℝ)
    (hRA : 0 ≤ RA) (hU : ∀ UV ∈ K, ∀ e ∈ UV.1, 0 < e)
    (hW : RB ≤ AdaptiveRestart.scale sB jB * W) :
    (witnessSkeleton pre post K sA jA sB jB W RA RB hRA hU hW).cost =
      (pre.map CountingStep.cost).prod *
      (1 + RA / AdaptiveRestart.scale sA jA) *
      (∑ UV ∈ K,
        ((W / bridgeIndex jA UV.1.sum UV.2.sum UV.1.length UV.2.length + 1 : ℕ) : ℝ)) *
      (post.map CountingStep.cost).prod := by
  classical
  simp only [witnessSkeleton, CountingStep.alternatives, chain_cost,
    List.map_append, List.map_cons, List.prod_append, List.prod_cons,
    CountingStep.witness]
  simpa only [mul_sum, sum_mul, mul_assoc] using
    (Finset.sum_coe_sort K (fun UV =>
      (pre.map CountingStep.cost).prod *
      (1 + RA / AdaptiveRestart.scale sA jA) *
      ((W / bridgeIndex jA UV.1.sum UV.2.sum UV.1.length UV.2.length + 1 : ℕ) : ℝ) *
      (post.map CountingStep.cost).prod))

/-- Fully multiplied physical bound for one template and ALL its bridges,
all original fibers, every terminal choice and every initial dyadic lift. -/
theorem witness_skeleton_capacity
    (pre post : List CountingStep) (K : Finset (List ℕ × List ℕ))
    (t : BridgeTemplate) (sA jA sB jB W r u E N : ℕ)
    (RA RB R P0 : ℝ) (hRA : 0 ≤ RA) (hP0 : 0 ≤ P0)
    (hU : ∀ UV ∈ K, ∀ e ∈ UV.1, 0 < e)
    (hW : RB ≤ AdaptiveRestart.scale sB jB * W)
    (hWa : (W : ℝ) * AdaptiveRestart.scale sB jB ≤ 2 * R)
    (ht : ∀ UV ∈ K, t.Applies UV.1 UV.2)
    (hclock : ∀ UV ∈ K, UV.1.sum = r)
    (hindex : ∀ UV ∈ K, (3 : ℝ) ^ (jA + u) ≤
      P0 * bridgeIndex jA UV.1.sum UV.2.sum UV.1.length UV.2.length)
    (hN : 0 < N) (P O : Finset (ℕ × ℕ))
    (π : (ℕ × ℕ) → ℝ) (hπ : ∀ e ∈ P, 0 ≤ π e)
    (hrow : ∀ x, ∑ e ∈ P.filter (fun e => e.1 = x), π e ≤ 1 / (N : ℝ))
    (hpath : ∀ v ∈ P, ∃ o ∈ O,
      ((CountingStep.dyadic E).comp
        (witnessSkeleton pre post K sA jA sB jB W RA RB hRA hU hW)).accepts v o) :
    ∑ e ∈ P, π e ≤
      ((E + 1 : ℕ) : ℝ) ^ 2 * O.card *
      ((pre.map CountingStep.cost).prod *
        (1 + RA / AdaptiveRestart.scale sA jA) *
        (((2 : ℝ) ^ r / 3 ^ u) / AdaptiveRestart.scale sB jB *
          (3 ^ u * AdaptiveRestart.scale sB jB + 2 * R * P0 / 3 ^ jA)) *
        (post.map CountingStep.cost).prod) / N := by
  classical
  let k := witnessSkeleton pre post K sA jA sB jB W RA RB hRA hU hW
  have hc := terminal_count ((CountingStep.dyadic E).comp k) P O hpath
  have hcost := bridge_family_cost K t r u jA W (AdaptiveRestart.scale_pos sB jB)
    hP0 hWa ht hU hclock hindex
  have hpre : 0 ≤ (pre.map CountingStep.cost).prod := by
    apply List.prod_nonneg
    intro c hc
    obtain ⟨step, _, rfl⟩ := List.mem_map.mp hc
    exact step.cost_nonneg
  have hpost : 0 ≤ (post.map CountingStep.cost).prod := by
    apply List.prod_nonneg
    intro c hc
    obtain ⟨step, _, rfl⟩ := List.mem_map.mp hc
    exact step.cost_nonneg
  have hA : 0 ≤ 1 + RA / AdaptiveRestart.scale sA jA :=
    add_nonneg (by norm_num) (div_nonneg hRA (AdaptiveRestart.scale_pos sA jA).le)
  have htotal := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcost (mul_nonneg hpre hA)) hpost



  have hcostk : k.cost ≤
      (pre.map CountingStep.cost).prod *
      (1 + RA / AdaptiveRestart.scale sA jA) *
      (((2 : ℝ) ^ r / 3 ^ u) / AdaptiveRestart.scale sB jB *
        (3 ^ u * AdaptiveRestart.scale sB jB + 2 * R * P0 / 3 ^ jA)) *
      (post.map CountingStep.cost).prod := by
    rw [show k.cost = _ from witnessSkeleton_cost pre post K sA jA sB jB W RA RB hRA hU hW]
    exact htotal
  have hcard : (P.card : ℝ) ≤
      ((E + 1 : ℕ) : ℝ) ^ 2 * O.card *
      ((pre.map CountingStep.cost).prod *
        (1 + RA / AdaptiveRestart.scale sA jA) *
        (((2 : ℝ) ^ r / 3 ^ u) / AdaptiveRestart.scale sB jB *
          (3 ^ u * AdaptiveRestart.scale sB jB + 2 * R * P0 / 3 ^ jA)) *
        (post.map CountingStep.cost).prod) := by
    have hbound := mul_le_mul_of_nonneg_left hcostk
      (mul_nonneg (sq_nonneg ((E + 1 : ℕ) : ℝ)) (Nat.cast_nonneg O.card))
    apply hc.trans
    simpa only [CountingStep.comp, CountingStep.dyadic, mul_assoc,
      mul_comm, mul_left_comm] using hbound
  have hm : ∑ e ∈ P, π e ≤ (P.card : ℝ) / N := by
    calc
      _ ≤ ∑ _e ∈ P, 1 / (N : ℝ) :=
        sum_le_sum (fun e he => edge_le_marginal P π _ hπ hrow he)
      _ = _ := by simp [div_eq_mul_inv]
  exact hm.trans (div_le_div_of_nonneg_right hcard (by exact_mod_cast hN.le))

/-- A finite union of arbitrary skeleton bounds may be used before the
capacity normalization, without choosing a single script for all edges. -/
theorem physical_capacity_with_costs {ι : Type*} (I : Finset ι)
    (k : ι → CountingStep) (B : ι → ℝ)
    (hcost : ∀ i ∈ I, (k i).cost ≤ B i)
    (E N : ℕ) (hN : 0 < N) (P O : Finset (ℕ × ℕ))
    (π : (ℕ × ℕ) → ℝ) (hπ : ∀ e ∈ P, 0 ≤ π e)
    (hrow : ∀ x, ∑ e ∈ P.filter (fun e => e.1 = x), π e ≤ 1 / (N : ℝ))
    (hP : ∀ v ∈ P, ∃ o ∈ O,
      ((CountingStep.dyadic E).comp (CountingStep.alternatives I k)).accepts v o) :
    ∑ e ∈ P, π e ≤
      ((E + 1 : ℕ) : ℝ) ^ 2 * O.card * (∑ i ∈ I, B i) / N := by
  apply (physical_capacity I k E N hN P O π hπ hrow hP).trans
  apply div_le_div_of_nonneg_right _ (by exact_mod_cast hN.le)
  exact mul_le_mul_of_nonneg_left (sum_le_sum hcost)
    (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))


/-- The accepted polynomial valuation estimate supplies the counting input
for EVERY unequal bridge in a bounded-clock family. -/
theorem uniform_bridge_index (K : Finset (List ℕ × List ℕ)) (j u D : ℕ)
    (hodds : ∀ UV ∈ K, UV.1.length = u)
    (hD : ∀ UV ∈ K, max UV.1.sum UV.2.sum ≤ D)
    (hne : ∀ UV ∈ K, (UV.1.sum, UV.1.length) ≠ (UV.2.sum, UV.2.length)) :
    ∀ UV ∈ K, (3 : ℝ) ^ (j + u) ≤
      (3 * (D + 1) : ℕ) *
        bridgeIndex j UV.1.sum UV.2.sum UV.1.length UV.2.length := by
  intro UV hUV
  have h := word_bridgeIndex_polynomial_loss j UV.1 UV.2 (hne UV hUV)
  have hb : (3 : ℕ) ^ (j + UV.1.length) ≤ 3 * (D + 1) *
      bridgeIndex j UV.1.sum UV.2.sum UV.1.length UV.2.length :=
    h.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left 3 (Nat.add_le_add_right (hD UV hUV) 1)))
  have hbR : (3 : ℝ) ^ (j + UV.1.length) ≤
      (3 * (D + 1) : ℕ) * bridgeIndex j UV.1.sum UV.2.sum UV.1.length UV.2.length := by
    exact_mod_cast hb
  calc
    _ = (3 : ℝ) ^ (j + UV.1.length) := by rw [hodds UV hUV]
    _ ≤ _ := hbR

/-- The finite physical skeleton factor now has NO extra arithmetic or
residue-spacing premise: unequal actual bridge shapes suffice. -/
theorem witnessSkeleton_cost_of_unequal
    (pre post : List CountingStep) (K : Finset (List ℕ × List ℕ))
    (t : BridgeTemplate) (sA jA sB jB W r u D : ℕ) (RA RB R : ℝ)
    (hRA : 0 ≤ RA) (hU : ∀ UV ∈ K, ∀ e ∈ UV.1, 0 < e)
    (hW : RB ≤ AdaptiveRestart.scale sB jB * W)
    (hWa : (W : ℝ) * AdaptiveRestart.scale sB jB ≤ 2 * R)
    (ht : ∀ UV ∈ K, t.Applies UV.1 UV.2)
    (hclock : ∀ UV ∈ K, UV.1.sum = r)
    (hodds : ∀ UV ∈ K, UV.1.length = u)
    (hD : ∀ UV ∈ K, max UV.1.sum UV.2.sum ≤ D)
    (hne : ∀ UV ∈ K, (UV.1.sum, UV.1.length) ≠ (UV.2.sum, UV.2.length)) :
    (witnessSkeleton pre post K sA jA sB jB W RA RB hRA hU hW).cost ≤
      (pre.map CountingStep.cost).prod *
      (1 + RA / AdaptiveRestart.scale sA jA) *
      (((2 : ℝ) ^ r / 3 ^ u) / AdaptiveRestart.scale sB jB *
        (3 ^ u * AdaptiveRestart.scale sB jB +
          2 * R * (3 * (D + 1) : ℕ) / 3 ^ jA)) *
      (post.map CountingStep.cost).prod := by
  have hcost := bridge_family_cost K t r u jA W
    (AdaptiveRestart.scale_pos sB jB) (Nat.cast_nonneg (3 * (D + 1)))
    hWa ht hU hclock (uniform_bridge_index K jA u D hodds hD hne)
  have hpre : 0 ≤ (pre.map CountingStep.cost).prod := by
    apply List.prod_nonneg
    intro c hc
    obtain ⟨step, _, rfl⟩ := List.mem_map.mp hc
    exact step.cost_nonneg
  have hpost : 0 ≤ (post.map CountingStep.cost).prod := by
    apply List.prod_nonneg
    intro c hc
    obtain ⟨step, _, rfl⟩ := List.mem_map.mp hc
    exact step.cost_nonneg
  have hA : 0 ≤ 1 + RA / AdaptiveRestart.scale sA jA :=
    add_nonneg (by norm_num) (div_nonneg hRA (AdaptiveRestart.scale_pos sA jA).le)
  rw [witnessSkeleton_cost]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcost (mul_nonneg hpre hA)) hpost

/-- Terminal physical capacity theorem with all spacing proved from
unequal bridge shapes. Offset budgets and actual path membership remain
explicit, for the separate typical-cut and script-encoding owners. -/
theorem witness_unequal_capacity
    (pre post : List CountingStep) (K : Finset (List ℕ × List ℕ))
    (t : BridgeTemplate) (sA jA sB jB W r u D E N : ℕ)
    (RA RB R : ℝ) (hRA : 0 ≤ RA)
    (hU : ∀ UV ∈ K, ∀ e ∈ UV.1, 0 < e)
    (hW : RB ≤ AdaptiveRestart.scale sB jB * W)
    (hWa : (W : ℝ) * AdaptiveRestart.scale sB jB ≤ 2 * R)
    (ht : ∀ UV ∈ K, t.Applies UV.1 UV.2)
    (hclock : ∀ UV ∈ K, UV.1.sum = r)
    (hodds : ∀ UV ∈ K, UV.1.length = u)
    (hD : ∀ UV ∈ K, max UV.1.sum UV.2.sum ≤ D)
    (hne : ∀ UV ∈ K, (UV.1.sum, UV.1.length) ≠ (UV.2.sum, UV.2.length))
    (hN : 0 < N) (P O : Finset (ℕ × ℕ))
    (π : (ℕ × ℕ) → ℝ) (hπ : ∀ e ∈ P, 0 ≤ π e)
    (hrow : ∀ x, ∑ e ∈ P.filter (fun e => e.1 = x), π e ≤ 1 / (N : ℝ))
    (hpath : ∀ v ∈ P, ∃ o ∈ O,
      ((CountingStep.dyadic E).comp
        (witnessSkeleton pre post K sA jA sB jB W RA RB hRA hU hW)).accepts v o) :
    ∑ e ∈ P, π e ≤
      ((E + 1 : ℕ) : ℝ) ^ 2 * O.card *
      ((pre.map CountingStep.cost).prod *
        (1 + RA / AdaptiveRestart.scale sA jA) *
        (((2 : ℝ) ^ r / 3 ^ u) / AdaptiveRestart.scale sB jB *
          (3 ^ u * AdaptiveRestart.scale sB jB +
            2 * R * (3 * (D + 1) : ℕ) / 3 ^ jA)) *
        (post.map CountingStep.cost).prod) / N :=
  witness_skeleton_capacity pre post K t sA jA sB jB W r u E N
    RA RB R (3 * (D + 1) : ℕ) hRA (Nat.cast_nonneg _)
    hU hW hWa ht hclock (uniform_bridge_index K jA u D hodds hD hne)
    hN P O π hπ hrow hpath

end CollatzConjecture.HV06PhysicalWitness
