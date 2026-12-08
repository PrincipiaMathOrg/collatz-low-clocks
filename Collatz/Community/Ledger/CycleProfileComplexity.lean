import Collatz.Community.Ledger.BinaryAlphabetCycles
import Collatz.Community.Ledger.NormalizedRankPolynomial
import Collatz.Community.Ledger.PeriodicRankSupportCount
import Collatz.Community.Ledger.RankMaximum
import Collatz.Community.Ledger.PeriodicRankExclusion

/- Five proof targets in a single ledger submission.
The arithmetic, complexity and finite actual-gap bounds are unconditional.
The logarithmic/infinite-family results explicitly assume
PeriodicRank.RhinTwoLogBound; no transcendence axiom is added.
Prepared and checked personally; no subagents or delegated work. -/

/- Deliverable 1: CycleBlockArithmetic. All source proofs are included below. -/
namespace CollatzConjecture.CycleBlockArithmetic

open BinaryAlphabet BinaryRounded

/-- Common exponent blocks identify their terminal states modulo a full ternary power.
No alphabet restriction is used. -/
theorem block_injective_of_height_bound {ι : Type} (σ : Equiv.Perm ι)
    (a y : ι → ℕ) (b Y ell : ℕ)
    (hedge : ∀ i, 2 ^ a i * y (σ i) = 3 * y i + b)
    (hy : Function.Injective y) (hbound : ∀ i, y i ≤ Y) (hbig : Y < 3 ^ ell) :
    Function.Injective (profileWord (σ : ι → ι) a ell) := by
  intro i j he
  have hi := scaledWord_profileWord (σ : ι → ι) a y b hedge ell i
  have hj := scaledWord_profileWord (σ : ι → ι) a y b hedge ell j
  rw [he] at hi
  have hm := scaledWord_end_modEq hi hj
  have hm' : y ((σ : ι → ι)^[ell] i) ≡ y ((σ : ι → ι)^[ell] j) [MOD 3 ^ ell] := by
    simpa only [profileWord_length] using hm
  have hends := hy (hm'.eq_of_lt_of_lt ((hbound _).trans_lt hbig) ((hbound _).trans_lt hbig))
  exact (σ.injective.iterate ell) hends

def block (w : List ℕ) (ell : ℕ) : Fin w.length → List ℕ :=
  profileWord (finRotate w.length) (phaseExponent w) ell

noncomputable def maximumNumerator (w : List ℕ) : ℕ :=
  Finset.univ.sup (phaseHeight w)

noncomputable def phaseMaximum (w : List ℕ) : ℝ :=
  (maximumNumerator w : ℝ) / (cycleRoot w).den

noncomputable def blockComplexity (w : List ℕ) (ell : ℕ) : ℕ :=
  (Finset.univ.image (block w ell)).card

theorem phaseHeight_le_maximum (w : List ℕ) (i : Fin w.length) :
    phaseHeight w i ≤ maximumNumerator w :=
  Finset.le_sup (Finset.mem_univ i)

/-- Actual primitive rational cycles have injective long blocks, for every positive alphabet. -/
theorem actual_block_injective (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hpos : ∀ a ∈ w, 0 < a) (hp : PrimitiveRotations w) (ell : ℕ)
    (hbig : maximumNumerator w < 3 ^ ell) : Function.Injective (block w ell) :=
  block_injective_of_height_bound (finRotate w.length) (phaseExponent w) (phaseHeight w)
    (cycleRoot w).den (maximumNumerator w) ell (phaseHeight_edge w hd)
    (phaseHeight_injective w hd hpos hp) (phaseHeight_le_maximum w) hbig

theorem equal_blocks_force_numerator_height (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hpos : ∀ a ∈ w, 0 < a) (hp : PrimitiveRotations w) {ell : ℕ}
    {i j : Fin w.length} (hne : i ≠ j) (he : block w ell i = block w ell j) :
    3 ^ ell ≤ maximumNumerator w := by
  by_contra! hh
  exact hne (actual_block_injective w hd hpos hp ell hh he)

theorem block_eq_take_rotate (w : List ℕ) (ell : ℕ) (hell : ell ≤ w.length)
    (i : Fin w.length) : block w ell i = (w.rotate i.val).take ell := by
  induction ell generalizing i with
  | zero => simp [block, profileWord]
  | succ ell ih =>
      have hne : w.rotate i.val ≠ [] := by
        intro hz
        have hh := congrArg List.length hz
        simp only [List.length_rotate, List.length_nil] at hh
        omega
      cases he : w.rotate i.val with
      | nil => exact (hne he).elim
      | cons a v =>
          have hl : ell ≤ v.length := by
            have hh := congrArg List.length he
            simp only [List.length_rotate, List.length_cons] at hh
            omega
          change phaseExponent w i :: block w ell ((finRotate w.length) i) = _
          rw [ih (by omega), rotate_finRotate, he, rotate_one_cons]
          simp only [phaseExponent, he, List.headD_cons, List.take_succ_cons]
          rw [List.take_append_of_le_length hl]

/-- The actual common-prefix statement, rather than a supplied abstract state certificate. -/
theorem common_prefix_forces_numerator_height (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hpos : ∀ a ∈ w, 0 < a) (hp : PrimitiveRotations w) {ell : ℕ} (hell : ell ≤ w.length)
    {i j : Fin w.length} (hne : i ≠ j)
    (he : (w.rotate i.val).take ell = (w.rotate j.val).take ell) :
    3 ^ ell ≤ maximumNumerator w := by
  apply equal_blocks_force_numerator_height w hd hpos hp hne
  rwa [block_eq_take_rotate w ell hell, block_eq_take_rotate w ell hell]

theorem maximumNumerator_eq_den_mul_phaseMaximum (w : List ℕ) :
    (maximumNumerator w : ℝ) = (cycleRoot w).den * phaseMaximum w := by
  have hb : ((cycleRoot w).den : ℝ) ≠ 0 := by exact_mod_cast (Rat.den_pos _).ne'
  dsimp [phaseMaximum]
  field_simp

theorem phaseRoot_le_phaseMaximum (w : List ℕ) (hd : 0 < cycleDenominator w)
    (i : Fin w.length) : (phaseRoot w i : ℝ) ≤ phaseMaximum w := by
  have he : ((cycleRoot w).den : ℝ) * (phaseRoot w i : ℝ) = phaseHeight w i := by
    exact_mod_cast den_mul_phaseRoot w hd i
  have hb : (0 : ℝ) < (cycleRoot w).den := by exact_mod_cast Rat.den_pos _
  apply (le_div_iff₀ hb).mpr
  rw [mul_comm, he]
  exact_mod_cast phaseHeight_le_maximum w i

theorem phaseMaximum_le_of_phase_bound (w : List ℕ) (hd : 0 < cycleDenominator w)
    (M : ℝ) (hM : ∀ i : Fin w.length, (phaseRoot w i : ℝ) ≤ M) :
    phaseMaximum w ≤ M := by
  have hn : 0 < w.length := by
    by_contra! hh
    have : w = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this, cycleDenominator] at hd
  obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset (Fin w.length)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (phaseHeight w)
  have he : ((cycleRoot w).den : ℝ) * (phaseRoot w i : ℝ) = phaseHeight w i := by
    exact_mod_cast den_mul_phaseRoot w hd i
  have hb : (0 : ℝ) < (cycleRoot w).den := by exact_mod_cast Rat.den_pos _
  apply (div_le_iff₀ hb).mpr
  change (maximumNumerator w : ℝ) ≤ M * (cycleRoot w).den
  rw [show maximumNumerator w = phaseHeight w i from hmax, ← he]
  nlinarith [hM i]

/-- A shared exponent block forces exponential reduced denominator times actual phase maximum. -/
theorem common_prefix_denominator_bound (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hpos : ∀ a ∈ w, 0 < a) (hp : PrimitiveRotations w) {ell : ℕ} (hell : ell ≤ w.length)
    {i j : Fin w.length} (hne : i ≠ j)
    (he : (w.rotate i.val).take ell = (w.rotate j.val).take ell) :
    (3 : ℝ) ^ ell ≤ (cycleRoot w).den * phaseMaximum w := by
  rw [← maximumNumerator_eq_den_mul_phaseMaximum]
  exact_mod_cast common_prefix_forces_numerator_height w hd hpos hp hell hne he

/-- Low ACTUAL block complexity forces the same arithmetic bound without choosing a match. -/
theorem low_complexity_denominator_bound (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hpos : ∀ a ∈ w, 0 < a) (hp : PrimitiveRotations w) (ell : ℕ)
    (hsmall : blockComplexity w ell < w.length) :
    (3 : ℝ) ^ ell ≤ (cycleRoot w).den * phaseMaximum w := by
  rw [← maximumNumerator_eq_den_mul_phaseMaximum]
  suffices 3 ^ ell ≤ maximumNumerator w by exact_mod_cast this
  by_contra! hheight
  have hi := actual_block_injective w hd hpos hp ell hheight
  have he : blockComplexity w ell = w.length := by
    unfold blockComplexity
    rw [Finset.card_image_of_injective _ hi]
    simp
  omega

#print axioms block_injective_of_height_bound
#print axioms actual_block_injective
#print axioms common_prefix_forces_numerator_height
#print axioms phaseRoot_le_phaseMaximum
#print axioms phaseMaximum_le_of_phase_bound
#print axioms common_prefix_denominator_bound
#print axioms low_complexity_denominator_bound

end CollatzConjecture.CycleBlockArithmetic

/- Deliverable 2: RankBlockComplexity. All source proofs are included below. -/
namespace CollatzConjecture.RankBlockComplexity

open RankLift BinaryAlphabet BinaryRounded CycleBlockArithmetic
open Fin.CommRing

noncomputable def changes {ι α : Type*} [Fintype ι] (τ : ι → ι) (f : ι → α) : Finset ι := by
  classical
  exact Finset.univ.filter (fun r => f (τ r) ≠ f r)

theorem mem_changes {ι α : Type*} [Fintype ι] (τ : ι → ι) (f : ι → α) (r : ι) :
    r ∈ changes τ f ↔ f (τ r) ≠ f r := by classical exact by simp [changes]

theorem changes_precompose_card_le {ι α : Type*} [Fintype ι]
    (τ : ι → ι) (σ : Equiv.Perm ι) (hcomm : Function.Commute τ σ) (f : ι → α) :
    (changes τ (fun r => f (σ r))).card ≤ (changes τ f).card := by
  classical
  have hs : changes τ (fun r => f (σ r)) ⊆ (changes τ f).image σ.symm := by
    intro r hr
    apply Finset.mem_image.mpr
    refine ⟨σ r, ?_, by simp⟩
    rw [mem_changes] at hr ⊢
    rwa [hcomm r] 
  exact (Finset.card_le_card hs).trans Finset.card_image_le

theorem changes_profileWord_card_le {ι : Type} [Fintype ι]
    (τ : ι → ι) (σ : Equiv.Perm ι) (hcomm : Function.Commute τ σ)
    (f : ι → ℕ) (ell : ℕ) :
    (changes τ (profileWord (σ : ι → ι) f ell)).card ≤ ell * (changes τ f).card := by
  classical
  induction ell with
  | zero => simp [changes, profileWord]
  | succ ell ih =>
      have hs : changes τ (profileWord (σ : ι → ι) f (ell + 1)) ⊆
          changes τ f ∪ changes τ (fun r => profileWord (σ : ι → ι) f ell (σ r)) := by
        intro r hr
        rw [Finset.mem_union, mem_changes, mem_changes]
        by_contra! hh
        apply (mem_changes _ _ _).mp hr
        simp only [profileWord]
        rw [hh.1, hh.2]
      have hb := changes_precompose_card_le τ σ hcomm (profileWord (σ : ι → ι) f ell)
      have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
      nlinarith

/-- Every code value is represented at an initial d-site rank or a changing rank. -/
theorem image_card_le_initial_add_changes {k d : ℕ} (hdpos : 0 < d) (hd : d < k + 1)
    {α : Type*} [DecidableEq α] (f : Fin (k + 1) → α) :
    (Finset.univ.image f).card ≤ d + (changes (predecessor k d) f).card := by
  classical
  let initial : Finset (Fin (k + 1)) := Finset.univ.filter (fun r => r.val < d)
  let S := initial ∪ changes (predecessor k d) f
  have hreps : ∀ r : Fin (k + 1), ∃ z ∈ S, f z = f r := by
    intro r
    have hall : ∀ n : ℕ, ∀ r : Fin (k + 1), r.val = n → ∃ z ∈ S, f z = f r := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
          intro r hr
          by_cases hi : r.val < d
          · exact ⟨r, Finset.mem_union_left _ (by simp [initial, hi]), rfl⟩
          · by_cases hc : f (predecessor k d r) = f r
            · have hv := PeriodicRank.predecessor_val_add_of_le hd (by omega : d ≤ r.val)
              obtain ⟨z, hz, he⟩ := ih (predecessor k d r).val (by omega)
                (predecessor k d r) rfl
              exact ⟨z, hz, he.trans hc⟩
            · exact ⟨r, Finset.mem_union_right _ ((mem_changes _ _ _).mpr hc), rfl⟩
    exact hall r.val r rfl
  have hs : Finset.univ.image f ⊆ S.image f := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z, hz, he⟩ := hreps r
    exact Finset.mem_image.mpr ⟨z, hz, he⟩
  have hc := (Finset.card_le_card hs).trans Finset.card_image_le
  have hinit : initial.card ≤ d := by
    let g : {r : Fin (k + 1) // r ∈ initial} → Fin d :=
      fun r => ⟨r.val.val, (Finset.mem_filter.mp r.property).2⟩
    have hg : Function.Injective g := by
      intro r t he
      apply Subtype.ext
      apply Fin.ext
      exact congrArg (fun x : Fin d => x.val) he
    have hh := Fintype.card_le_of_injective g hg
    simpa using hh
  have hu := Finset.card_union_le initial (changes (predecessor k d) f)
  dsimp [S] at hc
  omega

def prefixData (a : ℕ) (v : List ℕ) (i : Fin (v.length + 1)) : ℕ :=
  ((a :: v).take i.val).sum

noncomputable def rankEquiv (a : ℕ) (v : List ℕ)
    (hcop : Nat.Coprime (a :: v).sum (v.length + 1)) : Equiv.Perm (Fin (v.length + 1)) :=
  Equiv.ofBijective (NormalizedRankPolynomial.rank v.length (a :: v).sum (prefixData a v))
    (NormalizedRankPolynomial.rank_bijective v.length (a :: v).sum (prefixData a v) hcop)

noncomputable def height (a : ℕ) (v : List ℕ)
    (hcop : Nat.Coprime (a :: v).sum (v.length + 1)) (r : Fin (v.length + 1)) : ℕ :=
  NormalizedRankPolynomial.height v.length (a :: v).sum (prefixData a v)
    ((rankEquiv a v hcop).symm r)

noncomputable def exponent (a : ℕ) (v : List ℕ)
    (hcop : Nat.Coprime (a :: v).sum (v.length + 1)) (r : Fin (v.length + 1)) : ℕ :=
  phaseExponent (a :: v) ((rankEquiv a v hcop).symm r)

theorem rankEquiv_apply (a : ℕ) (v : List ℕ)
    (hcop : Nat.Coprime (a :: v).sum (v.length + 1)) (i : Fin (v.length + 1)) :
    rankEquiv a v hcop i =
      NormalizedRankPolynomial.rank v.length (a :: v).sum (prefixData a v) i := rfl

theorem rankEquiv_next (a : ℕ) (v : List ℕ)
    (hcop : Nat.Coprime (a :: v).sum (v.length + 1)) (i : Fin (v.length + 1)) :
    rankEquiv a v hcop ((finRotate (v.length + 1)) i) =
      predecessor v.length (a :: v).sum (rankEquiv a v hcop i) := by
  simp only [rankEquiv_apply, NormalizedRankPolynomial.rank_as_phase _ _ _ hcop,
    predecessor_apply]
  rw [← phaseRank_rotate v.length (a :: v).sum hcop i, predecessor_apply]
  ring

theorem phaseExponent_eq_getD (w : List ℕ) (i : Fin w.length) :
    phaseExponent w i = w.getD i.val 0 := by
  rw [phaseExponent, List.headD_eq_head?_getD, List.head?_rotate i.isLt]
  rfl

theorem prefix_step (a : ℕ) (v : List ℕ) (i : Fin (v.length + 1)) :
    ((a :: v).take (i.val + 1)).sum = prefixData a v i + phaseExponent (a :: v) i := by
  rw [phaseExponent_eq_getD, List.take_succ_eq_append_getElem i.isLt, List.sum_append,
    List.getD_eq_getElem _ 0 i.isLt]
  rfl

/-- The actual word exponent is recovered from canonical rank height and the mechanical wrap. -/
theorem exponent_height_identity (a : ℕ) (v : List ℕ)
    (hcop : Nat.Coprime (a :: v).sum (v.length + 1)) (r : Fin (v.length + 1)) :
    (exponent a v hcop r : ℤ) = (wrap v.length (a :: v).sum r : ℤ) +
      (height a v hcop (predecessor v.length (a :: v).sum r) : ℤ) - height a v hcop r := by
  obtain ⟨i, rfl⟩ := (rankEquiv a v hcop).surjective r
  have hi := NormalizedRankPolynomial.normalized_clock v.length (a :: v).sum (prefixData a v) i
  have hj := NormalizedRankPolynomial.normalized_clock v.length (a :: v).sum (prefixData a v)
    ((finRotate (v.length + 1)) i)
  have hh := wrap_identity v.length (a :: v).sum (rankEquiv a v hcop i)
  rw [← rankEquiv_next] at hh
  have hw : ((rankEquiv a v hcop i).val : ℤ) + (v.length + 1 : ℕ) *
      (wrap v.length (a :: v).sum (rankEquiv a v hcop i) : ℤ) =
      (a :: v).sum + ((rankEquiv a v hcop ((finRotate (v.length + 1)) i)).val : ℤ) := by
    exact_mod_cast hh
  have hp := prefix_step a v i
  simp only [height, exponent, Equiv.symm_apply_apply]
  rw [← rankEquiv_next, Equiv.symm_apply_apply]
  rw [← rankEquiv_apply a v hcop i] at hi
  rw [← rankEquiv_apply a v hcop ((finRotate (v.length + 1)) i)] at hj
  by_cases hlast : i = Fin.last v.length
  · have hij : ((finRotate (v.length + 1)) i).val = 0 := by simp [hlast]
    have hip : i.val + 1 = (a :: v).length := by simp [hlast]
    rw [hip, List.take_length] at hp
    have hz : prefixData a v ((finRotate (v.length + 1)) i) = 0 := by
      unfold prefixData
      rw [hij]
      rfl
    rw [hz, hij] at hj
    have hiv : (i.val : ℤ) = v.length := by simp [hlast]
    have hpr : ((a :: v).sum : ℤ) = (prefixData a v i : ℤ) + phaseExponent (a :: v) i := by
      exact_mod_cast hp
    push_cast at hi hj hw
    rw [hiv] at hi
    have hn : (0 : ℤ) < (v.length : ℤ) + 1 := by omega
    nlinarith
  · have hij := coe_finRotate_of_ne_last hlast
    have hz : prefixData a v ((finRotate (v.length + 1)) i) =
        prefixData a v i + phaseExponent (a :: v) i := by
      simpa only [prefixData, hij] using hp
    rw [hz, hij] at hj
    push_cast at hi hj hw
    have hn : (0 : ℤ) < (v.length : ℤ) + 1 := by omega
    nlinarith

theorem predecessor_commute (k d s : ℕ) :
    Function.Commute (predecessor k d) (predecessor k s) := by
  intro r
  simp only [predecessor_apply]
  ring

theorem wrap_formula (k s : ℕ) (r : Fin (k + 1)) :
    wrap k s r = s / (k + 1) + if r.val < s % (k + 1) then 1 else 0 := by
  have hm : ((s % (k + 1) : ℕ) : Fin (k + 1)) = (s : Fin (k + 1)) := by
    apply Fin.ext
    simp [Fin.val_natCast]
  have hp : predecessor k s r = predecessor k (s % (k + 1)) r := by
    simp only [predecessor_apply, hm]
  have hsmall : s % (k + 1) < k + 1 := Nat.mod_lt _ (by omega)
  have ht := wrap_identity k s r
  have hs := wrap_identity k (s % (k + 1)) r
  rw [hp] at ht
  have hd := Nat.mod_add_div s (k + 1)
  have he : wrap k s r = s / (k + 1) + wrap k (s % (k + 1)) r := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < k + 1)
    nlinarith
  rw [he]
  split_ifs with hr
  · rw [PeriodicRank.wrap_eq_one_of_lt hsmall hr]
  · rw [PeriodicRank.wrap_eq_zero_of_le hsmall (by omega)]

theorem threshold_changes_card_le {k d t : ℕ} (hd : d < k + 1) :
    (changes (predecessor k d) (fun r : Fin (k + 1) => if r.val < t then 1 else 0 :
      Fin (k + 1) → ℕ)).card ≤ 2 * d := by
  classical
  let f : Bool × Fin d → Fin (k + 1) := fun z =>
    (if z.1 then (t : Fin (k + 1)) else 0) + (z.2.val : Fin (k + 1))
  have hs : changes (predecessor k d) (fun r : Fin (k + 1) => if r.val < t then 1 else 0 :
      Fin (k + 1) → ℕ) ⊆ Finset.univ.image f := by
    intro r hr
    have hne := (mem_changes _ _ _).mp hr
    apply Finset.mem_image.mpr
    by_cases hsmall : r.val < d
    · refine ⟨(false, ⟨r.val, hsmall⟩), Finset.mem_univ _, ?_⟩
      simp [f]
    · have hv := PeriodicRank.predecessor_val_add_of_le hd (by omega : d ≤ r.val)
      have hleft : t ≤ r.val ∧ r.val < t + d := by
        split_ifs at hne <;> omega
      refine ⟨(true, ⟨r.val - t, by omega⟩), Finset.mem_univ _, ?_⟩
      simp only [f, ite_true, ← Nat.cast_add, Nat.add_sub_of_le hleft.1,
        Fin.cast_val_eq_self]
  have hc := (Finset.card_le_card hs).trans Finset.card_image_le
  simpa using hc

theorem wrap_changes_card_le {k d s : ℕ} (hd : d < k + 1) :
    (changes (predecessor k d) (wrap k s)).card ≤ 2 * d := by
  classical
  have he : changes (predecessor k d) (wrap k s) =
      changes (predecessor k d)
        (fun r : Fin (k + 1) => if r.val < s % (k + 1) then 1 else 0 : Fin (k + 1) → ℕ) := by
    ext r
    simp only [mem_changes, wrap_formula, ne_eq, Nat.add_left_cancel_iff]
  rw [he]
  exact threshold_changes_card_le hd

theorem periodic_height_changes_card_le {k d q : ℕ} (hd : d < k + 1)
    (lo hi : Fin q → ℕ) (h : Fin (k + 1) → ℕ)
    (hsupport : ∀ r, h r ≠ 0 → ∃ j, lo j ≤ r.val ∧ r.val ≤ hi j)
    (hperiod : ∀ j (a b : Fin (k + 1)),
      lo j ≤ a.val → b.val ≤ hi j → a.val + d = b.val → h a = h b) :
    (changes (predecessor k d) h).card ≤ (2 * q + 1) * d := by
  classical
  have hs : ∀ r ∈ changes (predecessor k d) h, PeriodicRank.BoundaryStrips lo hi d r := by
    intro r hr
    have hh := (mem_changes _ _ _).mp hr
    by_cases hsmall : r.val < d
    · exact Or.inl hsmall
    · apply PeriodicRank.first_difference_boundary_support hd lo hi (fun r => (h r : ℤ))
        (fun r hr => hsupport r (by exact_mod_cast hr))
        (fun j a b ha hb hab => by exact_mod_cast hperiod j a b ha hb hab) r
      intro hz
      have hw := PeriodicRank.wrap_eq_zero_of_le hd (by omega : d ≤ r.val)
      rw [PeriodicRank.shiftDifference_apply, hw, pow_zero, one_mul] at hz
      apply hh
      exact_mod_cast (show (h (predecessor k d r) : ℤ) = (h r : ℤ) by linarith)
  let f : {r : Fin (k + 1) // r ∈ changes (predecessor k d) h} →
      {r : Fin (k + 1) // PeriodicRank.BoundaryStrips lo hi d r} :=
    fun r => ⟨r.val, hs r.val r.property⟩
  have hf : Function.Injective f := by
    intro r z he
    apply Subtype.ext
    exact congrArg (fun r : {r : Fin (k + 1) // PeriodicRank.BoundaryStrips lo hi d r} => r.val) he
  have hc := Fintype.card_le_of_injective f hf
  have hb := PeriodicRank.boundaryStrips_card_le (k := k) (d := d) lo hi
  simp only [Fintype.card_coe] at hc
  rw [Nat.card_eq_fintype_card] at hb
  exact hc.trans hb

theorem exponent_changes_card_le {a : ℕ} {v : List ℕ}
    (hcop : Nat.Coprime (a :: v).sum (v.length + 1)) {d : ℕ} (hd : d < v.length + 1) :
    (changes (predecessor v.length d) (exponent a v hcop)).card ≤
      2 * (changes (predecessor v.length d) (height a v hcop)).card + 2 * d := by
  classical
  let τ := predecessor v.length d
  let σ := predecessor v.length (a :: v).sum
  let h := height a v hcop
  let W := wrap v.length (a :: v).sum
  have hs : changes τ (exponent a v hcop) ⊆ changes τ W ∪
      (changes τ h ∪ changes τ (fun r => h (σ r))) := by
    intro r hr
    rw [Finset.mem_union, Finset.mem_union, mem_changes, mem_changes, mem_changes]
    by_contra! hh
    apply (mem_changes _ _ _).mp hr
    have hi := exponent_height_identity a v hcop r
    have hj := exponent_height_identity a v hcop (τ r)
    have he : (exponent a v hcop (τ r) : ℤ) = (exponent a v hcop r : ℤ) := by
      have hwr : W (τ r) = W r := hh.1
      have hhr : h (τ r) = h r := hh.2.1
      have hsr : h (σ (τ r)) = h (σ r) := hh.2.2
      change (exponent a v hcop (τ r) : ℤ) = _
      change (exponent a v hcop r : ℤ) = (W r : ℤ) + h (σ r) - h r at hi
      change (exponent a v hcop (τ r) : ℤ) = (W (τ r) : ℤ) + h (σ (τ r)) - h (τ r) at hj
      rw [hwr, hhr, hsr] at hj
      exact hj.trans hi.symm
    exact_mod_cast he
  have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have hc' := Finset.card_union_le (changes τ h) (changes τ (fun r => h (σ r)))
  have hp := changes_precompose_card_le τ σ (predecessor_commute _ _ _) h
  have hw := wrap_changes_card_le (s := (a :: v).sum) hd
  change (changes τ W).card ≤ 2 * d at hw
  change (changes τ (exponent a v hcop)).card ≤ 2 * (changes τ h).card + 2 * d
  omega

theorem inverse_predecessor (a : ℕ) (v : List ℕ)
    (hcop : Nat.Coprime (a :: v).sum (v.length + 1)) (r : Fin (v.length + 1)) :
    (rankEquiv a v hcop).symm (predecessor v.length (a :: v).sum r) =
      finRotate (v.length + 1) ((rankEquiv a v hcop).symm r) := by
  apply (rankEquiv a v hcop).injective
  rw [Equiv.apply_symm_apply, rankEquiv_next, Equiv.apply_symm_apply]

theorem rank_block_eq (a : ℕ) (v : List ℕ)
    (hcop : Nat.Coprime (a :: v).sum (v.length + 1)) (ell : ℕ) (r : Fin (v.length + 1)) :
    profileWord (predecessor v.length (a :: v).sum) (exponent a v hcop) ell r =
      block (a :: v) ell ((rankEquiv a v hcop).symm r) := by
  induction ell generalizing r with
  | zero => rfl
  | succ ell ih =>
      change exponent a v hcop r :: _ = phaseExponent (a :: v) ((rankEquiv a v hcop).symm r) :: _
      rw [ih, inverse_predecessor]
      rfl

/-- A bound on actual rank-height changes gives a bound on actual word block complexity.
Height amplitude and the exponent alphabet are unrestricted. -/
theorem actual_block_complexity_of_changes (a : ℕ) (v : List ℕ)
    (hcop : Nat.Coprime (a :: v).sum (v.length + 1)) {d : ℕ}
    (hdpos : 0 < d) (hd : d < v.length + 1) (ell : ℕ) :
    blockComplexity (a :: v) ell ≤ d +
      (2 * (changes (predecessor v.length d) (height a v hcop)).card + 2 * d) * ell := by
  classical
  let f := profileWord (predecessor v.length (a :: v).sum) (exponent a v hcop) ell
  have he : Finset.univ.image f = Finset.univ.image (block (a :: v) ell) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨(rankEquiv a v hcop).symm r, (rank_block_eq a v hcop ell r).symm.trans hr⟩
    · rintro ⟨i, hi⟩
      refine ⟨rankEquiv a v hcop i, ?_⟩
      change profileWord (predecessor v.length (a :: v).sum) (exponent a v hcop) ell
        (rankEquiv a v hcop i) = z
      rw [rank_block_eq a v hcop ell _, Equiv.symm_apply_apply]
      exact hi
  have hc := image_card_le_initial_add_changes hdpos hd f
  have hp := changes_profileWord_card_le (predecessor v.length d)
    (predecessor v.length (a :: v).sum) (predecessor_commute _ _ _) (exponent a v hcop) ell
  have hx := exponent_changes_card_le hcop hd
  unfold blockComplexity
  rw [← he]
  change (changes (predecessor v.length d) f).card ≤
    ell * (changes (predecessor v.length d) (exponent a v hcop)).card at hp
  calc
    _ ≤ d + (changes (predecessor v.length d) f).card := hc
    _ ≤ d + ell * (2 * (changes (predecessor v.length d) (height a v hcop)).card + 2 * d) :=
      Nat.add_le_add_left (hp.trans (Nat.mul_le_mul_left ell hx)) d
    _ = _ := by ring

/-- Actual periodic height profiles have linear complexity, with every rank/word adapter derived. -/
theorem actual_periodic_block_complexity (a : ℕ) (v : List ℕ)
    (hcop : Nat.Coprime (a :: v).sum (v.length + 1)) {d q : ℕ}
    (hdpos : 0 < d) (hd : d < v.length + 1)
    (lo hi : Fin q → ℕ)
    (hsupport : ∀ r, height a v hcop r ≠ 0 → ∃ j, lo j ≤ r.val ∧ r.val ≤ hi j)
    (hperiod : ∀ j (r z : Fin (v.length + 1)),
      lo j ≤ r.val → z.val ≤ hi j → r.val + d = z.val → height a v hcop r = height a v hcop z)
    (ell : ℕ) : blockComplexity (a :: v) ell ≤ d + 4 * (q + 1) * d * ell := by
  have hc := actual_block_complexity_of_changes a v hcop hdpos hd ell
  have hh := periodic_height_changes_card_le hd lo hi (height a v hcop) hsupport hperiod
  calc
    _ ≤ d + (2 * (changes (predecessor v.length d) (height a v hcop)).card + 2 * d) * ell := hc
    _ ≤ d + (2 * ((2 * q + 1) * d) + 2 * d) * ell := by gcongr
    _ = _ := by ring

#print axioms image_card_le_initial_add_changes
#print axioms exponent_height_identity
#print axioms wrap_changes_card_le
#print axioms periodic_height_changes_card_le
#print axioms actual_block_complexity_of_changes
#print axioms actual_periodic_block_complexity

end CollatzConjecture.RankBlockComplexity

/- Deliverable 3: CycleProfileObstruction. All source proofs are included below. -/
namespace CollatzConjecture.CycleProfileObstruction

open BinaryAlphabet CycleBlockArithmetic RankBlockComplexity RankLift

theorem cycle_log_form_pos (w : List ℕ) (hd : 0 < cycleDenominator w) :
    0 < (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 := by
  have hp : (3 : ℝ) ^ w.length < (2 : ℝ) ^ w.sum := by
    exact_mod_cast (sub_pos.mp hd : (3 : ℤ) ^ w.length < (2 : ℤ) ^ w.sum)
  have hl := Real.log_lt_log (by positivity : (0 : ℝ) < 3 ^ w.length) hp
  rw [Real.log_pow, Real.log_pow] at hl
  linarith

theorem cycle_dyadic_gap_pos {k : ℕ} (w : List ℕ) (hlen : w.length = k + 1)
    (hd : 0 < cycleDenominator w) {ω : ℝ} (hw : 1 < ω) (hω : ω ^ (k + 1) = 2) :
    0 < ω ^ w.sum - 3 := by
  have hp : (3 : ℝ) ^ (k + 1) < (2 : ℝ) ^ w.sum := by
    rw [← hlen]
    exact_mod_cast (sub_pos.mp hd : (3 : ℤ) ^ w.length < (2 : ℤ) ^ w.sum)
  have he : (ω ^ w.sum) ^ (k + 1) = (2 : ℝ) ^ w.sum := by
    rw [← pow_mul, Nat.mul_comm w.sum (k + 1), pow_mul, hω]
  by_contra! hn
  have hb := pow_le_pow_left₀ (by positivity : 0 ≤ ω ^ w.sum) (by linarith : ω ^ w.sum ≤ 3) (k + 1)
  rw [he] at hb
  linarith

/-- The actual canonical rank heights yield the real recurrence of rational phases. -/
theorem actual_real_rank_recurrence (a : ℕ) (v : List ℕ)
    (hcop : Nat.Coprime (a :: v).sum (v.length + 1)) (hd : 0 < cycleDenominator (a :: v))
    (r : Fin (v.length + 1)) :
    (2 : ℝ) ^ wrap v.length (a :: v).sum r *
      ((2 : ℝ) ^ height a v hcop (predecessor v.length (a :: v).sum r) *
        (phaseRoot (a :: v) ((rankEquiv a v hcop).symm (predecessor v.length (a :: v).sum r)) : ℝ)) =
      3 * ((2 : ℝ) ^ height a v hcop r *
        (phaseRoot (a :: v) ((rankEquiv a v hcop).symm r) : ℝ)) + (2 : ℝ) ^ height a v hcop r := by
  have hexp := exponent_height_identity a v hcop r
  have he : wrap v.length (a :: v).sum r + height a v hcop (predecessor v.length (a :: v).sum r) =
      exponent a v hcop r + height a v hcop r := by omega
  have hedge := phaseRoot_edge (a :: v) hd ((rankEquiv a v hcop).symm r)
  have hedge' : (2 : ℝ) ^ exponent a v hcop r *
      (phaseRoot (a :: v) ((rankEquiv a v hcop).symm (predecessor v.length (a :: v).sum r)) : ℝ) =
      3 * (phaseRoot (a :: v) ((rankEquiv a v hcop).symm r) : ℝ) + 1 := by
    rw [inverse_predecessor]
    exact_mod_cast hedge
  rw [← mul_assoc, ← pow_add, he, pow_add]
  linear_combination (2 : ℝ) ^ height a v hcop r * hedge'

theorem actual_phaseMaximum_gap_bound (a : ℕ) (v : List ℕ)
    (hcop : Nat.Coprime (a :: v).sum (v.length + 1)) (hd : 0 < cycleDenominator (a :: v))
    (H : ℕ) (hH : ∀ r, height a v hcop r ≤ H)
    {ω : ℝ} (hw : 1 < ω) (hω : ω ^ (v.length + 1) = 2) :
    phaseMaximum (a :: v) ≤ 2 * (2 : ℝ) ^ H / (ω ^ (a :: v).sum - 3) := by
  let F : Fin (v.length + 1) → ℝ := fun r => 2 ^ height a v hcop r
  let x : Fin (v.length + 1) → ℝ := fun r => phaseRoot (a :: v) ((rankEquiv a v hcop).symm r)
  have hgap := cycle_dyadic_gap_pos (a :: v) rfl hd hw hω
  have hr : ∀ r, (2 : ℝ) ^ wrap v.length (a :: v).sum r *
      (F (predecessor v.length (a :: v).sum r) * x (predecessor v.length (a :: v).sum r)) =
      3 * (F r * x r) + F r := actual_real_rank_recurrence a v hcop hd
  have hb := RankMaximum.weighted_rank_bound (fun r => F r * x r) F (2 ^ H) (by positivity)
    hw hω (by linarith) hr (fun r => pow_le_pow_right₀ (by norm_num) (hH r))
  have hxpos : ∀ r, 0 ≤ x r := by
    intro r
    dsimp [x]
    exact_mod_cast (phaseRoot_pos (a :: v) hd ((rankEquiv a v hcop).symm r)).le
  have hxbound : ∀ r, x r ≤ 2 * (2 : ℝ) ^ H / (ω ^ (a :: v).sum - 3) := by
    intro r
    have hwF : 1 ≤ ω ^ r.val * F r := by
      have hpow := (RankMaximum.dyadic_weight_bounds hw hω r).1
      have hF : 1 ≤ F r := one_le_pow₀ (by norm_num)
      nlinarith
    have hh := mul_le_mul_of_nonneg_right hwF (hxpos r)
    nlinarith [hb r]
  apply phaseMaximum_le_of_phase_bound (a :: v) hd
  intro i
  simpa only [x, Equiv.symm_apply_apply] using hxbound (rankEquiv a v hcop i)

/-- All actual rational phases obey a polynomial bound times their height amplitude.
Only the named external logarithmic theorem is conditional. -/
theorem actual_phaseMaximum_bound (hrhin : PeriodicRank.RhinTwoLogBound)
    (a : ℕ) (v : List ℕ) (hcop : Nat.Coprime (a :: v).sum (v.length + 1))
    (hd : 0 < cycleDenominator (a :: v)) (H : ℕ) (hH : ∀ r, height a v hcop r ≤ H) :
    phaseMaximum (a :: v) ≤ 323 * (2 : ℝ) ^ H * ((v.length + 1 : ℕ) : ℝ) ^ 15 := by
  let n := v.length + 1
  let ω : ℝ := (2 : ℝ) ^ ((n : ℝ)⁻¹)
  have hw : 1 < ω := Real.one_lt_rpow (by norm_num) (by dsimp [n]; positivity)
  have hω : ω ^ n = 2 := Real.rpow_inv_natCast_pow (by norm_num) (by dsimp [n]; omega)
  have hgap := cycle_dyadic_gap_pos (a :: v) rfl hd hw hω
  have hm := actual_phaseMaximum_gap_bound a v hcop hd H hH hw hω
  have hlower := PeriodicRank.periodicLogLowerBound_of_rhin hrhin n (a :: v).sum (by dsimp [n]; omega)
    (cycle_log_form_pos (a :: v) hd)
  have hlog := RankDifferenceSupport.log_form_lt_scaled_gap (by dsimp [n]; omega : 0 < n)
    hw hω hgap
  have hn : (0 : ℝ) < n := by dsimp [n]; positivity
  have hg : 3 / (484 * (n : ℝ) ^ 15) < ω ^ (a :: v).sum - 3 := by
    have hh : 3 / (484 * (n : ℝ) ^ 14) < (n : ℝ) * (ω ^ (a :: v).sum - 3) := by
      have ht := mul_lt_mul_of_pos_left (lt_of_le_of_lt hlower hlog) (by norm_num : (0 : ℝ) < 3)
      convert ht using 1 <;> ring
    have hh' := mul_lt_mul_of_pos_right hh (inv_pos.mpr hn)
    convert hh' using 1 <;> field_simp
  calc
    _ ≤ 2 * (2 : ℝ) ^ H / (ω ^ (a :: v).sum - 3) := hm
    _ ≤ 2 * (2 : ℝ) ^ H / (3 / (484 * (n : ℝ) ^ 15)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hg.le
    _ = (968 / 3) * (2 : ℝ) ^ H * (n : ℝ) ^ 15 := by field_simp; ring
    _ ≤ 323 * (2 : ℝ) ^ H * (n : ℝ) ^ 15 := by
      nlinarith [mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) H) (pow_pos hn 15)]

noncomputable def blockCutoff (n H : ℕ) : ℕ :=
  ⌊(Real.log 323 + (H : ℝ) * Real.log 2 + 15 * Real.log n) / Real.log 3⌋₊ + 1

theorem phase_bound_lt_three_pow_cutoff {n H : ℕ} (hn : 0 < n) :
    323 * (2 : ℝ) ^ H * (n : ℝ) ^ 15 < (3 : ℝ) ^ blockCutoff n H := by
  have hb : (0 : ℝ) < 323 * (2 : ℝ) ^ H * (n : ℝ) ^ 15 := by positivity
  have hl := Nat.lt_floor_add_one
    ((Real.log 323 + (H : ℝ) * Real.log 2 + 15 * Real.log n) / Real.log 3)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hh : Real.log 323 + (H : ℝ) * Real.log 2 + 15 * Real.log n <
      (blockCutoff n H : ℝ) * Real.log 3 := by
    simpa [blockCutoff, Nat.cast_add, Nat.cast_one] using (div_lt_iff₀ hlog3).mp hl
  apply (Real.log_lt_log_iff hb (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simpa only [Real.log_pow, Nat.cast_ofNat] using hh

theorem blockCutoff_le {n H : ℕ} (hn : 0 < n) :
    (blockCutoff n H : ℝ) ≤ 1 +
      (Real.log 323 + (H : ℝ) * Real.log 2 + 15 * Real.log n) / Real.log 3 := by
  have hx : 0 ≤ (Real.log 323 + (H : ℝ) * Real.log 2 + 15 * Real.log n) / Real.log 3 := by
    apply div_nonneg _ (Real.log_nonneg (by norm_num))
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hln := Real.log_nonneg hn'
    have hl323 : 0 ≤ Real.log 323 := Real.log_nonneg (by norm_num)
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hh := Nat.floor_le hx
  dsimp [blockCutoff]
  push_cast
  linarith

theorem integral_blockComplexity_eq (hrhin : PeriodicRank.RhinTwoLogBound)
    (a : ℕ) (v : List ℕ) (hcop : Nat.Coprime (a :: v).sum (v.length + 1))
    (hpos : ∀ c ∈ a :: v, 0 < c) (hp : PrimitiveRotations (a :: v))
    (hden : 0 < cycleDenominator (a :: v)) (hint : (cycleRoot (a :: v)).den = 1)
    (H : ℕ) (hH : ∀ r, height a v hcop r ≤ H) :
    blockComplexity (a :: v) (blockCutoff (v.length + 1) H) = v.length + 1 := by
  have hm := actual_phaseMaximum_bound hrhin a v hcop hden H hH
  have hy : (maximumNumerator (a :: v) : ℝ) ≤
      323 * (2 : ℝ) ^ H * ((v.length + 1 : ℕ) : ℝ) ^ 15 := by
    rw [maximumNumerator_eq_den_mul_phaseMaximum, hint, Nat.cast_one, one_mul]
    exact hm
  have hbig : maximumNumerator (a :: v) < 3 ^ blockCutoff (v.length + 1) H := by
    exact_mod_cast lt_of_le_of_lt hy (phase_bound_lt_three_pow_cutoff (by omega : 0 < v.length + 1))
  have hinj := actual_block_injective (a :: v) hden hpos hp _ hbig
  unfold blockComplexity
  rw [Finset.card_image_of_injective _ hinj]
  simp

/-- Near-linear actual periodic-profile obstruction; q and height H may both grow. -/
theorem integral_periodic_barrier (hrhin : PeriodicRank.RhinTwoLogBound)
    (a : ℕ) (v : List ℕ) (hcop : Nat.Coprime (a :: v).sum (v.length + 1))
    (hpos : ∀ c ∈ a :: v, 0 < c) (hp : PrimitiveRotations (a :: v))
    (hden : 0 < cycleDenominator (a :: v)) (hint : (cycleRoot (a :: v)).den = 1)
    (H : ℕ) (hH : ∀ r, height a v hcop r ≤ H)
    {d q : ℕ} (hdpos : 0 < d) (hd : d < v.length + 1) (lo hi : Fin q → ℕ)
    (hsupport : ∀ r, height a v hcop r ≠ 0 → ∃ j, lo j ≤ r.val ∧ r.val ≤ hi j)
    (hperiod : ∀ j (r z : Fin (v.length + 1)),
      lo j ≤ r.val → z.val ≤ hi j → r.val + d = z.val → height a v hcop r = height a v hcop z) :
    v.length + 1 ≤ d + 4 * (q + 1) * d * blockCutoff (v.length + 1) H := by
  have he := integral_blockComplexity_eq hrhin a v hcop hpos hp hden hint H hH
  calc
    v.length + 1 = blockComplexity (a :: v) (blockCutoff (v.length + 1) H) := he.symm
    _ ≤ d + 4 * (q + 1) * d * blockCutoff (v.length + 1) H :=
      actual_periodic_block_complexity a v hcop hdpos hd lo hi hsupport hperiod _

theorem blockCutoff_le_log {n H : ℕ} (hn : 0 < n) (hH : (H : ℝ) ≤ Real.log n) :
    (blockCutoff n H : ℝ) ≤ 700 * (1 + Real.log n) := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hln : 0 ≤ Real.log n := Real.log_nonneg hn₁
  have hl2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hl323 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 323)
  have hl3 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3)
  have hl3pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hnum : Real.log 323 + (H : ℝ) * Real.log 2 + 15 * Real.log n ≤ 323 + 16 * Real.log n := by
    nlinarith [mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg H)]
  have hquot : (Real.log 323 + (H : ℝ) * Real.log 2 + 15 * Real.log n) / Real.log 3 ≤
      2 * (323 + 16 * Real.log n) := by
    apply (div_le_iff₀ hl3pos).mpr
    nlinarith [mul_le_mul_of_nonneg_left hl3 (show 0 ≤ 323 + 16 * Real.log n by positivity)]
  have hc := blockCutoff_le (H := H) hn
  linarith

theorem complexity_budget_impossible {n H d C : ℕ} (hn : 0 < n) (hC : 0 < C) (hdC : d ≤ C)
    (hHlog : (H : ℝ) ≤ Real.log n) (hlarge : 2801 < Real.log n)
    (hcost : (C : ℝ) * (1 + Real.log n) ^ 2 ≤ n) :
    ¬ n ≤ d + 4 * C * blockCutoff n H := by
  intro hb
  let L : ℝ := 1 + Real.log n
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  have hL : 2801 < L := by dsimp [L]; linarith
  have hdCr : (d : ℝ) ≤ C := by exact_mod_cast hdC
  have hnr : (n : ℝ) ≤ (d : ℝ) + 4 * (C : ℝ) * (blockCutoff n H : ℝ) := by exact_mod_cast hb
  have hc := blockCutoff_le_log hn hHlog
  change (blockCutoff n H : ℝ) ≤ 700 * L at hc
  have hscale := mul_le_mul_of_nonneg_left hc (show 0 ≤ 4 * (C : ℝ) by positivity)
  have hupper : (n : ℝ) ≤ 2801 * (C : ℝ) * L := by
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ L by linarith) hCr.le]
  change (C : ℝ) * L ^ 2 ≤ (n : ℝ) at hcost
  have hstrict := mul_lt_mul_of_pos_left hL (mul_pos hCr (show 0 < L by linarith))
  nlinarith

/-- An explicit nonempty near-linear parameter range, allowing both q and H to grow. -/
theorem near_linear_periodic_nonintegral (hrhin : PeriodicRank.RhinTwoLogBound)
    (a : ℕ) (v : List ℕ) (hcop : Nat.Coprime (a :: v).sum (v.length + 1))
    (hpos : ∀ c ∈ a :: v, 0 < c) (hp : PrimitiveRotations (a :: v))
    (hden : 0 < cycleDenominator (a :: v)) (H : ℕ)
    (hH : ∀ r, height a v hcop r ≤ H) (hHlog : (H : ℝ) ≤ Real.log (v.length + 1 : ℕ))
    (hlarge : 2801 < Real.log (v.length + 1 : ℕ))
    {d q : ℕ} (hdpos : 0 < d) (hd : d < v.length + 1) (lo hi : Fin q → ℕ)
    (hsupport : ∀ r, height a v hcop r ≠ 0 → ∃ j, lo j ≤ r.val ∧ r.val ≤ hi j)
    (hperiod : ∀ j (r z : Fin (v.length + 1)),
      lo j ≤ r.val → z.val ≤ hi j → r.val + d = z.val → height a v hcop r = height a v hcop z)
    (hcost : (((q + 1) * d : ℕ) : ℝ) * (1 + Real.log (v.length + 1 : ℕ)) ^ 2 ≤ (v.length + 1 : ℕ)) :
    (cycleRoot (a :: v)).den ≠ 1 := by
  intro hint
  have hb := integral_periodic_barrier hrhin a v hcop hpos hp hden hint H hH hdpos hd lo hi hsupport hperiod
  have hdC : d ≤ (q + 1) * d := by nlinarith
  apply complexity_budget_impossible (by omega : 0 < v.length + 1) (by positivity : 0 < (q + 1) * d)
    hdC hHlog hlarge hcost
  convert hb using 1; ring

#print axioms actual_real_rank_recurrence
#print axioms actual_phaseMaximum_gap_bound
#print axioms actual_phaseMaximum_bound
#print axioms integral_periodic_barrier
#print axioms near_linear_periodic_nonintegral

end CollatzConjecture.CycleProfileObstruction

/- Deliverable 4: SparseProfileObstruction. All source proofs are included below. -/
namespace CollatzConjecture.SparseProfileObstruction

open RankLift RankBlockComplexity CycleBlockArithmetic CycleProfileObstruction BinaryAlphabet

noncomputable def editSet {ι α : Type*} [Fintype ι] (f g : ι → α) : Finset ι := by
  classical
  exact Finset.univ.filter (fun r => f r ≠ g r)

theorem mem_editSet {ι α : Type*} [Fintype ι] (f g : ι → α) (r : ι) :
    r ∈ editSet f g ↔ f r ≠ g r := by classical exact by simp [editSet]

/-- Every actual edit creates at most two additional changes under any permutation. -/
theorem changes_card_le_base_add_edits {ι α : Type*} [Fintype ι]
    (τ : Equiv.Perm ι) (f g : ι → α) :
    (changes τ f).card ≤ (changes τ g).card + 2 * (editSet f g).card := by
  classical
  have hs : changes τ f ⊆ changes τ g ∪ (editSet f g ∪ (editSet f g).image τ.symm) := by
    intro r hr
    have hf := (mem_changes _ _ _).mp hr
    rw [Finset.mem_union, Finset.mem_union]
    by_cases hg : g (τ r) ≠ g r
    · exact Or.inl ((mem_changes _ _ _).mpr hg)
    · right
      by_cases he : f r ≠ g r
      · exact Or.inl ((mem_editSet _ _ _).mpr he)
      · right
        apply Finset.mem_image.mpr
        refine ⟨τ r, ?_, by simp⟩
        rw [mem_editSet]
        intro h
        exact hf (h.trans ((not_ne_iff.mp hg).trans (not_ne_iff.mp he).symm))
  have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have hu := Finset.card_union_le (editSet f g) ((editSet f g).image τ.symm)
  have hi := Finset.card_image_le (s := editSet f g) (f := τ.symm)
  omega

def defectCost (q d e : ℕ) : ℕ := (q + 1) * d + e

/-- Actual noisy rank heights inherit a precise block bound from the periodic base.
The changed ranks may be anywhere, including both seam endpoints. -/
theorem actual_noisy_block_complexity (a : ℕ) (v : List ℕ)
    (hcop : Nat.Coprime (a :: v).sum (v.length + 1)) {d q e : ℕ}
    (hdpos : 0 < d) (hd : d < v.length + 1)
    (base : Fin (v.length + 1) → ℕ) (lo hi : Fin q → ℕ)
    (hsupport : ∀ r, base r ≠ 0 → ∃ j, lo j ≤ r.val ∧ r.val ≤ hi j)
    (hperiod : ∀ j (r z : Fin (v.length + 1)),
      lo j ≤ r.val → z.val ≤ hi j → r.val + d = z.val → base r = base z)
    (hedits : (editSet (height a v hcop) base).card ≤ e) (ell : ℕ) :
    blockComplexity (a :: v) ell ≤ d + 4 * defectCost q d e * ell := by
  have hc := actual_block_complexity_of_changes a v hcop hdpos hd ell
  have hh := changes_card_le_base_add_edits (predecessor v.length d) (height a v hcop) base
  have hg := periodic_height_changes_card_le hd lo hi base hsupport hperiod
  have hb : (changes (predecessor v.length d) (height a v hcop)).card ≤ (2 * q + 1) * d + 2 * e := by omega
  calc
    _ ≤ d + (2 * (changes (predecessor v.length d) (height a v hcop)).card + 2 * d) * ell := hc
    _ ≤ d + (2 * ((2 * q + 1) * d + 2 * e) + 2 * d) * ell := by gcongr
    _ = _ := by unfold defectCost; ring

theorem integral_noisy_barrier (hrhin : PeriodicRank.RhinTwoLogBound)
    (a : ℕ) (v : List ℕ) (hcop : Nat.Coprime (a :: v).sum (v.length + 1))
    (hpos : ∀ c ∈ a :: v, 0 < c) (hp : PrimitiveRotations (a :: v))
    (hden : 0 < cycleDenominator (a :: v)) (hint : (cycleRoot (a :: v)).den = 1)
    (H : ℕ) (hH : ∀ r, height a v hcop r ≤ H)
    {d q e : ℕ} (hdpos : 0 < d) (hd : d < v.length + 1)
    (base : Fin (v.length + 1) → ℕ) (lo hi : Fin q → ℕ)
    (hsupport : ∀ r, base r ≠ 0 → ∃ j, lo j ≤ r.val ∧ r.val ≤ hi j)
    (hperiod : ∀ j (r z : Fin (v.length + 1)),
      lo j ≤ r.val → z.val ≤ hi j → r.val + d = z.val → base r = base z)
    (hedits : (editSet (height a v hcop) base).card ≤ e) :
    v.length + 1 ≤ d + 4 * defectCost q d e * blockCutoff (v.length + 1) H := by
  have he := integral_blockComplexity_eq hrhin a v hcop hpos hp hden hint H hH
  calc
    v.length + 1 = blockComplexity (a :: v) (blockCutoff (v.length + 1) H) := he.symm
    _ ≤ _ := actual_noisy_block_complexity a v hcop hdpos hd base lo hi hsupport hperiod hedits _

/-- A uniform nonintegrality theorem for sparse Hamming perturbations of periodic profiles.
There is no exact-periodicity assumption on the actual height profile. -/
theorem near_linear_noisy_nonintegral (hrhin : PeriodicRank.RhinTwoLogBound)
    (a : ℕ) (v : List ℕ) (hcop : Nat.Coprime (a :: v).sum (v.length + 1))
    (hpos : ∀ c ∈ a :: v, 0 < c) (hp : PrimitiveRotations (a :: v))
    (hden : 0 < cycleDenominator (a :: v)) (H : ℕ)
    (hH : ∀ r, height a v hcop r ≤ H) (hHlog : (H : ℝ) ≤ Real.log (v.length + 1 : ℕ))
    (hlarge : 2801 < Real.log (v.length + 1 : ℕ))
    {d q e : ℕ} (hdpos : 0 < d) (hd : d < v.length + 1)
    (base : Fin (v.length + 1) → ℕ) (lo hi : Fin q → ℕ)
    (hsupport : ∀ r, base r ≠ 0 → ∃ j, lo j ≤ r.val ∧ r.val ≤ hi j)
    (hperiod : ∀ j (r z : Fin (v.length + 1)),
      lo j ≤ r.val → z.val ≤ hi j → r.val + d = z.val → base r = base z)
    (hedits : (editSet (height a v hcop) base).card ≤ e)
    (hcost : (defectCost q d e : ℝ) * (1 + Real.log (v.length + 1 : ℕ)) ^ 2 ≤ (v.length + 1 : ℕ)) :
    (cycleRoot (a :: v)).den ≠ 1 := by
  intro hint
  have hb := integral_noisy_barrier hrhin a v hcop hpos hp hden hint H hH hdpos hd base lo hi
    hsupport hperiod hedits
  have hdC : d ≤ defectCost q d e := by unfold defectCost; nlinarith
  have hC : 0 < defectCost q d e := lt_of_lt_of_le hdpos hdC
  exact complexity_budget_impossible (by omega : 0 < v.length + 1) hC hdC hHlog hlarge hcost hb

#print axioms changes_card_le_base_add_edits
#print axioms actual_noisy_block_complexity
#print axioms integral_noisy_barrier
#print axioms near_linear_noisy_nonintegral

end CollatzConjecture.SparseProfileObstruction

/- Deliverable 5: ProfileDenominatorGrowth. All source proofs are included below. -/
namespace CollatzConjecture.ProfileDenominatorGrowth

open RankLift RankBlockComplexity CycleBlockArithmetic CycleProfileObstruction
open SparseProfileObstruction BinaryAlphabet Filter
open scoped Topology

theorem short_block_complexity_lt {n d C : ℕ} (_hC : 0 < C) (hdC : d ≤ C)
    (hperiod : 2 * C + 1 ≤ n) {p : ℕ → ℕ}
    (hp : ∀ ell, p ell ≤ d + 4 * C * ell) : p ((n - 1) / (8 * C)) < n := by
  have hh := Nat.mul_div_le (n - 1) (8 * C)
  have hc := hp ((n - 1) / (8 * C))
  nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ n)]

theorem short_block_length_lower {n C : ℕ} (hn : 0 < n) (hC : 0 < C) :
    (n : ℝ) / (8 * (C : ℝ)) - 1 ≤ (((n - 1) / (8 * C) : ℕ) : ℝ) := by
  have hm := Nat.mod_add_div (n - 1) (8 * C)
  have hr := Nat.mod_lt (n - 1) (by positivity : 0 < 8 * C)
  have hh : n ≤ 8 * C * ((n - 1) / (8 * C) + 1) := by
    nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hhr : (n : ℝ) ≤ (8 * (C : ℝ)) * ((((n - 1) / (8 * C) : ℕ) : ℝ) + 1) := by
    exact_mod_cast hh
  have ht : (n : ℝ) / (8 * (C : ℝ)) ≤ (((n - 1) / (8 * C) : ℕ) : ℝ) + 1 :=
    (div_le_iff₀ (show (0 : ℝ) < 8 * C by positivity)).mpr (by nlinarith [hhr])
  linarith

/-- The finite denominator estimate is unconditional when expressed with the actual gap. -/
theorem denominator_bound_from_actual_gap
    (a : ℕ) (v : List ℕ) (hcop : Nat.Coprime (a :: v).sum (v.length + 1))
    (hpos : ∀ c ∈ a :: v, 0 < c) (hp : PrimitiveRotations (a :: v))
    (hden : 0 < cycleDenominator (a :: v)) (H : ℕ) (hH : ∀ r, height a v hcop r ≤ H)
    {d q e : ℕ} (hdpos : 0 < d) (hd : d < v.length + 1)
    (base : Fin (v.length + 1) → ℕ) (lo hi : Fin q → ℕ)
    (hsupport : ∀ r, base r ≠ 0 → ∃ j, lo j ≤ r.val ∧ r.val ≤ hi j)
    (hperiodic : ∀ j (r z : Fin (v.length + 1)),
      lo j ≤ r.val → z.val ≤ hi j → r.val + d = z.val → base r = base z)
    (hedits : (editSet (height a v hcop) base).card ≤ e)
    (hsize : 2 * defectCost q d e + 1 ≤ v.length + 1) :
    let n := v.length + 1
    let C := defectCost q d e
    let ω : ℝ := (2 : ℝ) ^ ((n : ℝ)⁻¹)
    (3 : ℝ) ^ ((n - 1) / (8 * C)) * (ω ^ (a :: v).sum - 3) ≤
      (2 : ℝ) ^ (H + 1) * ((cycleRoot (a :: v)).den : ℝ) := by
  let n := v.length + 1
  let C := defectCost q d e
  let ell := (n - 1) / (8 * C)
  let ω : ℝ := (2 : ℝ) ^ ((n : ℝ)⁻¹)
  change (3 : ℝ) ^ ell * (ω ^ (a :: v).sum - 3) ≤ _
  have hdC : d ≤ C := by dsimp [C, defectCost]; nlinarith
  have hC : 0 < C := lt_of_lt_of_le hdpos hdC
  have hc := actual_noisy_block_complexity a v hcop hdpos hd base lo hi hsupport hperiodic hedits
  have hsmall : blockComplexity (a :: v) ell < (a :: v).length :=
    short_block_complexity_lt hC hdC hsize hc
  have hthree := low_complexity_denominator_bound (a :: v) hden hpos hp ell hsmall
  have hw : 1 < ω := Real.one_lt_rpow (by norm_num) (by dsimp [n]; positivity)
  have hω : ω ^ n = 2 := Real.rpow_inv_natCast_pow (by norm_num) (by dsimp [n]; omega)
  have hgap := cycle_dyadic_gap_pos (a :: v) rfl hden hw hω
  have hM := (le_div_iff₀ hgap).mp (actual_phaseMaximum_gap_bound a v hcop hden H hH hw hω)
  have hb : (0 : ℝ) ≤ (cycleRoot (a :: v)).den := by positivity
  calc
    _ ≤ (((cycleRoot (a :: v)).den : ℝ) * phaseMaximum (a :: v)) * (ω ^ (a :: v).sum - 3) :=
      mul_le_mul_of_nonneg_right hthree hgap.le
    _ = ((cycleRoot (a :: v)).den : ℝ) * (phaseMaximum (a :: v) * (ω ^ (a :: v).sum - 3)) := by ring
    _ ≤ ((cycleRoot (a :: v)).den : ℝ) * (2 * (2 : ℝ) ^ H) := mul_le_mul_of_nonneg_left hM hb
    _ = _ := by rw [pow_succ]; ring

/-- A fully actual reduced-denominator bound, retaining sparse defects and arbitrary heights. -/
theorem log_denominator_lower_bound (hrhin : PeriodicRank.RhinTwoLogBound)
    (a : ℕ) (v : List ℕ) (hcop : Nat.Coprime (a :: v).sum (v.length + 1))
    (hpos : ∀ c ∈ a :: v, 0 < c) (hp : PrimitiveRotations (a :: v))
    (hden : 0 < cycleDenominator (a :: v)) (H : ℕ) (hH : ∀ r, height a v hcop r ≤ H)
    {d q e : ℕ} (hdpos : 0 < d) (hd : d < v.length + 1)
    (base : Fin (v.length + 1) → ℕ) (lo hi : Fin q → ℕ)
    (hsupport : ∀ r, base r ≠ 0 → ∃ j, lo j ≤ r.val ∧ r.val ≤ hi j)
    (hperiodic : ∀ j (r z : Fin (v.length + 1)),
      lo j ≤ r.val → z.val ≤ hi j → r.val + d = z.val → base r = base z)
    (hedits : (editSet (height a v hcop) base).card ≤ e)
    (hsize : 2 * defectCost q d e + 1 ≤ v.length + 1) :
    Real.log ((cycleRoot (a :: v)).den : ℝ) ≥
      (Real.log 3 / 8) * ((v.length + 1 : ℕ) : ℝ) / (defectCost q d e : ℝ) -
        (H : ℝ) * Real.log 2 - 15 * Real.log (v.length + 1 : ℕ) - Real.log 969 := by
  let n := v.length + 1
  let C := defectCost q d e
  let ell := (n - 1) / (8 * C)
  have hdC : d ≤ C := by dsimp [C, defectCost]; nlinarith
  have hC : 0 < C := lt_of_lt_of_le hdpos hdC
  have hn : 0 < n := by dsimp [n]; omega
  have hcomp : ∀ j, blockComplexity (a :: v) j ≤ d + 4 * C * j :=
    actual_noisy_block_complexity a v hcop hdpos hd base lo hi hsupport hperiodic hedits
  have hsmall : blockComplexity (a :: v) ell < (a :: v).length :=
    short_block_complexity_lt hC hdC hsize hcomp
  have hthree := low_complexity_denominator_bound (a :: v) hden hpos hp ell hsmall
  have hM := actual_phaseMaximum_bound hrhin a v hcop hden H hH
  have hb : (0 : ℝ) < (cycleRoot (a :: v)).den := by exact_mod_cast Rat.den_pos _
  have htot : (3 : ℝ) ^ ell ≤
      323 * ((cycleRoot (a :: v)).den : ℝ) * (2 : ℝ) ^ H * (n : ℝ) ^ 15 := by
    have hh := mul_le_mul_of_nonneg_left hM hb.le
    nlinarith [hthree]
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 3 ^ ell) htot
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hb.ne'] at hlog
  simp only [Real.log_pow, Nat.cast_ofNat] at hlog
  have hell := short_block_length_lower hn hC
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hscale := mul_le_mul_of_nonneg_right hell hl3.le
  have h969 : Real.log 969 = Real.log 323 + Real.log 3 := by
    rw [show (969 : ℝ) = 323 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  change Real.log ((cycleRoot (a :: v)).den : ℝ) ≥
    (Real.log 3 / 8) * (n : ℝ) / (C : ℝ) - (H : ℝ) * Real.log 2 - 15 * Real.log n - Real.log 969
  rw [h969]
  have he : (Real.log 3 / 8) * (n : ℝ) / (C : ℝ) =
      ((n : ℝ) / (8 * (C : ℝ))) * Real.log 3 := by ring
  rw [he]
  dsimp [ell] at hlog
  linarith

/-- The exponential lower bound uses the reduced denominator, including all cancellations. -/
theorem denominator_exponential_bound (hrhin : PeriodicRank.RhinTwoLogBound)
    (a : ℕ) (v : List ℕ) (hcop : Nat.Coprime (a :: v).sum (v.length + 1))
    (hpos : ∀ c ∈ a :: v, 0 < c) (hp : PrimitiveRotations (a :: v))
    (hden : 0 < cycleDenominator (a :: v)) (H : ℕ) (hH : ∀ r, height a v hcop r ≤ H)
    {d q e : ℕ} (hdpos : 0 < d) (hd : d < v.length + 1)
    (base : Fin (v.length + 1) → ℕ) (lo hi : Fin q → ℕ)
    (hsupport : ∀ r, base r ≠ 0 → ∃ j, lo j ≤ r.val ∧ r.val ≤ hi j)
    (hperiodic : ∀ j (r z : Fin (v.length + 1)),
      lo j ≤ r.val → z.val ≤ hi j → r.val + d = z.val → base r = base z)
    (hedits : (editSet (height a v hcop) base).card ≤ e)
    (hsize : 2 * defectCost q d e + 1 ≤ v.length + 1) :
    Real.exp ((Real.log 3 / 8) * ((v.length + 1 : ℕ) : ℝ) / (defectCost q d e : ℝ) -
      (H : ℝ) * Real.log 2 - 15 * Real.log (v.length + 1 : ℕ) - Real.log 969) ≤
        ((cycleRoot (a :: v)).den : ℝ) := by
  have hh := log_denominator_lower_bound hrhin a v hcop hpos hp hden H hH hdpos hd base lo hi
    hsupport hperiodic hedits hsize
  have hb : (0 : ℝ) < (cycleRoot (a :: v)).den := by exact_mod_cast Rat.den_pos _
  simpa only [Real.exp_log hb] using Real.exp_le_exp.mpr hh

theorem exists_power_growth_cutoff {ε : ℝ} (hε : 0 < ε) (H P : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ n : ℕ, K ≤ n →
      3 < (n : ℝ) ^ ε ∧
      ((P : ℝ) + 15) * Real.log n + (H : ℝ) * Real.log 2 + Real.log 969 <
        (Real.log 3 / 8) * (n : ℝ) ^ ε := by
  let B : ℝ := (H : ℝ) * Real.log 2 + Real.log 969
  have hlog : Tendsto (fun x : ℝ => Real.log x / x ^ ε) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero
  have hconst : Tendsto (fun x : ℝ => B / x ^ ε) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hε)
  have hlim : Tendsto (fun x : ℝ => (((P : ℝ) + 15) * Real.log x + B) / x ^ ε)
      atTop (𝓝 0) := by
    have he : (fun x : ℝ => (((P : ℝ) + 15) * Real.log x + B) / x ^ ε) =
        (fun x : ℝ => ((P : ℝ) + 15) * (Real.log x / x ^ ε) + B / x ^ ε) := by
      funext x
      ring
    rw [he]
    simpa using (hlog.const_mul ((P : ℝ) + 15)).add hconst
  have he₁ : ∀ᶠ x : ℝ in atTop, 3 < x ^ ε :=
    (tendsto_rpow_atTop hε).eventually (eventually_gt_atTop 3)
  have he₂ : ∀ᶠ x : ℝ in atTop,
      (((P : ℝ) + 15) * Real.log x + B) / x ^ ε < Real.log 3 / 8 :=
    hlim.eventually (gt_mem_nhds (by have := Real.log_pos (by norm_num : (1 : ℝ) < 3); positivity))
  obtain ⟨A, hA⟩ := eventually_atTop.mp (he₁.and he₂)
  obtain ⟨K, hK⟩ := exists_nat_ge (max A 1)
  refine ⟨K, by have hh := le_trans (le_max_right A 1) hK; exact_mod_cast hh, ?_⟩
  intro n hn
  have hn₁ : (1 : ℝ) ≤ n := le_trans (le_trans (le_max_right A 1) hK) (by exact_mod_cast hn)
  obtain ⟨hpow, hm⟩ := hA n (le_trans (le_trans (le_max_left A 1) hK) (by exact_mod_cast hn))
  refine ⟨hpow, ?_⟩
  have hx : 0 < (n : ℝ) ^ ε := Real.rpow_pos_of_pos (by linarith) _
  have hh := (div_lt_iff₀ hx).mp hm
  dsimp [B] at hh
  linarith

/-- Superpolynomial denominator growth for the actual sparse-defect family.
The cutoff depends only on ε, the fixed height bound H, and the desired power P. -/
theorem eventually_superpolynomial_denominators (hrhin : PeriodicRank.RhinTwoLogBound)
    {ε : ℝ} (hε : 0 < ε) (H P : ℕ) :
    ∃ K : ℕ, ∀ (a : ℕ) (v : List ℕ) (hcop : Nat.Coprime (a :: v).sum (v.length + 1)),
      K ≤ v.length + 1 → (∀ c ∈ a :: v, 0 < c) → PrimitiveRotations (a :: v) →
      0 < cycleDenominator (a :: v) → (∀ r, height a v hcop r ≤ H) →
      ∀ {d q e : ℕ}, 0 < d → d < v.length + 1 →
      ∀ (base : Fin (v.length + 1) → ℕ) (lo hi : Fin q → ℕ),
      (∀ r, base r ≠ 0 → ∃ j, lo j ≤ r.val ∧ r.val ≤ hi j) →
      (∀ j (r z : Fin (v.length + 1)),
        lo j ≤ r.val → z.val ≤ hi j → r.val + d = z.val → base r = base z) →
      (editSet (height a v hcop) base).card ≤ e →
      (defectCost q d e : ℝ) ≤ ((v.length + 1 : ℕ) : ℝ) ^ (1 - ε) →
      (((v.length + 1 : ℕ) : ℝ) ^ P) < ((cycleRoot (a :: v)).den : ℝ) := by
  obtain ⟨K, hK₁, hK⟩ := exists_power_growth_cutoff hε H P
  refine ⟨K, ?_⟩
  intro a v hcop hn hpos hp hden hH d q e hdpos hd base lo hi hsupport hperiodic hedits hcost
  let n := v.length + 1
  let C := defectCost q d e
  have hnpos : 0 < n := by dsimp [n]; omega
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hdC : d ≤ C := by dsimp [C, defectCost]; nlinarith
  have hC : 0 < C := lt_of_lt_of_le hdpos hdC
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  obtain ⟨hpow, hmargin⟩ := hK n hn
  have hprod : (C : ℝ) * (n : ℝ) ^ ε ≤ n := by
    have hh := mul_le_mul_of_nonneg_right hcost (Real.rpow_nonneg hnreal.le ε)
    have he : (n : ℝ) ^ (1 - ε) * (n : ℝ) ^ ε = n := by
      rw [← Real.rpow_add hnreal]
      simp
    rwa [he] at hh
  have hsize : 2 * C + 1 ≤ n := by
    have hh := mul_lt_mul_of_pos_left hpow hCr
    have hsmall : (2 * C : ℕ) < n := by exact_mod_cast (show 2 * (C : ℝ) < n by nlinarith)
    omega
  have hratio : (n : ℝ) ^ ε ≤ (n : ℝ) / (C : ℝ) := by
    apply (le_div_iff₀ hCr).mpr
    nlinarith
  have hb := log_denominator_lower_bound hrhin a v hcop hpos hp hden H hH hdpos hd base lo hi
    hsupport hperiodic hedits hsize
  have hl3 : 0 < Real.log 3 / 8 := by have := Real.log_pos (by norm_num : (1 : ℝ) < 3); positivity
  have hscaled := mul_le_mul_of_nonneg_left hratio hl3.le
  have hlog : (P : ℝ) * Real.log n < Real.log ((cycleRoot (a :: v)).den : ℝ) := by
    change Real.log ((cycleRoot (a :: v)).den : ℝ) ≥
      (Real.log 3 / 8) * (n : ℝ) / (C : ℝ) - (H : ℝ) * Real.log 2 - 15 * Real.log n - Real.log 969 at hb
    rw [mul_div_assoc] at hb
    linarith [hmargin, hscaled]
  apply (Real.log_lt_log_iff (pow_pos hnreal P) (by exact_mod_cast Rat.den_pos _)).mp
  simpa only [Real.log_pow] using hlog

#print axioms log_denominator_lower_bound
#print axioms denominator_bound_from_actual_gap
#print axioms denominator_exponential_bound
#print axioms exists_power_growth_cutoff
#print axioms eventually_superpolynomial_denominators

end CollatzConjecture.ProfileDenominatorGrowth
