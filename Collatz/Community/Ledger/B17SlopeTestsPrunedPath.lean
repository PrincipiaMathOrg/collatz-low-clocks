import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsWordPath

/-!
# B17 slope tests: pruned word paths

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and the traversal definitions in n-7ec91daf1c (backward tree
depth `≤ 10`, children `x = ((u << (f+1)) - 1) / 3`,
`y = (v << (f+1)) / 3`, `f ≤ 20`, parity of `f` forced by
`u % 3`, non-root node visited only if `393218 * x ≤ 4 * B`
and `393218 * y ≤ 4 * N`).

This adds the intermediate-node prune to the word-path layer
of `B17SlopeTestsWordPath`: a `PrunedWordPath` is a chain of
`ChildStep`s in which every non-root node satisfies both
cleared prune inequalities.  Word paths compose by appending
words (`wordExp` is additive), endpoints are determined by
the starting pair and the word, and a nonempty pruned path
ends at a pruned node.  The abstract candidate is exactly a
pruned word path of length `≤ 1` from the root pair whose
endpoint node ratio is `< 4` and representative ratio is
`< 3.902`: length `0` is the root, length `1` with `f = 0`
is the depth-one child, and length `1` with `f ≥ 1` forces
slope `< 3` and root representative ratio at most the
child's, so the root itself is the candidate.  Certificate
through `J` is restated in pruned-path form for both arms.

Remaining open: identification with the full pruned traversal
(visit order, depth-`≤ 10` word validity as a traversal
statement, the `c1 ≤ 3` identification) and the full
concrete certificate iff.
-/

namespace B17SlopeTests

/-- A pruned backward word path: a chain of `ChildStep`s
labelled by the list of `f` values, in which every non-root
node satisfies both cleared prune inequalities. -/
inductive PrunedWordPath (r S : ℕ) :
    ℕ → ℕ → List ℕ → ℕ → ℕ → Prop where
  | nil (u v : ℕ) : PrunedWordPath r S u v [] u v
  | cons {u v x y f : ℕ} {fs : List ℕ} {X Y : ℕ}
      (h : ChildStep u v x y f)
      (hprune : 393218 * x ≤ 4 * baseB r ∧
        393218 * y ≤ 4 * widthN S)
      (rest : PrunedWordPath r S x y fs X Y) :
      PrunedWordPath r S u v (f :: fs) X Y

/-- A pruned word path is a word path. -/
theorem prunedWordPath_wordPath {r S u v : ℕ}
    {fs : List ℕ} {X Y : ℕ}
    (h : PrunedWordPath r S u v fs X Y) :
    WordPath u v fs X Y := by
  refine PrunedWordPath.rec
    (motive := fun u v fs X Y _ => WordPath u v fs X Y)
    ?_ ?_ h
  · intro u v
    exact WordPath.nil u v
  · intro u v x y f fs X Y hstep _ _ ih
    exact WordPath.cons hstep ih

/-- Total exponent is additive under appending words. -/
theorem wordExp_append (fs gs : List ℕ) :
    wordExp (fs ++ gs) = wordExp fs + wordExp gs := by
  simp [wordExp, List.map_append, List.sum_append]

/-- Word paths compose by appending words. -/
theorem wordPath_append {u v : ℕ} {fs : List ℕ}
    {X Y : ℕ} (h : WordPath u v fs X Y)
    {gs : List ℕ} {X' Y' : ℕ}
    (h' : WordPath X Y gs X' Y') :
    WordPath u v (fs ++ gs) X' Y' := by
  refine WordPath.rec
    (motive := fun u v fs X Y _ =>
      ∀ (gs : List ℕ) (X' Y' : ℕ),
        WordPath X Y gs X' Y' →
        WordPath u v (fs ++ gs) X' Y') ?_ ?_ h gs X' Y' h'
  · intro u v gs X' Y' h'
    simpa using h'
  · intro u v x y f fs X Y hstep _ ih gs X' Y' h'
    exact WordPath.cons hstep (ih gs X' Y' h')

/-- Pruned word paths compose by appending words. -/
theorem prunedWordPath_append {r S u v : ℕ}
    {fs : List ℕ} {X Y : ℕ}
    (h : PrunedWordPath r S u v fs X Y)
    {gs : List ℕ} {X' Y' : ℕ}
    (h' : PrunedWordPath r S X Y gs X' Y') :
    PrunedWordPath r S u v (fs ++ gs) X' Y' := by
  refine PrunedWordPath.rec
    (motive := fun u v fs X Y _ =>
      ∀ (gs : List ℕ) (X' Y' : ℕ),
        PrunedWordPath r S X Y gs X' Y' →
        PrunedWordPath r S u v (fs ++ gs) X' Y')
    ?_ ?_ h gs X' Y' h'
  · intro u v gs X' Y' h'
    simpa using h'
  · intro u v x y f fs X Y hstep hprune _ ih gs X' Y' h'
    exact PrunedWordPath.cons hstep hprune (ih gs X' Y' h')

/-- A child step's endpoint is determined by the starting
pair and `f`. -/
theorem childStep_endpoint_unique {u v x y x' y' f : ℕ}
    (h : ChildStep u v x y f)
    (h' : ChildStep u v x' y' f) :
    x = x' ∧ y = y' := by
  obtain ⟨-, -, hx, hy⟩ := h
  obtain ⟨-, -, hx', hy'⟩ := h'
  constructor <;> omega

/-- A word path's endpoint is determined by the starting
pair and the word. -/
theorem wordPath_endpoint_unique {u v : ℕ}
    {fs : List ℕ} {X Y X' Y' : ℕ}
    (h : WordPath u v fs X Y)
    (h' : WordPath u v fs X' Y') :
    X = X' ∧ Y = Y' := by
  refine WordPath.rec
    (motive := fun u v fs X Y _ =>
      ∀ X' Y', WordPath u v fs X' Y' → X = X' ∧ Y = Y')
    ?_ ?_ h X' Y' h'
  · intro u v X' Y' h'
    cases h'
    exact ⟨rfl, rfl⟩
  · intro u v x y f fs X Y hstep _ ih X' Y' h'
    cases h' with
    | cons hstep' rest' =>
        obtain ⟨rfl, rfl⟩ :=
          childStep_endpoint_unique hstep hstep'
        exact ih X' Y' rest'

/-- A nonempty pruned word path ends at a pruned node. -/
theorem prunedWordPath_endpoint_prune {r S u v : ℕ}
    {fs : List ℕ} {X Y : ℕ}
    (h : PrunedWordPath r S u v fs X Y)
    (hne : fs ≠ []) :
    393218 * X ≤ 4 * baseB r ∧
      393218 * Y ≤ 4 * widthN S := by
  refine PrunedWordPath.rec
    (motive := fun u v fs X Y _ => fs ≠ [] →
      393218 * X ≤ 4 * baseB r ∧
        393218 * Y ≤ 4 * widthN S) ?_ ?_ h hne
  · intro u v hne
    exact absurd rfl hne
  · intro u v x y f fs X Y _ hprune rest ih _
    cases fs with
    | nil =>
        cases rest
        exact hprune
    | cons g gs =>
        exact ih (by simp)

/-- The abstract candidate is a pruned word path of length
`≤ 1` from the root pair with endpoint node ratio `< 4`
and representative ratio `< 3.902`. -/
theorem candidate_exists_prunedWordPath {e a r S j : ℕ}
    (h : Candidate e a r S j) :
    ∃ fs u v, fs.length ≤ 1 ∧
      PrunedWordPath r S (fwd a j) (pairWidth e a S j)
        fs u v ∧
      NodeRatio r S u v < 4 ∧
      NodeRep r u < 3902 / 1000 := by
  obtain ⟨u, v, d, -, hvisit, hratio, hrep⟩ :=
    candidate_iff_exists_visitNode.mp h
  rcases hvisit with ⟨rfl, rfl, rfl⟩ | hvisit
  · exact ⟨[], fwd a j, pairWidth e a S j, by norm_num,
      PrunedWordPath.nil _ _, hratio, hrep⟩
  · obtain ⟨rfl, hrest⟩ := hvisit
    exact ⟨[0], u, v, by norm_num,
      PrunedWordPath.cons
        (childStep_of_visitNode_one (Or.inr ⟨rfl, hrest⟩))
        (prune_of_nodeRatio_lt hratio)
        (PrunedWordPath.nil u v), hratio, hrep⟩

/-- Conversely, a pruned word path of length `≤ 1` from the
root pair with endpoint node ratio `< 4` and representative
ratio `< 3.902` gives the abstract candidate: length `0` is
the root, `f = 0` is the depth-one child, and `f ≥ 1`
forces slope `< 3` with root representative ratio at most
the child's, so the root is the candidate. -/
theorem candidate_of_prunedWordPath_length_le_one
    {e a r S j : ℕ} (ha : 0 < a) (hjS : j ≤ 11 + S)
    {fs : List ℕ} {u v : ℕ}
    (h : PrunedWordPath r S (fwd a j) (pairWidth e a S j)
      fs u v)
    (hlen : fs.length ≤ 1)
    (hratio : NodeRatio r S u v < 4)
    (hrep : NodeRep r u < 3902 / 1000) :
    Candidate e a r S j := by
  have hwidth : (393218 * v : ℚ) / widthN S < 4 := by
    unfold NodeRatio at hratio
    exact lt_of_le_of_lt (le_max_right _ _) hratio
  rcases fs with _ | ⟨f, fs⟩
  · cases h
    left
    refine ⟨?_, hwidth⟩
    unfold repRatio
    unfold NodeRep at hrep
    exact hrep
  · rcases fs with _ | ⟨g, gs⟩
    · cases h with
      | cons hstep _ rest =>
          cases rest
          obtain ⟨-, hpar, hx, hy⟩ := hstep
          by_cases hf : f = 0
          · subst hf
            right
            have hres : fwd a j % 3 = 2 := by
              rcases hpar with ⟨hres, -⟩ | ⟨-, hodd⟩
              · exact hres
              · obtain ⟨k, hk⟩ := hodd
                omega
            have hx2 : 3 * u + 1 = 2 * fwd a j := by
              simpa using hx
            have huodd : Odd u := by
              rcases Nat.even_or_odd u with he | ho
              · obtain ⟨k, hk⟩ := he
                omega
              · exact ho
            have hv : v = childWidth e a S j := by
              have h3 := three_mul_childWidth e a S j
              have hy2 : 3 * v = 2 * pairWidth e a S j := by
                simpa using hy
              omega
            exact ⟨hres, u, huodd, hx2, hrep, by
              rwa [hv] at hwidth⟩
          · left
            have hf1 : 1 ≤ f := Nat.one_le_iff_ne_zero.mpr hf
            have hpowN : 4 ≤ 2 ^ (f + 1) := by
              calc (4 : ℕ) = 2 ^ 2 := by norm_num
                _ ≤ 2 ^ (f + 1) :=
                  Nat.pow_le_pow_right (by norm_num) (by omega)
            have hpow : (4 : ℚ) ≤ 2 ^ (f + 1) := by
              exact_mod_cast hpowN
            rw [childStep_width_ratio hjS hy] at hwidth
            have hslope3 : slope (expOf e a j) j < 3 := by
              nlinarith [hwidth, hpow, slope_pos (expOf e a j) j]
            have hle : fwd a j ≤ u := by
              have h4 : 4 * fwd a j ≤
                  2 ^ (f + 1) * fwd a j :=
                Nat.mul_le_mul_right _ hpowN
              have hpos := fwd_pos ha j
              omega
            refine ⟨?_, ?_⟩
            · unfold repRatio
              unfold NodeRep at hrep
              apply lt_of_le_of_lt _ hrep
              have hnum : (393218 * fwd a j : ℚ) ≤
                  393218 * u := by
                exact_mod_cast
                  Nat.mul_le_mul_left 393218 hle
              calc (393218 * fwd a j : ℚ) / baseB r
                  = (393218 * fwd a j : ℚ) *
                      (baseB r : ℚ)⁻¹ := by ring
                _ ≤ (393218 * u : ℚ) * (baseB r : ℚ)⁻¹ :=
                    mul_le_mul_of_nonneg_right hnum
                      (by positivity)
                _ = (393218 * u : ℚ) / baseB r := by ring
            · rw [width_ratio_root hjS]
              linarith [hslope3]

    · simp only [List.length_cons] at hlen
      omega

/-- The abstract candidate iff a pruned word path of length
`≤ 1` from the root pair has endpoint node ratio `< 4` and
representative ratio `< 3.902`. -/
theorem candidate_iff_exists_prunedWordPath
    {e a r S j : ℕ} (ha : 0 < a) (hjS : j ≤ 11 + S) :
    Candidate e a r S j ↔
      ∃ fs u v, fs.length ≤ 1 ∧
        PrunedWordPath r S (fwd a j) (pairWidth e a S j)
          fs u v ∧
        NodeRatio r S u v < 4 ∧
        NodeRep r u < 3902 / 1000 := by
  constructor
  · exact candidate_exists_prunedWordPath
  · rintro ⟨fs, u, v, hlen, hpath, hratio, hrep⟩
    exact candidate_of_prunedWordPath_length_le_one
      ha hjS hpath hlen hratio hrep

/-- Certificate through `J` in pruned-path form, under the
arm hypotheses. -/
theorem certThrough_iff_exists_prunedWordPath
    {e a r S J : ℕ}
    (he : e = 5 ∨ e = 7) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) (hr : 230 ≤ r) (ha : 0 < a)
    (h0 : 1 ≤ repQ (baseB r) e a 0 ∧
      repQ (baseB r) e a 0 ≤ 1 + 2 / 1000000000) :
    CertThrough (expOf e a) (fwd a) J ↔
      ∃ j ≤ J, ∃ fs u v, fs.length ≤ 1 ∧
        PrunedWordPath r S (fwd a j) (pairWidth e a S j)
          fs u v ∧
        NodeRatio r S u v < 4 ∧
        NodeRep r u < 3902 / 1000 := by
  rw [certThrough_iff_exists_candidate he hJ hJS hr ha h0]
  constructor
  · rintro ⟨j, hjJ, hj⟩
    exact ⟨j, hjJ,
      (candidate_iff_exists_prunedWordPath ha
        (le_trans hjJ hJS)).mp hj⟩
  · rintro ⟨j, hjJ, hj⟩
    exact ⟨j, hjJ,
      (candidate_iff_exists_prunedWordPath ha
        (le_trans hjJ hJS)).mpr hj⟩

/-- Arm 1 certificate in pruned-path form. -/
theorem certThrough_iff_exists_prunedWordPath_arm1
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) :
    CertThrough (expOf 5 (arm1Start r))
        (fwd (arm1Start r)) J ↔
      ∃ j ≤ J, ∃ fs u v, fs.length ≤ 1 ∧
        PrunedWordPath r S (fwd (arm1Start r) j)
          (pairWidth 5 (arm1Start r) S j) fs u v ∧
        NodeRatio r S u v < 4 ∧
        NodeRep r u < 3902 / 1000 :=
  certThrough_iff_exists_prunedWordPath (Or.inl rfl) hJ hJS hr
    (by unfold arm1Start; omega) (repQ_zero_arm1 hr)

/-- Arm 2 certificate in pruned-path form. -/
theorem certThrough_iff_exists_prunedWordPath_arm2
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) :
    CertThrough (expOf 7 (arm2Start r))
        (fwd (arm2Start r)) J ↔
      ∃ j ≤ J, ∃ fs u v, fs.length ≤ 1 ∧
        PrunedWordPath r S (fwd (arm2Start r) j)
          (pairWidth 7 (arm2Start r) S j) fs u v ∧
        NodeRatio r S u v < 4 ∧
        NodeRep r u < 3902 / 1000 :=
  certThrough_iff_exists_prunedWordPath (Or.inr rfl) hJ hJS hr
    (by unfold arm2Start arm1Start; omega)
    (repQ_zero_arm2 hr)

end B17SlopeTests

#print axioms B17SlopeTests.prunedWordPath_wordPath
#print axioms B17SlopeTests.wordExp_append
#print axioms B17SlopeTests.wordPath_append
#print axioms B17SlopeTests.prunedWordPath_append
#print axioms B17SlopeTests.childStep_endpoint_unique
#print axioms B17SlopeTests.wordPath_endpoint_unique
#print axioms B17SlopeTests.prunedWordPath_endpoint_prune
#print axioms B17SlopeTests.candidate_exists_prunedWordPath
#print axioms B17SlopeTests.candidate_of_prunedWordPath_length_le_one
#print axioms B17SlopeTests.candidate_iff_exists_prunedWordPath
#print axioms B17SlopeTests.certThrough_iff_exists_prunedWordPath
#print axioms B17SlopeTests.certThrough_iff_exists_prunedWordPath_arm1
#print axioms B17SlopeTests.certThrough_iff_exists_prunedWordPath_arm2
