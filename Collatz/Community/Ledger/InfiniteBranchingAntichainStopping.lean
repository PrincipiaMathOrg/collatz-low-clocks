import Mathlib

/-! [lean-i] Infinite-branching antichain stopping limit
(lean-5644df2fdbd0, aea4 TwoThetaStopping follow-up; named consumer
thinking-k a068 Below / noDivergentOrbit tail packaging).

Abstract word tree: nodes are `List ℕ`, root `[]`, children of `u` are
`u ++ [k]` for all `k : ℕ` (possibly infinitely many).  Weights
`w ≥ 0` satisfy, for every node, summability of the child weights and
`∑' k, w (u ++ [k]) ≤ w u`.  Then every antichain `S` (no element a
prefix of another) below `u` has summable weights with
`∑' v : S, w v ≤ w u`, proved via finite subsets (induction on the
depth bound, partitioning by the first step below `u`) plus the
nonnegative finite-subset bound for `tsum`.

Scope: abstract stopping algebra only.  Word-tree factor
identification, delta, Below, and any Collatz configuration claim are
NOT established here; they remain explicit consumer-side hypotheses. -/

namespace InfiniteBranchingAntichainStopping

variable {w : List ℕ → ℝ}

abbrev NonnegW (w : List ℕ → ℝ) : Prop := ∀ u, 0 ≤ w u
abbrev ChildBound (w : List ℕ → ℝ) : Prop :=
  ∀ u, Summable (fun k => w (u ++ [k])) ∧ ∑' k, w (u ++ [k]) ≤ w u

/-- A single child weighs no more than its parent. -/
theorem child_le (hw : NonnegW w) (hchild : ChildBound w) (u : List ℕ) (k : ℕ) : w (u ++ [k]) ≤ w u :=
  le_trans ((hchild u).1.le_tsum k (fun _j _ => hw _)) (hchild u).2

/-- Weights decrease along any root-to-node path. -/
theorem le_of_prefix (hw : NonnegW w) (hchild : ChildBound w) {u v : List ℕ} (h : u <+: v) : w v ≤ w u := by
  obtain ⟨s, rfl⟩ := h
  induction s generalizing u with
  | nil => simp
  | cons k t ih =>
    have h1 : w (u ++ k :: t) ≤ w (u ++ [k]) := by
      have h2 := ih (u := u ++ [k])
      simpa only [List.append_assoc, List.singleton_append] using h2
    exact le_trans h1 (child_le hw hchild u k)

/-- Finite antichain bound, by induction on a depth bound `d`:
partition by the first step below `u` and apply the induction
hypothesis inside each child subtree. -/
theorem finite_antichain_sum_le_aux (hw : NonnegW w) (hchild : ChildBound w) : ∀ (d : ℕ) (u : List ℕ)
    (F : Finset (List ℕ)),
    (∀ v ∈ F, u <+: v) →
    (∀ v ∈ F, v.length ≤ u.length + d) →
    (∀ v ∈ F, ∀ x ∈ F, v ≠ x → ¬ v <+: x) →
    ∑ v ∈ F, w v ≤ w u := by
  intro d
  induction d with
  | zero =>
    intro u F hdesc hlen _hanti
    have hsub : F ⊆ {u} := by
      intro v hv
      have hpre := hdesc v hv
      have hle : v.length ≤ u.length := by
        have := hlen v hv
        simpa using this
      have hge : u.length ≤ v.length := hpre.length_le
      have hvu : v = u :=
        (List.IsPrefix.eq_of_length hpre (le_antisymm hge hle)).symm
      simp [hvu]
    calc ∑ v ∈ F, w v ≤ ∑ v ∈ ({u} : Finset (List ℕ)), w v :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun v _ _ => hw v)
      _ = w u := by simp
  | succ d ih =>
    intro u F hdesc hlen hanti
    by_cases hu : u ∈ F
    · have hsub : F ⊆ {u} := by
        intro v hv
        simp only [Finset.mem_singleton]
        by_contra hvne
        exact hanti u hu v hv (fun h => hvne h.symm) (hdesc v hv)
      calc ∑ v ∈ F, w v ≤ ∑ v ∈ ({u} : Finset (List ℕ)), w v :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun v _ _ => hw v)
        _ = w u := by simp
    · -- First step below `u` taken by a node of `F`.
      set key : List ℕ → ℕ := fun v => (v.drop u.length).head! with hkey
      have hdecomp : ∀ v ∈ F, ∃ t, v = u ++ key v :: t := by
        intro v hv
        obtain ⟨s, hs⟩ := hdesc v hv
        have hvne : v ≠ u := fun h => hu (h ▸ hv)
        have hsne : s ≠ [] := by
          rintro rfl
          simp at hs
          exact hvne hs.symm
        obtain ⟨k, t, rfl⟩ := List.exists_cons_of_ne_nil hsne
        have hdrop : v.drop u.length = k :: t := by
          rw [← hs]
          simp
        refine ⟨t, ?_⟩
        have hkv : key v = k := by simp [hkey, hdrop]
        rw [hkv, ← hs]
      have hfiber : ∀ k ∈ F.image key,
          ∑ v ∈ F.filter (fun v => key v = k), w v ≤ w (u ++ [k]) := by
        intro k _hk
        apply ih (u ++ [k]) (F.filter (fun v => key v = k))
        · intro v hv
          have hvF : v ∈ F := (Finset.mem_filter.mp hv).1
          have hvk : key v = k := (Finset.mem_filter.mp hv).2
          obtain ⟨t, ht⟩ := hdecomp v hvF
          refine ⟨t, ?_⟩
          rw [ht, hvk]
          simp [List.append_assoc]
        · intro v hv
          have hvF : v ∈ F := (Finset.mem_filter.mp hv).1
          have := hlen v hvF
          simp only [List.length_append, List.length_singleton]
          omega
        · intro v hv x hx hvx
          exact hanti v (Finset.mem_filter.mp hv).1 x
            (Finset.mem_filter.mp hx).1 hvx
      calc ∑ v ∈ F, w v
          = ∑ k ∈ F.image key,
              ∑ v ∈ F.filter (fun v => key v = k), w v := by
            rw [Finset.sum_fiberwise_of_maps_to
              (fun v hv => Finset.mem_image_of_mem key hv)]
        _ ≤ ∑ k ∈ F.image key, w (u ++ [k]) :=
            Finset.sum_le_sum hfiber
        _ ≤ ∑' k, w (u ++ [k]) := by
            first
              | exact sum_le_tsum (F.image key) (fun k _ => hw _) (hchild u).1
              | exact (hchild u).1.sum_le_tsum (F.image key) (fun k _ => hw _)
              | exact Summable.sum_le_tsum (F.image key) (fun k _ => hw _) (hchild u).1
              | exact Finset.sum_le_tsum (F.image key) (fun k _ => hw _) (hchild u).1
              | exact sum_le_tsum (F.image key)
        _ ≤ w u := (hchild u).2

/-- Finite antichain bound with no explicit depth bound. -/
theorem finite_antichain_sum_le (hw : NonnegW w) (hchild : ChildBound w) (u : List ℕ) (F : Finset (List ℕ))
    (hdesc : ∀ v ∈ F, u <+: v)
    (hanti : ∀ v ∈ F, ∀ x ∈ F, v ≠ x → ¬ v <+: x) :
    ∑ v ∈ F, w v ≤ w u := by
  apply finite_antichain_sum_le_aux hw hchild
    (∑ v ∈ F, v.length) u F hdesc _ hanti
  intro v hv
  have hle : v.length ≤ ∑ x ∈ F, x.length :=
    Finset.single_le_sum (fun x _ => Nat.zero_le _) hv
  omega

/-- Main limit step: an arbitrary (possibly infinite) antichain below
`u` has summable weights bounded by `w u`. -/
theorem antichain_tsum_le (hw : NonnegW w) (hchild : ChildBound w) (u : List ℕ) (S : Set (List ℕ))
    (hdesc : ∀ v ∈ S, u <+: v)
    (hanti : ∀ v ∈ S, ∀ x ∈ S, v ≠ x → ¬ v <+: x) :
    Summable (fun v : S => w v) ∧ ∑' v : S, w v ≤ w u := by
  have hfin : ∀ t : Finset S, ∑ v ∈ t, w v ≤ w u := by
    intro t
    have h := finite_antichain_sum_le hw hchild u
      (t.image Subtype.val) (by
        intro v hv
        obtain ⟨⟨v, hvS⟩, _, rfl⟩ := Finset.mem_image.mp hv
        exact hdesc v hvS) (by
        intro v hv x hx hvx
        obtain ⟨⟨v, hvS⟩, _, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨⟨x, hxS⟩, _, rfl⟩ := Finset.mem_image.mp hx
        exact hanti v hvS x hxS hvx)
    rwa [Finset.sum_image
      (fun a _ b _ hab => Subtype.ext hab)] at h
  have hsumm : Summable (fun v : S => w v) :=
    summable_of_sum_le (fun v => hw v) hfin
  refine ⟨hsumm, ?_⟩
  exact Real.tsum_le_of_sum_le (fun v => hw v) hfin

/-- Root version: every antichain has summable weights `≤ w []`. -/
theorem antichain_tsum_le_root (hw : NonnegW w) (hchild : ChildBound w) (S : Set (List ℕ))
    (hanti : ∀ v ∈ S, ∀ x ∈ S, v ≠ x → ¬ v <+: x) :
    Summable (fun v : S => w v) ∧ ∑' v : S, w v ≤ w [] :=
  antichain_tsum_le hw hchild [] S (fun v _ => ⟨v, by simp⟩) hanti

/-- Level frontier: all words of length `n` form an antichain, so
their weights are summable with total `≤ w []`. -/
theorem level_tsum_le (hw : NonnegW w) (hchild : ChildBound w) (n : ℕ) :
    Summable (fun v : {v : List ℕ // v.length = n} => w v) ∧
      ∑' v : {v : List ℕ // v.length = n}, w v ≤ w [] := by
  have h := antichain_tsum_le_root hw hchild {v | v.length = n} (by
    intro v hv x hx hvx hpre
    simp only [Set.mem_ofPred_eq] at hv hx
    exact hvx (List.IsPrefix.eq_of_length hpre (by rw [hv, hx])))
  exact h

end InfiniteBranchingAntichainStopping
