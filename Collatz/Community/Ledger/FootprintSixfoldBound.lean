import Collatz.Community.Ledger.CollatzArbitraryDepthFootprint
import Collatz.Community.Ledger.FootprintArithmetic
import Collatz.Community.Ledger.FootprintGrowthBudgets

/-! Finite-cutoff bounds for the actual height-three footprint. -/

namespace CollatzConjecture.FootprintSixfoldBound

open CollatzArbitraryDepthFootprint (IsH4ToH3Gate IsH4ToH4Gate InFootH4Step InFootH3)
open CollatzSingleHeightReduction (h4Grade)
open FootprintArithmetic (atMost mem_atMost scaled_card_atMost_image_le)
open FootprintGrowthBudgets
open Row224HeightThreeAboveFourCerts (IsH3ToH3Gate IsH3ToH4Gate allH3Nodes)
open ThreeHeightSixGateCertificates (Form Gate value)
open private H4Node H4Node.seed H4Node.gates H4Node.source allH4Nodes h4_covers from
  Collatz.Community.Ledger.CollatzSingleHeightReduction
open private validGate validHeightFour from Collatz.Community.Ledger.FootprintGrowthBudgets

set_option maxRecDepth 80000
set_option maxHeartbeats 10000000

private def CountBound (A : ℕ) (S : Set ℕ) : Prop :=
  ∀ X, A * (atMost S X).card ≤ X

private theorem card_mono {S T : Set ℕ} (h : S ⊆ T) (X : ℕ) :
    (atMost S X).card ≤ (atMost T X).card :=
  Finset.card_le_card fun _ hx => mem_atMost.mpr ⟨(mem_atMost.mp hx).1, h (mem_atMost.mp hx).2⟩

private theorem count_mono {A : ℕ} {S T : Set ℕ} (h : S ⊆ T)
    (hT : CountBound A T) : CountBound A S :=
  fun X => (Nat.mul_le_mul_left A (card_mono h X)).trans (hT X)

private theorem list_union_bound {ι : Type*} (entries : List ι) (S : ι → Set ℕ)
    (budget : ι → ℕ) {A X : ℕ}
    (h : ∀ i ∈ entries, A * (atMost (S i) X).card ≤ budget i * X) :
    A * (atMost {x | ∃ i ∈ entries, x ∈ S i} X).card ≤ (entries.map budget).sum * X := by
  classical
  induction entries with
  | nil => simp [atMost]
  | cons head tail ih =>
    have sub :
        atMost {x | ∃ i ∈ head :: tail, x ∈ S i} X ⊆
          atMost (S head) X ∪ atMost {x | ∃ i ∈ tail, x ∈ S i} X := by
      intro x hx
      obtain ⟨hX, i, hi, hS⟩ := mem_atMost.mp hx
      rcases List.mem_cons.mp hi with rfl | hi
      · exact Finset.mem_union.mpr (Or.inl (mem_atMost.mpr ⟨hX, hS⟩))
      · exact Finset.mem_union.mpr (Or.inr (mem_atMost.mpr ⟨hX, i, hi, hS⟩))
    calc
      _ ≤ A * ((atMost (S head) X).card + (atMost {x | ∃ i ∈ tail, x ∈ S i} X).card) :=
        Nat.mul_le_mul_left A ((Finset.card_le_card sub).trans (Finset.card_union_le _ _))
      _ ≤ budget head * X + (tail.map budget).sum * X := by
        rw [Nat.mul_add]
        exact Nat.add_le_add (h head List.mem_cons_self) (ih fun i hi => h i (List.mem_cons_of_mem _ hi))
      _ = _ := by simp [Nat.add_mul]

private def gateImage (S : Set ℕ) (source donor : Form) : Set ℕ :=
  {c | ∃ u, value source u ∈ S ∧ c = value donor u}

private theorem growth_mul_le (source donor : Form) (u : ℕ) :
    growth source donor * value source u ≤ value donor u := by
  have hc : growth source donor * source.constant ≤ donor.constant :=
    (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)).trans (Nat.div_mul_le_self _ _)
  have hs : growth source donor * source.slope ≤ donor.slope :=
    (Nat.mul_le_mul_right _ (Nat.min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
  calc
    _ = growth source donor * source.constant + (growth source donor * source.slope) * u := by
      change growth source donor * (source.constant + source.slope * u) = _
      rw [Nat.mul_add, Nat.mul_assoc]
    _ ≤ donor.constant + donor.slope * u := Nat.add_le_add hc (Nat.mul_le_mul_right u hs)

private theorem gate_count {A : ℕ} {S : Set ℕ} (hS : CountBound A S)
    {source donor : Form} (hsrc : 0 < source.slope) (hg : 0 < growth source donor) :
    CountBound (A * growth source donor) (gateImage S source donor) := by
  let T : Set ℕ := {x | ∃ u, value source u ∈ S ∧ x = value source u}
  let f : ℕ → ℕ := fun b => value donor ((b - source.constant) / source.slope)
  have hf (u : ℕ) : f (value source u) = value donor u := by
    change value donor (((source.constant + source.slope * u) - source.constant) / source.slope) =
      value donor u
    rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left u hsrc]
  have hT : CountBound A T := count_mono (by rintro _ ⟨u, hu, rfl⟩; exact hu) hS
  have hsub : gateImage S source donor ⊆ f '' T := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨value source u, ⟨u, hu, rfl⟩, hf u⟩
  apply count_mono hsub
  intro X
  apply scaled_card_atMost_image_le hg _ hT
  rintro _ ⟨u, _, rfl⟩
  rw [hf]
  exact growth_mul_le source donor u

private theorem le_mul_ceil (B : ℕ) {k : ℕ} (hk : 0 < k) :
    B ≤ k * ((B + k - 1) / k) := by
  have hmod : (B + k - 1) % k < k := Nat.mod_lt _ hk
  have hdiv := Nat.div_add_mod (B + k - 1) k
  omega

private inductive Tail4 : ℕ → ℕ → Prop
  | last {b c} : IsH4ToH3Gate b c → Tail4 b c
  | next {b t c} : IsH4ToH4Gate b t → Tail4 t c → Tail4 b c

private def terminal (S : Set ℕ) : Set ℕ :=
  {c | ∃ b ∈ S, Tail4 b c}

private def seed4 (b : ℕ) : ℕ := b / 1152 % 36

private def atSeed (r : ℕ) (S : Set ℕ) : Set ℕ :=
  {b ∈ S | seed4 b = r}

private def routed (S : Set ℕ) (source donor : Form) : Set ℕ :=
  if heightThree donor then gateImage S source donor else terminal (gateImage S source donor)

private theorem target_mem {g : Form} (h : heightFour g = true) (u : ℕ) :
    seed4 (value g u) ∈ targetSeeds g := by
  have hdiv : g.slope % 1152 = 0 :=
    (of_decide_eq_true h : g.constant % 1152 = 1108 ∧ g.slope % 1152 = 0).2
  have hs : g.slope = g.slope / 1152 * 1152 := by
    have aux := Nat.div_add_mod g.slope 1152
    rw [hdiv, Nat.add_zero, Nat.mul_comm] at aux
    exact aux.symm
  unfold targetSeeds
  apply List.mem_eraseDups.mpr
  refine List.mem_map.mpr ⟨u % 36, List.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
  change (g.constant / 1152 + g.slope / 1152 * (u % 36)) % 36 =
    ((g.constant + g.slope * u) / 1152) % 36
  have quot : (g.constant + g.slope * u) / 1152 = g.constant / 1152 + g.slope / 1152 * u := by
    calc
      _ = (g.constant + (g.slope / 1152 * u) * 1152) / 1152 := by
        conv_lhs => rw [hs]
        rw [Nat.mul_right_comm]
      _ = _ := Nat.add_mul_div_right _ _ (by decide)
  rw [quot]
  rw [Nat.add_mod _ (g.slope / 1152 * (u % 36)), Nat.mul_mod_mod, ← Nat.add_mod]

private theorem routed_count {A X : ℕ} {S : Set ℕ} (hS : CountBound A S)
    {source donor : Form} (hsrc : 0 < source.slope) (hg : 0 < growth source donor)
    (isHeight : heightThree donor = true ∨ heightFour donor = true)
    (hterminal : heightThree donor ≠ true → ∀ r ∈ targetSeeds donor, ∀ T : Set ℕ, (∀ b ∈ T, seed4 b = r) →
      CountBound (A * growth source donor) T →
      (A * growth source donor) * scale * (atMost (terminal T) X).card ≤
        heightFourBudgets.getD r 0 * X) :
    A * scale * (atMost (routed S source donor) X).card ≤ gateBudget source donor * X := by
  let k := growth source donor
  let T := gateImage S source donor
  have hT : CountBound (A * k) T := gate_count hS hsrc hg
  by_cases h3 : heightThree donor = true
  · have ceil : scale ≤ k * gateBudget source donor := by
      change scale ≤ k * (((if heightThree donor then scale else
        ((targetSeeds donor).map fun r => heightFourBudgets.getD r 0).sum) + k - 1) / k)
      rw [ite_eq_left h3]
      exact le_mul_ceil scale hg
    rw [routed, ite_eq_left h3]
    calc
      _ ≤ A * (k * gateBudget source donor) * (atMost T X).card :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left A ceil)
      _ = gateBudget source donor * ((A * k) * (atMost T X).card) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (hT X)
  · have h4 := isHeight.resolve_left h3
    let total := ((targetSeeds donor).map fun r => heightFourBudgets.getD r 0).sum
    have ceil : total ≤ k * gateBudget source donor := by
      change total ≤ k * (((if heightThree donor then scale else total) + k - 1) / k)
      rw [ite_eq_right h3]
      exact le_mul_ceil total hg
    have sub : terminal T ⊆ {c | ∃ r ∈ targetSeeds donor, c ∈ terminal (atSeed r T)} := by
      rintro _ ⟨b, ⟨u, hu, rfl⟩, hop⟩
      exact ⟨seed4 (value donor u), target_mem h4 u, _, ⟨⟨u, hu, rfl⟩, rfl⟩, hop⟩
    have hs : (A * k) * scale * (atMost (terminal T) X).card ≤ total * X := by
      refine (Nat.mul_le_mul_left _ (card_mono sub X)).trans (list_union_bound _ _ _ ?_)
      intro r hr
      exact hterminal h3 r hr _ (fun _ hb => hb.2) (count_mono (fun _ hb => hb.1) hT)
    rw [routed, ite_eq_right h3]
    refine Nat.le_of_mul_le_mul_left ?_ hg
    calc
      k * (A * scale * (atMost (terminal T) X).card)
          = (A * k) * scale * (atMost (terminal T) X).card := by ac_rfl
      _ ≤ total * X := hs
      _ ≤ (k * gateBudget source donor) * X := Nat.mul_le_mul_right X ceil
      _ = _ := Nat.mul_assoc ..

private theorem h4_seed_checks :
    (allH4Nodes.map H4Node.seed).Nodup ∧
      allH4Nodes.all (fun n => decide (H4Node.seed n < 36)) = true := by
  decide +kernel

private theorem h4_exists {r : ℕ} (hr : r < 36) :
    ∃ n ∈ allH4Nodes, H4Node.seed n = r := by
  obtain ⟨n, hn, hs⟩ := List.any_eq_true.mp (List.all_eq_true.mp h4_covers r (List.mem_range.mpr hr))
  exact ⟨n, hn, of_decide_eq_true hs⟩

private theorem seed_source {n : H4Node} (hn : n ∈ allH4Nodes) (u : ℕ) :
    seed4 (value (H4Node.source n) u) = H4Node.seed n := by
  have hr := of_decide_eq_true (List.all_eq_true.mp h4_seed_checks.2 n hn)
  change (1108 + 1152 * H4Node.seed n + 41472 * u) / 1152 % 36 = H4Node.seed n
  omega

private theorem h4_not_h3 {g : Form} (h4 : heightFour g = true) :
    heightThree g ≠ true := by
  intro h3
  have c4 := (of_decide_eq_true h4 : g.constant % 1152 = 1108 ∧ g.slope % 1152 = 0).1
  have c3 := (of_decide_eq_true h3 : g.constant % 576 = 244 ∧ g.slope % 576 = 0).1
  omega

private theorem target_lt {g : Form} {r : ℕ} (hr : r ∈ targetSeeds g) : r < 36 := by
  unfold targetSeeds at hr
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hr)
  exact Nat.mod_lt _ (by decide)

private theorem h4_route_subset {n : H4Node} (hn : n ∈ allH4Nodes)
    {S : Set ℕ} (hseed : ∀ b ∈ S, seed4 b = H4Node.seed n) :
    terminal S ⊆ {c | ∃ g ∈ H4Node.gates n, c ∈ routed S (H4Node.source n) g.form} := by
  intro c hc
  obtain ⟨b, hb, hwalk⟩ := hc
  cases hwalk with
  | last h =>
    obtain ⟨m, hm, g, hG, u, rfl, rfl, hconst, hslope⟩ := h
    have hEq := List.inj_on_of_nodup_map h4_seed_checks.1 hm hn
      ((seed_source hm u).symm.trans (hseed _ hb))
    subst m
    have hclass : heightThree g.form = true := decide_eq_true ⟨hconst, hslope⟩
    exact ⟨g, hG, by rw [routed, ite_eq_left hclass]; exact ⟨u, hb, rfl⟩⟩
  | next h htail =>
    obtain ⟨m, hm, g, hG, u, rfl, rfl, hconst, hslope⟩ := h
    have hEq := List.inj_on_of_nodup_map h4_seed_checks.1 hm hn
      ((seed_source hm u).symm.trans (hseed _ hb))
    subst m
    have hclass : heightFour g.form = true := decide_eq_true ⟨hconst, hslope⟩
    have hnot := h4_not_h3 hclass
    exact ⟨g, hG, by rw [routed, ite_eq_right hnot]; exact ⟨_, ⟨u, hb, rfl⟩, htail⟩⟩

private theorem terminal_bound {r A X : ℕ} (hr : r < 36) {S : Set ℕ}
    (hseed : ∀ b ∈ S, seed4 b = r) (hS : CountBound A S) :
    A * scale * (atMost (terminal S) X).card ≤ heightFourBudgets.getD r 0 * X := by
  suffices aux : ∀ k r, h4Grade r = k → r < 36 →
      ∀ (A X : ℕ) (S : Set ℕ), (∀ b ∈ S, seed4 b = r) → CountBound A S →
        A * scale * (atMost (terminal S) X).card ≤ heightFourBudgets.getD r 0 * X by
    exact aux _ r rfl hr A X S hseed hS
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro r hgrade hr A X S hseed hS
    obtain ⟨n, hn, hnr⟩ := h4_exists hr
    have hbook := List.all_eq_true.mp height_four_budgets_checked n hn
    unfold validHeightFour at hbook
    dsimp only at hbook
    obtain ⟨hbook, hsum⟩ := Bool.and_eq_true_iff.mp hbook
    have hbudget :
        ((H4Node.gates n).map (fun g => gateBudget (H4Node.source n) g.form)).sum =
          heightFourBudgets.getD r 0 := by
      rw [← hnr]
      have check := of_decide_eq_true hsum
      rw [List.map_map] at check
      exact check
    have sub := h4_route_subset hn (fun b hb => (hseed b hb).trans hnr.symm)
    refine (Nat.mul_le_mul_left _ (card_mono sub X)).trans ?_
    rw [← hbudget]
    apply list_union_bound
    intro g hg
    obtain ⟨valid, desc⟩ := Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp hbook g.form (List.mem_map.mpr ⟨g, hg, rfl⟩))
    obtain ⟨grow, height⟩ := Bool.and_eq_true_iff.mp valid
    apply routed_count hS (by change 0 < 41472; decide) (of_decide_eq_true grow) (Bool.or_eq_true_iff.mp height)
    intro hnot r' hr' T hTseed hT
    have dec : h4Grade r' < k := by
      rw [← hgrade, ← hnr]
      exact of_decide_eq_true (List.all_eq_true.mp ((Bool.or_eq_true_iff.mp desc).resolve_left hnot) r' hr')
    exact ih _ dec r' rfl (target_lt hr') _ _ T hTseed hT

private theorem h4_origin {S : Set ℕ} {b : ℕ} (hb : InFootH4Step (· ∈ S) b) :
    ∃ x ∈ S, ∃ y, IsH3ToH4Gate x y ∧ ∀ c, Tail4 b c → Tail4 y c := by
  induction hb with
  | fromH3 hx hg => exact ⟨_, hx, _, hg, fun _ h => h⟩
  | fromH4 _ hg ih =>
    obtain ⟨x, hx, y, hy, hwalk⟩ := ih
    exact ⟨x, hx, y, hy, fun c h => hwalk c (.next hg h)⟩

private def nextFoot (S : Set ℕ) : Set ℕ :=
  {c | (∃ b ∈ S, IsH3ToH3Gate b c) ∨
       (∃ b, InFootH4Step (· ∈ S) b ∧ IsH4ToH3Gate b c)}

private theorem next_subset (S : Set ℕ) :
    nextFoot S ⊆ {c | ∃ n ∈ allH3Nodes, ∃ g ∈ n.gates, c ∈ routed S n.source g.form} := by
  intro c hc
  rcases hc with ⟨_, hb, ⟨n, hn, g, hg, u, rfl, rfl, hconst, hslope⟩⟩ |
    ⟨b, hb, hlast⟩
  · have h3 : heightThree g.form = true := decide_eq_true ⟨hconst, hslope⟩
    exact ⟨n, hn, g, hg, by rw [routed, ite_eq_left h3]; exact ⟨u, hb, rfl⟩⟩
  · obtain ⟨_, hx, _, ⟨n, hn, g, hg, u, rfl, rfl, hconst, hslope⟩, htail⟩ :=
      h4_origin hb
    have h4 : heightFour g.form = true := decide_eq_true ⟨hconst, hslope⟩
    have hnot := h4_not_h3 h4
    exact ⟨n, hn, g, hg, by
      rw [routed, ite_eq_right hnot]
      exact ⟨_, ⟨u, hx, rfl⟩, htail c (.last hlast)⟩⟩

private theorem next_count {A : ℕ} {S : Set ℕ} (hS : CountBound A S) :
    CountBound (6 * A) (nextFoot S) := by
  intro X
  let images (n : Row224HeightThreeAboveFourCerts.H3Node) : Set ℕ :=
    {c | ∃ g ∈ n.gates, c ∈ routed S n.source g.form}
  let budgets (n : Row224HeightThreeAboveFourCerts.H3Node) :=
    (n.gates.map fun g => gateBudget n.source g.form).sum
  have perNode : ∀ n ∈ allH3Nodes, A * scale * (atMost (images n) X).card ≤ budgets n * X := by
    intro n hn
    exact list_union_bound (A := A * scale) (X := X) n.gates
      (fun g => routed S n.source g.form) (fun g => gateBudget n.source g.form) (by
        intro g hg
        have checks := List.all_eq_true.mp height_three_growth_checked n hn
        have ⟨grow, height⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checks g hg)
        apply routed_count hS (by change 0 < 20736; decide) (of_decide_eq_true grow)
          (Bool.or_eq_true_iff.mp height)
        intro _ _ hr T hTseed hT
        exact terminal_bound (target_lt hr) hTseed hT)
  have unionBound := list_union_bound (A := A * scale) (X := X) allH3Nodes images budgets perNode
  have hsum : A * scale * (atMost (nextFoot S) X).card ≤ heightThreeBudget * X := by
    exact (Nat.mul_le_mul_left _ (card_mono (next_subset S) X)).trans unionBound
  have hpos : 0 < scale := by decide
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc
    scale * ((6 * A) * (atMost (nextFoot S) X).card)
        = 6 * (A * scale * (atMost (nextFoot S) X).card) := by ac_rfl
    _ ≤ 6 * (heightThreeBudget * X) := Nat.mul_le_mul_left _ hsum
    _ = (6 * heightThreeBudget) * X := (Nat.mul_assoc ..).symm
    _ ≤ scale * X := Nat.mul_le_mul_right _ six_mul_height_three_budget_le

private theorem base_count : CountBound 244 {b | InFootH3 0 b} := by
  intro X
  have hcard : (atMost {b | InFootH3 0 b} X).card ≤ (Finset.range (X / 244)).card := by
    apply Finset.card_le_card_of_injOn (fun b => b / 576)
    · intro b hb
      obtain ⟨hX, hr⟩ := mem_atMost.mp hb
      change b % 576 = 244 at hr
      have hm : (b / 576 + 1) * 244 ≤ X := by omega
      have hlt := (Nat.le_div_iff_mul_le (by decide : 0 < 244)).mpr hm
      exact Finset.mem_range.mpr hlt
    · intro a ha b hb heq
      have ha' := (mem_atMost.mp ha).2
      have hb' := (mem_atMost.mp hb).2
      change a % 576 = 244 at ha'
      change b % 576 = 244 at hb'
      change a / 576 = b / 576 at heq
      omega
  rw [Finset.card_range] at hcard
  exact (Nat.mul_le_mul_left 244 hcard).trans (Nat.mul_div_le X 244)

/-- Every inclusive physical cutoff has sixfold decay per depth of the donor footprint. -/
theorem foot_card_sixfold (D X : ℕ) :
    244 * 6 ^ D * (atMost {b | InFootH3 D b} X).card ≤ X := by
  suffices h : ∀ D, CountBound (244 * 6 ^ D) {b | InFootH3 D b} by exact h D X
  intro d
  induction d with
  | zero => simpa using base_count
  | succ d ih =>
    have hs : CountBound (6 * (244 * 6 ^ d)) {b | InFootH3 (d + 1) b} := next_count ih
    have hfactor : 244 * 6 ^ (d + 1) = 6 * (244 * 6 ^ d) := by rw [pow_succ]; ac_rfl
    rw [hfactor]
    exact hs

open scoped Classical in
/-- The same bound in the exclusive convention of `CollatzArbitraryDepthFootprint.foot_card_bound`. -/
theorem foot_card_sixfold_range (D M : ℕ) :
    244 * 6 ^ D * ((Finset.range M).filter (InFootH3 D)).card ≤ M := by
  by_cases hM : M = 0
  · simp [hM]
  · have hsub : (Finset.range M).filter (InFootH3 D) ⊆ atMost {b | InFootH3 D b} (M - 1) := by
      intro b hb
      obtain ⟨hbM, hbD⟩ := Finset.mem_filter.mp hb
      exact mem_atMost.mpr ⟨by have := Finset.mem_range.mp hbM; omega, hbD⟩
    calc
      _ ≤ 244 * 6 ^ D * (atMost {b | InFootH3 D b} (M - 1)).card :=
        Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
      _ ≤ M - 1 := foot_card_sixfold D _
      _ ≤ M := Nat.sub_le _ _

#print axioms foot_card_sixfold
#print axioms foot_card_sixfold_range

end CollatzConjecture.FootprintSixfoldBound
