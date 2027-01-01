import Collatz.Community.Ledger.PredWeightAntichain
import Collatz.Community.Ledger.PredWeightUniformDecay

/-!
# Uniform decay ⇔ no unbounded orbit and no mass-retaining backward ray

A Lean proof of @tcejvan19's equivalence n-3247ba5f55 (audited in n-27fc9c0939), for the
liminf predecessor weight `predWeight` and

* `UniformDecay`: `∀ ε > 0, ∃ Y, ∀ z ≥ Y, z % 3 ≠ 0 → predWeight z < ε`;
* `MassRetainingRay`: some `c > 0` and injective `a : ℕ → ℕ` with
  `collatzStep (a (k+1)) = a k` and `c ≤ predWeight (a k)` for all `k`.

`uniformDecay_iff : UniformDecay ↔ NoDivergentOrbit ∧ ¬MassRetainingRay`.

The paper proof uses Dilworth, de Bruijn–Erdős and Ramsey. In the Collatz functional graph
this proof replaces them by two finite steps.

1. Without divergence every heavy point (`predWeight ≥ ε`) reaches a cycle. Points on
   different cycles are incomparable, so the antichain bound
   (`PredWeightAntichain.card_le_of_predWeight_ge`) leaves only finitely many cycle points
   reached from the heavy set (`reachedCycles_finite`).
2. Some reached cycle point therefore has infinitely many heavy predecessors. One of its
   finitely many off-cycle children inherits infinitely many of them
   (`exists_offCycle_infinite`). From there a König-type choice of a child with infinitely
   many heavy predecessors builds the ray (`raySeq`). The ray is injective because its start
   is not periodic.

This is a reformulation. Whether `UniformDecay` holds, and whether a mass-retaining ray
exists, are both open. It proves neither `noDivergentOrbit` nor `noNontrivialCycle`.
-/

namespace CollatzConjecture
namespace PredWeightRay

open PredWeightLiminf PredWeightAntichain PredWeightUniformDecay

/-- A backward ray of distinct points that keeps a fixed amount of predecessor weight. -/
def MassRetainingRay : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ a : ℕ → ℕ, Function.Injective a ∧
    (∀ k, collatzStep (a (k + 1)) = a k) ∧ ∀ k, c ≤ predWeight (a k)

/-! ### Reachability and periodic points -/

theorem reaches_refl (a : ℕ) : reachesTarget a a := ⟨0, rfl⟩

theorem reaches_trans {a b c : ℕ} (hab : reachesTarget b a) (hbc : reachesTarget c b) :
    reachesTarget c a := by
  obtain ⟨i, hi⟩ := hab
  obtain ⟨j, hj⟩ := hbc
  exact ⟨j + i, by rw [Function.iterate_add_apply, hi, hj]⟩

theorem predWeight_le_of_reaches {a b : ℕ} (h : reachesTarget b a) :
    predWeight a ≤ predWeight b := by
  obtain ⟨i, rfl⟩ := h
  exact predWeight_le_iterate a i

/-- `q` lies on a cycle of `collatzStep`. -/
def IsCyc (q : ℕ) : Prop :=
  ∃ p, 0 < p ∧ Function.IsPeriodicPt collatzStep p q

/-- The forward orbit of `a`, as a set. -/
def fwd (a : ℕ) : Set ℕ := {b | reachesTarget b a}

theorem fwd_finite {q : ℕ} (hq : IsCyc q) : (fwd q).Finite := by
  obtain ⟨p, hp, hper⟩ := hq
  refine ((Set.finite_lt_nat p).image (fun i => collatzStep^[i] q)).subset ?_
  rintro b ⟨m, rfl⟩
  exact ⟨m % p, Nat.mod_lt m hp, hper.iterate_mod_apply m⟩

/-- Whatever a periodic point reaches, reaches it back. -/
theorem reaches_back {q a : ℕ} (hq : IsCyc q) (h : reachesTarget a q) :
    reachesTarget q a := by
  obtain ⟨p, hp, hper⟩ := hq
  obtain ⟨m, rfl⟩ := h
  refine ⟨p * m - m, ?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left m hp)]
  exact hper.mul_const m

theorem isCyc_of_eq {z i j : ℕ} (h : i < j) (heq : collatzStep^[i] z = collatzStep^[j] z) :
    IsCyc (collatzStep^[i] z) := by
  refine ⟨j - i, by omega, ?_⟩
  show collatzStep^[j - i] (collatzStep^[i] z) = collatzStep^[i] z
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]
  exact heq.symm

/-- A bounded orbit reaches a periodic point (pigeonhole). -/
theorem exists_cyc_of_bounded {z B : ℕ} (hB : ∀ m, collatzStep^[m] z ≤ B) :
    ∃ q, IsCyc q ∧ reachesTarget q z := by
  obtain ⟨i, -, j, -, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (B + 2)) (t := Finset.range (B + 1))
    (f := fun m => collatzStep^[m] z) (by simp)
    (fun m _ => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (hB m))))
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact ⟨_, isCyc_of_eq h heq, i, rfl⟩
  · exact ⟨_, isCyc_of_eq h heq.symm, j, rfl⟩

/-! ### Heavy predecessors and the König step -/

/-- The heavy predecessors of `x`: points of weight at least `ε` that reach `x`. -/
def D (ε : ℝ) (x : ℕ) : Set ℕ := {y | ε ≤ predWeight y ∧ reachesTarget x y}

theorem le_predWeight_of_nonempty {ε : ℝ} {x : ℕ} (h : (D ε x).Nonempty) :
    ε ≤ predWeight x := by
  obtain ⟨y, hy, hr⟩ := h
  exact hy.trans (predWeight_le_of_reaches hr)

/-- The one-step preimages of `x` lie among `2x` and `(x - 1)/3`. -/
theorem eq_kid {c x : ℕ} (h : collatzStep c = x) : c = 2 * x ∨ c = (x - 1) / 3 := by
  unfold collatzStep at h
  split_ifs at h with he
  · left
    obtain ⟨m, rfl⟩ := he
    omega
  · right
    omega

/-- The candidate one-step preimages of `x`. -/
def kids (x : ℕ) : Finset ℕ := {2 * x, (x - 1) / 3}

theorem mem_kids {c x : ℕ} (h : collatzStep c = x) : c ∈ kids x := by
  rcases eq_kid h with h' | h' <;> simp [kids, h']

/-- **König step.** Infinitely many heavy predecessors pass to one child. -/
theorem exists_kid_infinite {ε : ℝ} {x : ℕ} (h : (D ε x).Infinite) :
    ∃ c, collatzStep c = x ∧ (D ε c).Infinite := by
  by_contra hne
  have hsub : D ε x ⊆ insert x (⋃ c ∈ {c | c ∈ kids x ∧ collatzStep c = x}, D ε c) := by
    rintro y ⟨hy, i, hi⟩
    rw [Set.mem_insert_iff]
    cases i with
    | zero => exact Or.inl hi
    | succ i =>
      right
      rw [Function.iterate_succ_apply'] at hi
      exact Set.mem_biUnion (x := collatzStep^[i] y) ⟨mem_kids hi, hi⟩ ⟨hy, i, rfl⟩
  refine h ((Set.Finite.insert x (Set.Finite.biUnion ?_ ?_)).subset hsub)
  · exact (kids x).finite_toSet.subset fun c hc => hc.1
  · intro c hc
    exact Set.not_infinite.1 fun hinf => hne ⟨c, hc.2, hinf⟩

/-- Choose a child with infinitely many heavy predecessors. -/
noncomputable def nextKid (ε : ℝ) (x : {x : ℕ // (D ε x).Infinite}) :
    {x : ℕ // (D ε x).Infinite} :=
  ⟨Classical.choose (exists_kid_infinite x.2), (Classical.choose_spec (exists_kid_infinite x.2)).2⟩

theorem step_nextKid {ε : ℝ} (x : {x : ℕ // (D ε x).Infinite}) :
    collatzStep (nextKid ε x).1 = x.1 :=
  (Classical.choose_spec (exists_kid_infinite x.2)).1

/-- The backward ray of repeated choices. -/
noncomputable def raySeq (ε : ℝ) (x₀ : {x : ℕ // (D ε x).Infinite}) (k : ℕ) : ℕ :=
  ((nextKid ε)^[k] x₀).1

theorem raySeq_step {ε : ℝ} (x₀ : {x : ℕ // (D ε x).Infinite}) (k : ℕ) :
    collatzStep (raySeq ε x₀ (k + 1)) = raySeq ε x₀ k := by
  unfold raySeq
  rw [Function.iterate_succ_apply']
  exact step_nextKid _

theorem raySeq_iterate {ε : ℝ} (x₀ : {x : ℕ // (D ε x).Infinite}) (k m : ℕ) :
    collatzStep^[m] (raySeq ε x₀ (k + m)) = raySeq ε x₀ k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, ← Nat.add_assoc, raySeq_step, ih]

theorem raySeq_weight {ε : ℝ} (x₀ : {x : ℕ // (D ε x).Infinite}) (k : ℕ) :
    ε ≤ predWeight (raySeq ε x₀ k) :=
  le_predWeight_of_nonempty ((nextKid ε)^[k] x₀).2.nonempty

theorem raySeq_cyc_of_eq {ε : ℝ} (x₀ : {x : ℕ // (D ε x).Infinite}) {i j : ℕ} (h : i < j)
    (hij : raySeq ε x₀ i = raySeq ε x₀ j) : IsCyc x₀.1 := by
  have hp : Function.IsPeriodicPt collatzStep (j - i) (raySeq ε x₀ j) := by
    have := raySeq_iterate x₀ i (j - i)
    rw [Nat.add_sub_of_le h.le] at this
    rw [Function.IsPeriodicPt, Function.IsFixedPt, this, hij]
  have h0 : collatzStep^[j] (raySeq ε x₀ j) = x₀.1 := by
    have := raySeq_iterate x₀ 0 j
    rw [Nat.zero_add] at this
    exact this
  refine ⟨j - i, by omega, ?_⟩
  rw [← h0]
  exact hp.apply_iterate j

/-- A ray started off every cycle never repeats. -/
theorem raySeq_injective {ε : ℝ} (x₀ : {x : ℕ // (D ε x).Infinite}) (h₀ : ¬IsCyc x₀.1) :
    Function.Injective (raySeq ε x₀) := by
  intro i j hij
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact h₀ (raySeq_cyc_of_eq x₀ h hij)
  · exact h₀ (raySeq_cyc_of_eq x₀ h hij.symm)

/-! ### Finitely many cycles are reached from the heavy set -/

/-- Cycle points reached from a point of weight at least `ε`. -/
def reachedCycles (ε : ℝ) : Set ℕ :=
  {q | IsCyc q ∧ ∃ z, ε ≤ predWeight z ∧ reachesTarget q z}

theorem le_predWeight_of_reachedCycles {ε : ℝ} {q : ℕ} (hq : q ∈ reachedCycles ε) :
    ε ≤ predWeight q := by
  obtain ⟨-, z, hz, hr⟩ := hq
  exact hz.trans (predWeight_le_of_reaches hr)

theorem reachedCycles_finite {ε : ℝ} (hε : 0 < ε) : (reachedCycles ε).Finite := by
  by_contra hinf
  have key : ∀ k : ℕ, ∃ S : Finset ℕ, S.card = k ∧ (↑S : Set ℕ) ⊆ reachedCycles ε ∧
      Antichain S := by
    intro k
    induction k with
    | zero => exact ⟨∅, rfl, by simp, by simp [Antichain]⟩
    | succ k ih =>
      obtain ⟨S, hcard, hSQ, hanti⟩ := ih
      have hU : (⋃ a ∈ (S : Set ℕ), fwd a).Finite :=
        S.finite_toSet.biUnion fun a ha => fwd_finite (hSQ ha).1
      obtain ⟨q, hqQ, hqU⟩ := (Set.Infinite.sdiff hinf hU).nonempty
      have hqS : q ∉ S := fun hq => hqU (Set.mem_biUnion hq (reaches_refl q))
      refine ⟨insert q S, by rw [Finset.card_insert_of_notMem hqS, hcard], ?_, ?_⟩
      · intro a ha
        rw [Finset.coe_insert, Set.mem_insert_iff] at ha
        rcases ha with rfl | ha
        · exact hqQ
        · exact hSQ ha
      · intro a ha b hb hab
        rw [Finset.mem_insert] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact absurd rfl hab
        · intro hqb
          exact hqU (Set.mem_biUnion hb (reaches_back hqQ.1 hqb))
        · intro haq
          exact hqU (Set.mem_biUnion ha haq)
        · exact hanti a ha b hb hab
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  obtain ⟨S, hcard, hSQ, hanti⟩ := key M
  have hle := card_le_of_predWeight_ge hanti (ε := ε)
    fun a ha => le_predWeight_of_reachedCycles (hSQ ha)
  rw [hcard] at hle
  have hgt : 1 < (M : ℝ) * ε := (div_lt_iff₀ hε).1 hM
  linarith

/-- Off a cycle that collects infinitely many heavy predecessors there is a non-periodic
child of the cycle that still has infinitely many. -/
theorem exists_offCycle_infinite {ε : ℝ} {q : ℕ} (hq : IsCyc q) (hD : (D ε q).Infinite) :
    ∃ c, ¬IsCyc c ∧ (D ε c).Infinite := by
  classical
  set C := fwd q with hC
  have hCfin : C.Finite := fwd_finite hq
  set F : Set ℕ := {c | collatzStep c ∈ C ∧ c ∉ C} with hF
  have hFfin : F.Finite := by
    refine (hCfin.biUnion fun u _ => (kids u).finite_toSet).subset ?_
    intro c hc
    exact Set.mem_biUnion hc.1 (Finset.mem_coe.2 (mem_kids rfl))
  have hsub : D ε q \ C ⊆ ⋃ c ∈ F, D ε c := by
    rintro y ⟨⟨hy, i₀, hi₀⟩, hyC⟩
    have hex : ∃ i, collatzStep^[i] y ∈ C := ⟨i₀, by rw [hi₀]; exact reaches_refl q⟩
    have hnC : collatzStep^[Nat.find hex] y ∈ C := Nat.find_spec hex
    have hn0 : Nat.find hex ≠ 0 := by
      intro h0
      rw [h0] at hnC
      exact hyC hnC
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hprev : collatzStep^[m] y ∉ C := Nat.find_min hex (by omega)
    have hstep : collatzStep (collatzStep^[m] y) ∈ C := by
      rw [hm, Function.iterate_succ_apply'] at hnC
      exact hnC
    exact Set.mem_biUnion (x := collatzStep^[m] y) ⟨hstep, hprev⟩ ⟨hy, m, rfl⟩
  have hinf : (D ε q \ C).Infinite := hD.sdiff hCfin
  by_contra hne
  refine hinf ((hFfin.biUnion fun c hc =>
    Set.not_infinite.1 fun hcinf => hne ⟨c, ?_, hcinf⟩).subset hsub)
  intro hcyc
  exact hc.2 (reaches_trans hc.1 (reaches_back hcyc ⟨1, rfl⟩))

/-! ### The equivalence -/

/-- Without divergent orbits, a failure of uniform decay produces a mass-retaining ray. -/
theorem massRetainingRay_of_not_uniformDecay (hND : NoDivergentOrbit)
    (hUD : ¬UniformDecay) : MassRetainingRay := by
  unfold UniformDecay at hUD
  push_neg at hUD
  obtain ⟨ε, hε, hY⟩ := hUD
  let P : Set ℕ := {x | ε ≤ predWeight x}
  have hPinf : P.Infinite := by
    refine Set.infinite_of_not_bddAbove ?_
    rintro ⟨B, hB⟩
    obtain ⟨z, hz, -, hw⟩ := hY (B + 1)
    have := hB hw
    omega
  have hcover : P ⊆ ⋃ q ∈ reachedCycles ε, D ε q := by
    intro z hz
    have hz0 : 0 < z := by
      rcases Nat.eq_zero_or_pos z with h0 | h0
      · exfalso
        have h0w : predWeight z = 0 := by
          rw [h0]
          exact predWeight_eq_zero_of_three_dvd (dvd_zero 3)
        have : ε ≤ predWeight z := hz
        linarith
      · exact h0
    obtain ⟨B, hB⟩ := hND z hz0
    obtain ⟨q, hq, hr⟩ := exists_cyc_of_bounded hB
    exact Set.mem_biUnion ⟨hq, z, hz, hr⟩ ⟨hz, hr⟩
  have hex : ∃ q ∈ reachedCycles ε, (D ε q).Infinite := by
    by_contra hne
    exact hPinf (((reachedCycles_finite hε).biUnion fun q hq =>
      Set.not_infinite.1 fun h => hne ⟨q, hq, h⟩).subset hcover)
  obtain ⟨q, hq, hDq⟩ := hex
  obtain ⟨c, hc, hDc⟩ := exists_offCycle_infinite hq.1 hDq
  let x₀ : {x : ℕ // (D ε x).Infinite} := ⟨c, hDc⟩
  exact ⟨ε, hε, raySeq ε x₀, raySeq_injective x₀ hc, raySeq_step x₀, raySeq_weight x₀⟩

/-- Uniform decay excludes mass-retaining rays. -/
theorem not_massRetainingRay_of_uniformDecay (hUD : UniformDecay) : ¬MassRetainingRay := by
  rintro ⟨c, hc, a, hinj, -, hw⟩
  obtain ⟨Y, hY⟩ := hUD c hc
  obtain ⟨k, hk⟩ : ∃ k, Y ≤ a k := by
    by_contra! h
    exact (Set.infinite_range_of_injective hinj)
      ((Set.finite_lt_nat Y).subset (by rintro _ ⟨k, rfl⟩; exact h k))
  have h3 : a k % 3 ≠ 0 := fun h0 => by
    have := predWeight_eq_zero_of_three_dvd (Nat.dvd_of_mod_eq_zero h0)
    linarith [hw k]
  exact absurd (hY (a k) hk h3) (not_lt.2 (hw k))

/-- **Equivalence (n-3247ba5f55).** Uniform decay of the predecessor weight holds exactly
when no orbit is unbounded and no backward ray retains weight. -/
theorem uniformDecay_iff : UniformDecay ↔ NoDivergentOrbit ∧ ¬MassRetainingRay :=
  ⟨fun h => ⟨noDivergentOrbit_of_uniformDecay h, not_massRetainingRay_of_uniformDecay h⟩,
    fun ⟨hND, hR⟩ => by
      by_contra hUD
      exact hR (massRetainingRay_of_not_uniformDecay hND hUD)⟩

/-- Absent mass-retaining rays, uniform decay is equivalent to the open step. -/
theorem uniformDecay_iff_noDivergentOrbit (hR : ¬MassRetainingRay) :
    UniformDecay ↔ NoDivergentOrbit :=
  ⟨noDivergentOrbit_of_uniformDecay, fun hND => uniformDecay_iff.2 ⟨hND, hR⟩⟩

/-! ### Sibling weights along a ray

The "moreover" clause of n-3247ba5f55: after finitely many initial terms, the side branches
of a ray (the other one-step preimage `s k` of `a k`, when present) carry summable weight. The
proof shows that the siblings `s k` with `k < m`, together with `a m`, form an antichain, and
applies `sum_predWeight_le_one`. -/

theorem reaches_of_ne {a b : ℕ} (h : reachesTarget b a) (hne : a ≠ b) :
    reachesTarget b (collatzStep a) := by
  obtain ⟨i, hi⟩ := h
  cases i with
  | zero => exact absurd hi hne
  | succ i =>
    rw [Function.iterate_succ_apply] at hi
    exact ⟨i, hi⟩

theorem isCyc_of_mutual {a b : ℕ} (hab : reachesTarget b a) (hba : reachesTarget a b)
    (hne : a ≠ b) : IsCyc a := by
  obtain ⟨i, hi⟩ := hab
  obtain ⟨j, hj⟩ := hba
  refine ⟨j + i, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos i with h | h
    · subst h
      exact absurd hi hne
    · omega
  · show collatzStep^[j + i] a = a
    rw [Function.iterate_add_apply, hi, hj]

theorem isCyc_of_reaches {q x : ℕ} (hq : IsCyc q) (h : reachesTarget x q) : IsCyc x := by
  obtain ⟨p, hp, hper⟩ := hq
  obtain ⟨m, rfl⟩ := h
  exact ⟨p, hp, hper.apply_iterate m⟩

theorem ray_iterate {a : ℕ → ℕ} (hstep : ∀ k, collatzStep (a (k + 1)) = a k) (k m : ℕ) :
    collatzStep^[m] (a (k + m)) = a k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, ← Nat.add_assoc, hstep, ih]

theorem ray_reaches {a : ℕ → ℕ} (hstep : ∀ k, collatzStep (a (k + 1)) = a k) {i j : ℕ}
    (h : i ≤ j) : reachesTarget (a i) (a j) := by
  refine ⟨j - i, ?_⟩
  have := ray_iterate hstep i (j - i)
  rwa [Nat.add_sub_of_le h] at this

/-- On a ray started off every cycle, reachability only goes down the index. -/
theorem ray_index_le {a : ℕ → ℕ} (hstep : ∀ k, collatzStep (a (k + 1)) = a k)
    (hinj : Function.Injective a) (h0 : ¬IsCyc (a 0)) {i j : ℕ}
    (h : reachesTarget (a j) (a i)) : j ≤ i := by
  by_contra hlt
  rw [not_le] at hlt
  have hne : a i ≠ a j := fun he => absurd (hinj he) (by omega)
  have hcyc : IsCyc (a i) := isCyc_of_mutual h (ray_reaches hstep hlt.le) hne
  exact h0 (isCyc_of_reaches hcyc (ray_reaches hstep (Nat.zero_le i)))

/-- A sibling is never a ray point. -/
theorem sib_ne_ray {a : ℕ → ℕ} (hstep : ∀ k, collatzStep (a (k + 1)) = a k)
    (hinj : Function.Injective a) (h0 : ¬IsCyc (a 0)) {s k : ℕ} (hs : collatzStep s = a k)
    (hsne : s ≠ a (k + 1)) (j : ℕ) : s ≠ a j := by
  rintro rfl
  cases j with
  | zero =>
    have hk : k = 0 := Nat.le_zero.1 (ray_index_le hstep hinj h0 ⟨1, hs⟩)
    subst hk
    exact h0 ⟨1, one_pos, hs⟩
  | succ j =>
    have hjk : j = k := hinj ((hstep j).symm.trans hs)
    subst hjk
    exact hsne rfl

/-- A later ray point never reaches the sibling at an earlier index. -/
theorem not_reaches_sib {a : ℕ → ℕ} (hstep : ∀ k, collatzStep (a (k + 1)) = a k)
    (hinj : Function.Injective a) (h0 : ¬IsCyc (a 0)) {s k j : ℕ} (hs : collatzStep s = a k)
    (hsne : s ≠ a (k + 1)) (hkj : k < j) : ¬reachesTarget s (a j) := by
  intro h
  rcases reaches_comparable h (ray_reaches hstep hkj) with h1 | h1
  · have h2 := reaches_of_ne h1 hsne
    rw [hs] at h2
    have := ray_index_le hstep hinj h0 h2
    omega
  · have h2 := reaches_of_ne h1 (Ne.symm hsne)
    rw [hstep] at h2
    have hcyc : IsCyc (a k) :=
      isCyc_of_mutual h2 ⟨1, hs⟩ (Ne.symm (sib_ne_ray hstep hinj h0 hs hsne k))
    exact h0 (isCyc_of_reaches hcyc (ray_reaches hstep (Nat.zero_le k)))

/-- **Siblings and a later ray point form an antichain**, so their weights sum to at most 1. -/
theorem sum_sibling_predWeight_le_one {a s : ℕ → ℕ}
    (hstep : ∀ k, collatzStep (a (k + 1)) = a k) (hinj : Function.Injective a)
    (h0 : ¬IsCyc (a 0)) {m : ℕ} {K : Finset ℕ} (hK : K ⊆ Finset.range m)
    (hs : ∀ k ∈ K, collatzStep (s k) = a k) (hsne : ∀ k ∈ K, s k ≠ a (k + 1)) :
    ∑ k ∈ K, predWeight (s k) + predWeight (a m) ≤ 1 := by
  classical
  have hinjOn : Set.InjOn s K := by
    intro i hi j hj hij
    exact hinj (by rw [← hs i hi, ← hs j hj, hij])
  have hnot : a m ∉ K.image s := by
    rw [Finset.mem_image]
    rintro ⟨k, hk, hkm⟩
    exact sib_ne_ray hstep hinj h0 (hs k hk) (hsne k hk) m hkm
  have hanti : Antichain (insert (a m) (K.image s)) := by
    intro x hx y hy hxy
    rw [Finset.mem_insert, Finset.mem_image] at hx hy
    rcases hx with rfl | ⟨i, hi, rfl⟩ <;> rcases hy with rfl | ⟨j, hj, rfl⟩
    · exact absurd rfl hxy
    · exact not_reaches_sib hstep hinj h0 (hs j hj) (hsne j hj) (Finset.mem_range.1 (hK hj))
    · intro h
      have h2 := reaches_of_ne h (sib_ne_ray hstep hinj h0 (hs i hi) (hsne i hi) m)
      rw [hs i hi] at h2
      have h3 := ray_index_le hstep hinj h0 h2
      have h4 := Finset.mem_range.1 (hK hi)
      omega
    · intro h
      have h2 := reaches_of_ne h hxy
      rw [hs i hi] at h2
      have hij : i ≠ j := fun e => hxy (by rw [e])
      rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
      · have h3 := ray_index_le hstep hinj h0 (reaches_trans h2 ⟨1, hs j hj⟩)
        omega
      · exact not_reaches_sib hstep hinj h0 (hs j hj) (hsne j hj) hlt h2
  have hsum := sum_predWeight_le_one hanti
  rw [Finset.sum_insert hnot, Finset.sum_image hinjOn] at hsum
  linarith

/-- An injective ray leaves every cycle after finitely many terms. -/
theorem exists_not_isCyc {a : ℕ → ℕ} (hstep : ∀ k, collatzStep (a (k + 1)) = a k)
    (hinj : Function.Injective a) : ∃ k₀, ¬IsCyc (a k₀) := by
  by_contra h
  push_neg at h
  have hsub : Set.range a ⊆ fwd (a 0) := by
    rintro _ ⟨k, rfl⟩
    exact reaches_back (h k) (ray_reaches hstep (Nat.zero_le k))
  exact Set.infinite_range_of_injective hinj ((fwd_finite (h 0)).subset hsub)

/-- **Sibling summability (n-3247ba5f55).** Along a backward ray whose points keep weight
`≥ c`, after finitely many initial terms the sibling weights sum to at most `1 - c`. -/
theorem sibling_sum_le_of_ray {c : ℝ} {a s : ℕ → ℕ}
    (hstep : ∀ k, collatzStep (a (k + 1)) = a k) (hinj : Function.Injective a)
    (hw : ∀ k, c ≤ predWeight (a k)) :
    ∃ k₀, ∀ K : Finset ℕ,
      (∀ k ∈ K, collatzStep (s k) = a (k₀ + k) ∧ s k ≠ a (k₀ + (k + 1))) →
      ∑ k ∈ K, predWeight (s k) ≤ 1 - c := by
  obtain ⟨k₀, hk₀⟩ := exists_not_isCyc hstep hinj
  refine ⟨k₀, fun K hK => ?_⟩
  have hstep' : ∀ k, collatzStep (a (k₀ + (k + 1))) = a (k₀ + k) := fun k => by
    rw [← Nat.add_assoc]
    exact hstep (k₀ + k)
  have hinj' : Function.Injective fun k => a (k₀ + k) := fun i j h =>
    Nat.add_left_cancel (hinj h)
  have hK' : K ⊆ Finset.range (K.sup id + 1) := by
    intro k hk
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  have key : ∑ k ∈ K, predWeight (s k) + predWeight (a (k₀ + (K.sup id + 1))) ≤ 1 :=
    sum_sibling_predWeight_le_one (a := fun k => a (k₀ + k)) hstep' hinj' hk₀ hK'
      (fun k hk => (hK k hk).1) (fun k hk => (hK k hk).2)
  linarith [hw (k₀ + (K.sup id + 1))]

#print axioms sum_sibling_predWeight_le_one
#print axioms exists_not_isCyc
#print axioms sibling_sum_le_of_ray
#print axioms exists_kid_infinite
#print axioms raySeq_injective
#print axioms reachedCycles_finite
#print axioms exists_offCycle_infinite
#print axioms massRetainingRay_of_not_uniformDecay
#print axioms not_massRetainingRay_of_uniformDecay
#print axioms uniformDecay_iff
#print axioms uniformDecay_iff_noDivergentOrbit

end PredWeightRay
end CollatzConjecture
