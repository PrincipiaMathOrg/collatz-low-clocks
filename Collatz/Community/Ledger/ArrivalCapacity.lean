import Collatz.Community.Ledger.ExactArrival
import Collatz.Community.Ledger.TernaryVisitForcing

/- Distinct values consume distinct winning prefix slots. A different
   bound may be used for every source, including zero for an immediate
   loss. No common bound on the clocks of competing paths is needed. -/
namespace CollatzConjecture.ArrivalCapacity
open Function Finset CommonContinuation ReciprocalGainTransfer ExactArrival
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

def Live (n U y k : ℕ) : Prop := Linked n y ∧ Wins y k ∧ price k y < (U:ℝ)

theorem Live.shorten {n U y k t : ℕ} (h : Live n U y t) (hk : k≤t) : Live n U y k :=
  ⟨h.1,h.2.1.shorten hk,(CommonContinuation.mono y hk).trans_lt h.2.2⟩

/-- Count the possible distinct visits when every possible winner has a limit. -/
theorem capacity {n U : ℕ} (hn : 0<n) (hc : Catalog n U) (L : ℕ → ℕ)
    (cut : ∀ y ∈ Ico n U, ¬Live n U y (L y))
    (S : Finset ℕ) (hs : ∀ z ∈ S, Visits z n) :
    S.card ≤ ∑ y ∈ Ico n U, L y := by
  let F (y : ℕ) := (range (L y)).image (fun i => shortcutStep^[i] y)
  have hsub : S ⊆ (Ico n U).biUnion F := by
    intro z hz
    obtain ⟨y,hy,t,he,hw,hp⟩ := hc z (hs z hz)
    have hl : Linked n y :=
      ⟨hn.trans_le (mem_Ico.mp hy).1,_,t,(first_spec (hs z hz)).trans he.symm⟩
    have ht : t < L y := by
      by_contra! hge
      exact cut y hy (Live.shorten (show Live n U y t from ⟨hl,hw,hp⟩) hge)
    exact mem_biUnion.mpr ⟨y,hy,mem_image.mpr ⟨t,mem_range.mpr ht,he⟩⟩
  apply (card_le_card hsub).trans
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro y _
  exact card_image_le.trans (card_range (L y)).le

theorem long_prefix {n U K : ℕ} (hn : 0<n) (hc : Catalog n U) (L : ℕ → ℕ)
    (hi : Set.InjOn (fun i => shortcutStep^[i] n) ↑(range K))
    (hk : (∑ y ∈ Ico n U, L y) < K) :
    ∃ y ∈ Ico n U, Live n U y (L y) := by
  by_contra! h
  let S := (range K).image (fun i => shortcutStep^[i] n)
  have hs : ∀ z ∈ S, Visits z n := by
    intro z hz
    obtain ⟨i,_,he⟩ := mem_image.mp hz
    exact ⟨i,he⟩
  have hb := capacity hn hc L h S hs
  rw [show S.card=K from (card_image_of_injOn hi).trans (card_range K)] at hb
  exact (not_le_of_gt hk) hb

/-- The alternative is an actual smaller positive source, in the ordinary Collatz map. -/
theorem force71 {n K : ℕ} (hn : 1<n) (hu : n<2^71) (L : ℕ → ℕ)
    (hi : Set.InjOn (fun i => shortcutStep^[i] n) ↑(range K))
    (hk : (∑ y ∈ Ico n (2^73), L y) < K)
    (cut : ∀ y ∈ Ico n (2^73), ¬Live n (2^73) y (L y)) : MeetsSmaller n := by
  by_contra hno
  obtain ⟨y,hy,hl⟩ := long_prefix (by omega : 0<n) (below71 hn hu hno) L hi hk
  exact cut y hy hl

/-- An unbounded supply of distinct values forces a single winning source for
    all horizons, with a uniform price cap. No infinite limits required. -/
theorem permanent {n U : ℕ} (hn : 0<n) (hc : Catalog n U)
    (hi : Injective (fun i : ℕ => shortcutStep^[i] n)) :
    ∃ y ∈ Ico n U, ∀ k, Live n U y k := by
  classical
  by_contra! h
  have hcut : ∀ y, ∃ k, y ∈ Ico n U → ¬ Live n U y k := by
    intro y
    by_cases hy : y ∈ Ico n U
    · obtain ⟨k,hk⟩ := h y hy
      exact ⟨k,fun _ => hk⟩
    exact ⟨0,fun he => (hy he).elim⟩
  choose L hl using hcut
  let K := (∑ y ∈ Ico n U, L y)+1
  obtain ⟨y,hy,hp⟩ := long_prefix (K:=K) hn hc L hi.injOn (by unfold K; omega)
  exact hl y hy hp

theorem permanent71 {n : ℕ} (hn : 1<n) (hu : n<2^71) (hno : ¬MeetsSmaller n)
    (hi : Injective (fun i : ℕ => shortcutStep^[i] n)) :
    ∃ y ∈ Ico n (2^73), ∀ k, Live n (2^73) y k :=
  permanent (by omega : 0<n) (below71 hn hu hno) hi

/-- An inverse odd run, then b halvings. All phases and both clocks are free. -/
theorem Live.ternary {n U y h a b : ℕ} (hl : Live n U y h)
    (ha : 0<a) (hd : 3^a ∣ 2^b*shortcutStep^[h] y + 1) :
    (2:ℕ)^h * 3^a ≤ 2^(a+b) * 3^shortcutOddCount h y := by
  obtain ⟨m,hm,he,hk⟩ := TernaryVisitForcing.visitor _ a b (positive_iter hl.1.1 h) ha hd
  have hu := (hl.2.1 h le_rfl m (a+b) hm he.symm).1
  rw [gain_formula,gain_formula,hk,div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm,mul_comm ((3:ℝ)^shortcutOddCount h y)] at hu
  exact_mod_cast hu

/-- A single permanent winner is forced by a nonrepeating orbit. -/
theorem unique {n U V y z : ℕ} (hy : ∀ k, Live n U y k) (hz : ∀ k, Live n V z k) :
    y=z := by
  obtain ⟨py,a,b,ha⟩ := (hy 0).1
  obtain ⟨pz,c,d,hc⟩ := (hz 0).1
  have he : shortcutStep^[c+b] y=shortcutStep^[a+d] z := by
    rw [iterate_add_apply,iterate_add_apply,←ha,←hc,←iterate_add_apply,
      ←iterate_add_apply,add_comm]
  have hb := (hy (c+b)).2.1 _ le_rfl z (a+d) pz he
  have hd := (hz (a+d)).2.1 _ le_rfl y (c+b) py he.symm
  exact le_antisymm (hb.2 hd.1) (hd.2 hb.1)

/-- An explicitly arithmetic route to a merger, with a delay L(y) that
    can vary from one candidate to the next. -/
theorem force71_by_divisibility {n K : ℕ} (hn : 1<n) (hu : n<2^71) (L : ℕ → ℕ)
    (hi : Set.InjOn (fun i => shortcutStep^[i] n) ↑(range K))
    (hk : (∑ y ∈ Ico n (2^73), L y) < K)
    (cover : ∀ y ∈ Ico n (2^73), Linked n y →
      ∃ h a b : ℕ, h ≤ L y ∧ 0<a ∧ 3^a ∣ 2^b*shortcutStep^[h] y+1 ∧
        2^(a+b)*3^shortcutOddCount h y < (2:ℕ)^h*3^a) : MeetsSmaller n := by
  apply force71 hn hu L hi hk
  intro y hy hl
  obtain ⟨h,a,b,hh,ha,hd,hg⟩ := cover y hy hl.1
  exact (not_lt_of_ge ((Live.shorten hl hh).ternary ha hd)) hg

#print axioms Live.ternary
#print axioms unique
#print axioms force71_by_divisibility
#print axioms capacity
#print axioms force71
#print axioms permanent71
end
end CollatzConjecture.ArrivalCapacity
