import Collatz.Community.Ledger.ATGLongSuffix

/-!
# Cutting an actual exit at the last minimum of the parity score

The reverse part has nonpositive score on every suffix. The forward part
is odd at its start and has strictly positive score through first exit.
The denominator 200 is chosen so 2^317 > 3^200. All tests are finite.
-/
namespace CollatzConjecture.ATG.Hankel
open Function Finset

def parityScore (t x : ℕ) : ℤ :=
  317 * (shortcutOddCount t x : ℤ) - 200 * t

def LastLow (x t i : ℕ) : Prop :=
  i ≤ t ∧ (∀ j ≤ i, parityScore i x ≤ parityScore j x) ∧
    ∀ j, i < j → j ≤ t → parityScore i x < parityScore j x

def fullRecord (L a : ℕ) : Bool :=
  decide (0 < a ∧ Odd a ∧ ∃ t : Fin (L+1),
    firstExit L (shortcutStep^[t.val] a) t.val a = true ∧
    ∀ j : Fin t.val, 0 < parityScore (j.val+1) a)

theorem parityScore_zero (x : ℕ) : parityScore 0 x = 0 := by
  simp [parityScore,shortcutOddCount]

theorem parityScore_add (i j x : ℕ) :
    parityScore (i+j) x = parityScore i x + parityScore j (shortcutStep^[i] x) := by
  have h : ∀ i x, shortcutOddCount (i+j) x =
      shortcutOddCount i x + shortcutOddCount j (shortcutStep^[i] x) := by
    intro n
    induction n with
    | zero => intro y; simp [shortcutOddCount]
    | succ n ih =>
      intro y
      rw [Nat.succ_add,shortcutOddCount,shortcutOddCount,iterate_succ_apply,ih]
      omega
  unfold parityScore
  rw [h]
  push_cast
  ring

theorem exists_last_low (x t : ℕ) : ∃ i, LastLow x t i := by
  induction t with
  | zero =>
    refine ⟨0,le_rfl,fun j hj => ?_,fun j hj hj' => by omega⟩
    have : j = 0 := by omega
    rw [this]
  | succ t ih =>
    obtain ⟨i,hi,hl,hr⟩ := ih
    by_cases h : parityScore (t+1) x ≤ parityScore i x
    · refine ⟨t+1,le_rfl,fun j hj => ?_,fun j hj hj' => by omega⟩
      rcases eq_or_lt_of_le hj with e|e
      · rw [e]
      rcases le_or_gt j i with hji|hji
      · exact h.trans (hl j hji)
      exact h.trans (hr j hji (by omega)).le
    refine ⟨i,by omega,hl,fun j hj hj' => ?_⟩
    rcases eq_or_lt_of_le hj' with e|e
    · exact e.symm ▸ lt_of_not_ge h
    exact hr j hj (by omega)

theorem split_suffix_nonpos {x t i : ℕ} (h : LastLow x t i) {d : ℕ} (hd : d ≤ i) :
    parityScore d (shortcutStep^[i-d] x) ≤ 0 := by
  have h1 := h.2.1 (i-d) (by omega)
  have h2 := parityScore_add (i-d) d x
  rw [Nat.sub_add_cancel hd] at h2
  omega

theorem split_prefix_pos {x t i : ℕ} (h : LastLow x t i) {d : ℕ}
    (hd : 0 < d) (he : d ≤ t-i) : 0 < parityScore d (shortcutStep^[i] x) := by
  have h1 := h.2.2 (i+d) (by omega) (by have := h.1; omega)
  rw [parityScore_add] at h1
  omega

theorem record_start_odd {a : ℕ} (h : 0 < parityScore 1 a) : Odd a := by
  by_contra hn
  have : Even a := (Nat.not_odd_iff_even).mp hn
  simp [parityScore,shortcutOddCount,this] at h

theorem record_spec {L a : ℕ} :
    fullRecord L a = true ↔ 0 < a ∧ Odd a ∧ ∃ t : ℕ,
      firstExit L (shortcutStep^[t] a) t a = true ∧
      ∀ j, 0 < j → j ≤ t → 0 < parityScore j a := by
  rw [fullRecord,decide_eq_true_eq]
  constructor
  · rintro ⟨ha,ho,t,he,hp⟩
    refine ⟨ha,ho,t.val,he,fun j hj hj' => ?_⟩
    obtain _|j := j
    · omega
    exact hp ⟨j,by omega⟩
  rintro ⟨ha,ho,t,he,hp⟩
  have ht := exit_before_cap ha he
  exact ⟨ha,ho,⟨t,by omega⟩,he,fun j => hp (j.val+1) (by omega) j.isLt⟩

theorem exit_to_record {x y t L i : ℕ} (hx : 0 < x) (hl : x ≤ L)
    (he : firstExit L y t x = true) (hi : LastLow x t i) :
    i < t ∧ fullRecord L (shortcutStep^[i] x) = true ∧
      firstExit L y (t-i) (shortcutStep^[i] x) = true := by
  obtain ⟨hly,hy,hpre⟩ := (exit_spec _ _ _ _).mp he
  have hit : i < t := by
    have hi' := hi.1
    by_contra! h
    have e : i = t := by omega
    subst i
    cases t with
    | zero => simp at hy; omega
    | succ t =>
      have hs := hpre t (by omega)
      have hp : ¬Even (shortcutStep^[t] x) := by
        intro hpar
        rw [iterate_succ_apply',shortcutStep,ite_eq_left hpar] at hy
        omega
      have hsc := hi.2.1 t (by omega)
      rw [parityScore_add] at hsc
      have hstep : parityScore 1 (shortcutStep^[t] x) = 117 := by
        simp [parityScore,shortcutOddCount,hp]
      omega
  have hs : shortcutStep^[t-i] (shortcutStep^[i] x) = y := by
    rw [← iterate_add_apply,Nat.sub_add_cancel hit.le,hy]
  have he' : firstExit L y (t-i) (shortcutStep^[i] x) = true := by
    refine (exit_spec _ _ _ _).mpr ⟨hly,hs,fun j hj => ?_⟩
    rw [← iterate_add_apply]
    exact hpre _ (by omega)
  refine ⟨hit,record_spec.mpr ⟨shortcut_pos hx i,record_start_odd
    (split_prefix_pos hi (by omega) (by omega)),t-i,?_,fun _ => split_prefix_pos hi⟩, he'⟩
  rw [hs]
  exact he'

end CollatzConjecture.ATG.Hankel

/-!
# A finite partition for the squared error

At each cell, count the entries through a score minimum with the prefix inside
the cap. Exactly one of the entries has a strict forward record up to first
exit when the stay bit fails. The statement counts every Hankel multiplicity.
-/
namespace CollatzConjecture.ATG.Hankel
open Finset Function

def lowEntry (L x a : ℕ) : Bool :=
  decide (∃ i : Fin (L+1), shortcutStep^[i.val] x = a ∧
    prefixBit L i.val x = true ∧
    ∀ j : Fin (i.val+1), parityScore i.val x ≤ parityScore j.val x)

def recordSet (L H : ℕ) : Finset ℕ :=
  (range (H+1)).filter (fun a => fullRecord L a = true)

def visits (L X a : ℕ) : Finset (ℕ × ℕ) :=
  ((range X) ×ˢ (range (X/32))).filter
    (fun ij => lowEntry L (X+ij.1+ij.2) a = true)

theorem low_entry_spec {L x a : ℕ} :
    lowEntry L x a = true ↔ ∃ i ≤ L, shortcutStep^[i] x = a ∧ safePrefix L i x ∧
      ∀ j ≤ i, parityScore i x ≤ parityScore j x := by
  rw [lowEntry,decide_eq_true_eq]
  constructor
  · rintro ⟨i,ha,he,hp⟩
    exact ⟨i.val,by omega,ha,(prefix_spec _ _ _).mp he,fun j hj => hp ⟨j,by omega⟩⟩
  rintro ⟨i,hi,ha,he,hp⟩
  exact ⟨⟨i,by omega⟩,ha,(prefix_spec _ _ _).mpr he,fun j => hp j.val (Nat.le_of_lt_succ j.isLt)⟩

theorem entry_gives_cut {L x a : ℕ} (hr : fullRecord L a = true)
    (hv : lowEntry L x a = true) :
    ∃ y t i, firstExit L y t x = true ∧ LastLow x t i ∧ shortcutStep^[i] x = a := by
  obtain ⟨i,_,ha,hp,hs⟩ := low_entry_spec.mp hv
  obtain ⟨_,_,d,hd,hw⟩ := record_spec.mp hr
  refine ⟨_,d+i,i,exit_transfer ha hp hd,⟨by omega,hs,?_⟩,ha⟩
  intro j hj hu
  have h := hw (j-i) (by omega) (by omega)
  rw [← ha] at h
  have hadd := parityScore_add i (j-i) x
  rw [Nat.add_sub_of_le hj.le] at hadd
  omega

theorem record_entry_exists {L x : ℕ} (hx : 0 < x) (hl : x ≤ L)
    (hf : stayBit L x = false) :
    ∃ a ∈ recordSet L L, lowEntry L x a = true := by
  have h : ∃ j, L < shortcutStep^[j] x := by
    by_contra! hg
    have := (stay_spec L hx).mpr hg
    simp [hf] at this
  let t := Nat.find h
  have he : firstExit L (shortcutStep^[t] x) t x = true := by
    exact (exit_spec _ _ _ _).mpr
      ⟨Nat.find_spec h,rfl,fun j hj => le_of_not_gt (Nat.find_min h hj)⟩
  obtain ⟨i,hi⟩ := exists_last_low x t
  obtain ⟨hit,hr,_⟩ := exit_to_record hx hl he hi
  have hs := (exit_spec _ _ _ _).mp he
  refine ⟨_,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hs.2.2 i hit)),hr⟩,?_⟩
  exact low_entry_spec.mpr ⟨i,hit.le.trans (exit_before_cap hx he),rfl,
    fun j hj => hs.2.2 j (lt_of_le_of_lt hj hit),hi.2.1⟩

theorem unique_record_entry {L x a b : ℕ} (ha : fullRecord L a = true)
    (hb : fullRecord L b = true) (va : lowEntry L x a = true)
    (vb : lowEntry L x b = true) : a = b := by
  obtain ⟨y,t,i,hi,li,ei⟩ := entry_gives_cut ha va
  obtain ⟨z,u,j,hj,lj,ej⟩ := entry_gives_cut hb vb
  obtain ⟨hy,ey,py⟩ := (exit_spec _ _ _ _).mp hi
  obtain ⟨hz,ez,pz⟩ := (exit_spec _ _ _ _).mp hj
  have htu : t = u := by
    rcases lt_trichotomy t u with h|h|h
    · have := pz t h; omega
    · exact h
    have := py u h; omega
  subst u
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((not_lt_of_ge (lj.2.1 i h.le)) (li.2.2 j h lj.1))
  · exact ei.symm.trans ((congrArg (fun m => shortcutStep^[m] x) h).trans ej)
  exact False.elim ((not_lt_of_ge (li.2.1 j h.le)) (lj.2.2 i h li.1))

theorem record_cell {L x : ℕ} (hx : 0 < x) (hl : x ≤ L) :
    (∑ a ∈ recordSet L L, if lowEntry L x a = true then (1:ℕ) else 0) =
      if stayBit L x = false then 1 else 0 := by
  cases hs : stayBit L x with
  | true =>
    simp only [Bool.true_eq_false,↓reduceIte]
    refine sum_eq_zero fun a ha => ite_eq_right ?_
    intro he
    obtain ⟨_,_,_,he',_,_⟩ := entry_gives_cut (mem_filter.mp ha).2 he
    obtain ⟨ht,hv,_⟩ := (exit_spec _ _ _ _).mp he'
    exact (not_lt_of_ge (hv ▸ (stay_spec L hx).mp hs _)) ht
  | false =>
    obtain ⟨a,ha,he⟩ := record_entry_exists hx hl hs
    rw [sum_eq_single_of_mem a ha,ite_eq_left he,ite_eq_left rfl]
    intro b hb hne
    exact ite_eq_right (fun hv => hne (unique_record_entry (mem_filter.mp hb).2
      (mem_filter.mp ha).2 hv he))

theorem errors_as_records {L X : ℕ} (hl : 3*X ≤ L) :
    (errors (stayBit L) X).card = ∑ a ∈ recordSet L L, (visits L X a).card := by
  unfold errors visits
  simp only [card_eq_sum_ones, sum_filter]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun ij hij => ?_
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  have := mem_range.mp hi
  have := mem_range.mp hj
  exact (record_cell (x:=X+ij.1+ij.2) (by omega) (by omega)).symm

end CollatzConjecture.ATG.Hankel

/-!
# The price of a finite list and the official boundedness step

The estimate on incoming cells and the omitted tail are explicit hypotheses
in the quantitative theorem. The implication from small list price itself
is unconditional and uses the final minimum on an unbounded path.
-/
namespace CollatzConjecture.ATG.Hankel
open Function Finset

noncomputable def recordPrice (L H : ℕ) : ℝ :=
  ∑ a ∈ recordSet L H, (1:ℝ) / a

def SmallRecordPrice : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ L H : ℕ, M ≤ H ∧ H ≤ L ∧ recordPrice L H ≤ ε

theorem record_price_bound {L H X : ℕ} (hl : 3*X ≤ L) {C R : ℝ}
    (hsource : ∀ a ∈ recordSet L H,
      ((visits L X a).card : ℝ) ≤ ((1:ℝ) / a) * C * X * ((X/32 : ℕ) : ℝ))
    (htail : (∑ a ∈ recordSet L L \ recordSet L H, ((visits L X a).card : ℝ)) ≤
      R * X * ((X/32 : ℕ) : ℝ))
    (hh : H ≤ L) : RelativeAt (stayBit L) X (recordPrice L H * C + R) := by
  have hsub : recordSet L H ⊆ recordSet L L := by
    intro a ha
    obtain ⟨h,g⟩ := mem_filter.mp ha
    have := mem_range.mp h
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),g⟩
  have hle : (∑ a ∈ recordSet L H, ((visits L X a).card : ℝ)) ≤
      recordPrice L H * C * X * ((X/32 : ℕ) : ℝ) := by
    rw [recordPrice,sum_mul,sum_mul,sum_mul]
    exact sum_le_sum hsource
  unfold RelativeAt
  rw [errors_as_records hl,Nat.cast_sum,← sum_sdiff hsub]
  linarith only [hle,htail]

set_option exponentiation.threshold 350 in
theorem positive_score_of_growth {x t : ℕ} (h : 2^t < 3^shortcutOddCount t x) :
    0 < parityScore t x := by
  let p := shortcutOddCount t x
  have ht : (2:ℕ)^(200*t) < 2^(317*p) := by
    calc
      (2:ℕ)^(200*t) = (2^t)^200 := by rw [mul_comm,pow_mul]
      _ < (3^p)^200 := Nat.pow_lt_pow_left h (by decide)
      _ = ((3:ℕ)^200)^p := by rw [← pow_mul,← pow_mul,mul_comm]
      _ ≤ ((2:ℕ)^317)^p := Nat.pow_le_pow_left (by decide) _
      _ = 2^(317*p) := by rw [pow_mul]
  have hth := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ht
  unfold parityScore
  dsimp [p] at hth
  omega

theorem unbounded_has_record {x : ℕ} (hx : 0 < x) (hu : HasUnboundedOrbit x) :
    ∃ a : ℕ, 0 < a ∧ HasUnboundedOrbit a ∧
      ∀ t : ℕ, 0 < t → 0 < parityScore t a := by
  obtain ⟨k,hk⟩ := growing_multiplier (B:=1) hx hu (by decide)
  obtain ⟨i,hi⟩ := exists_last_low x k
  have hle : parityScore i x ≤ 0 := (hi.2.1 0 (Nat.zero_le i)).trans
    (le_of_eq (parityScore_zero x))
  obtain ⟨n,hn⟩ := exists_collatzIterate_eq_shortcutIterate i x
  have he : HasUnboundedOrbit (shortcutStep^[i] x) := by
    rw [← hn]
    exact hasUnboundedOrbit_iterate hu n
  refine ⟨_,shortcut_pos hx i,he,fun t ht => ?_⟩
  by_cases h : i+t ≤ k
  · exact split_prefix_pos hi ht (by omega)
  have hg := hk (i+t) (by omega)
  rw [one_mul] at hg
  have hs := positive_score_of_growth hg
  rw [parityScore_add] at hs
  omega

theorem record_always_charged {a : ℕ} (ha : 0 < a) (hu : HasUnboundedOrbit a)
    (hp : ∀ t : ℕ, 0 < t → 0 < parityScore t a)
    (L : ℕ) {H : ℕ} (hh : a ≤ H) : 1 / (a : ℝ) ≤ recordPrice L H := by
  obtain ⟨y,t,ht⟩ := exits_of_unbounded hu L
  have he := ((exit_spec _ _ _ _).mp ht).2.1
  have hmem : a ∈ recordSet L H := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),record_spec.mpr
      ⟨ha,record_start_odd (hp 1 (by omega)),t,?_,fun j hj _ => hp j hj⟩⟩
    rwa [he]
  exact single_le_sum (f:=fun i : ℕ => 1/(i:ℝ)) (fun i _ => by positivity) hmem

theorem stay_of_record_price (h : SmallRecordPrice) : NoDivergentOrbit := by
  intro x hx
  change HasBoundedOrbit x
  by_contra hn
  obtain ⟨a,ha,hu,hp⟩ := unbounded_has_record hx
    ((hasUnboundedOrbit_iff_not_hasBoundedOrbit x).mpr hn)
  have hpos : 0 < 1 / (a : ℝ) := by positivity
  obtain ⟨L,H,hh,_,hr⟩ := h ((1 / (a : ℝ))/2) (by positivity) a
  have hge := record_always_charged ha hu hp L hh
  linarith

end CollatzConjecture.ATG.Hankel
