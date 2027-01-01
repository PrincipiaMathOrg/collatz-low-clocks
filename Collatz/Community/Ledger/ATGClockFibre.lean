import Collatz.Community.Ledger.ATGRecordPrice
import Collatz.Ledger.ShortcutOddCountMoment

/-!
# One interval for every start with the same endpoint and both clocks

The cost used here is the sum of inverse heights over the actual segment.
The short-clock bound uses only strictness. A local count for longer
words is a separate explicit hypothesis.
-/
namespace CollatzConjecture.ATG.Hankel
open Function Finset

noncomputable def clockCentre (d p y : ℕ) : ℝ := (2:ℝ)^d * y / 3^p

noncomputable def pathBill (d x : ℕ) : ℝ :=
  ∑ i ∈ range d, (1:ℝ)/(3*(shortcutStep^[i] x : ℝ))

def InClockFibre (d p y x : ℕ) : Prop :=
  0 < x ∧ shortcutStep^[d] x = y ∧ shortcutOddCount d x = p

def StrictTo (d x : ℕ) : Prop := ∀ i, 0 < i → i ≤ d → 0 < parityScore i x

theorem InClockFibre.score {d p y x : ℕ} (h : InClockFibre d p y x) :
    shortcutEndpointScore d x = clockCentre d p y := by
  rw [shortcutEndpointScore,h.2.1,h.2.2,clockCentre]

theorem InClockFibre.above {d p y x : ℕ} (h : InClockFibre d p y x) :
    (x:ℝ) ≤ clockCentre d p y := by
  rw [← h.score]
  have hh := shortcutEndpointScore_mono x (Nat.zero_le d)
  simpa [shortcutEndpointScore, shortcutOddCount] using hh

theorem InClockFibre.width {d p y x : ℕ} (h : InClockFibre d p y x) :
    clockCentre d p y - x ≤ clockCentre d p y * pathBill d x := by
  have hz : 0 ≤ clockCentre d p y := (Nat.cast_nonneg x).trans h.above
  conv_lhs => rw [← h.score, shortcutEndpointScore_eq_sum, add_sub_cancel_left]
  rw [pathBill,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hx : (0:ℝ) < shortcutStep^[i] x := by exact_mod_cast shortcut_pos h.1 i
  have hb : shortcutEndpointScore i x ≤ clockCentre d p y :=
    (shortcutEndpointScore_mono x (mem_range.mp hi).le).trans h.score.le
  split
  · positivity
  calc
    _ = shortcutEndpointScore i x * (1 / (3*(shortcutStep^[i] x : ℝ))) := by
      rw [shortcutEndpointScore, pow_succ]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (by positivity)

theorem clock_interval {d p y : ℕ} {S : Finset ℕ} {D : ℝ}
    (hs : ∀ x ∈ S, InClockFibre d p y x)
    (hb : ∀ x ∈ S, pathBill d x ≤ D) :
    ∀ x ∈ S, ∀ z ∈ S, (x:ℝ) - z ≤ clockCentre d p y * D := by
  intro x hx z hz
  have hp : 0 ≤ clockCentre d p y := (Nat.cast_nonneg x).trans (hs x hx).above
  exact le_trans (sub_le_sub (hs x hx).above (le_refl (z:ℝ)))
    ((hs z hz).width.trans (mul_le_mul_of_nonneg_left (hb z hz) hp))

theorem short_summand {K d i x : ℕ} (hd : d ≤ 5*K/3) (hi : i < d)
    (h : StrictTo d x) :
    (2:ℝ)^i / 3^(shortcutOddCount i x + 1) ≤ 2^(K/4+1) := by
  have hv : 2*i ≤ 3*(shortcutOddCount i x + 1) + 2*(K/4+1) := by
    by_cases hh : i = 0
    · omega
    have hp := h i (by omega) hi.le
    unfold parityScore at hp
    omega
  let n := shortcutOddCount i x + 1
  have hnat : (2^i : ℕ)^2 ≤ (3^n * 2^(K/4+1))^2 := by
    calc
      _ = 2^(2*i) := by rw [← pow_mul,mul_comm]
      _ ≤ 2^(3*n+2*(K/4+1)) := Nat.pow_le_pow_right (by decide) hv
      _ = (2^3)^n*(2^(K/4+1))^2 := by
        rw [pow_add, pow_mul, mul_comm 2 (K/4+1), pow_mul]
      _ ≤ (3^2)^n*(2^(K/4+1))^2 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) n)
      _ = _ := by rw [mul_pow,← pow_mul,← pow_mul,mul_comm 2 n,pow_mul 3 n 2]
  have hn : 2^i ≤ 3^n * 2^(K/4+1) := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hnat
  rw [div_le_iff₀ (by positivity),mul_comm]
  dsimp [n] at hn
  exact_mod_cast hn

theorem short_width {K d p y x : ℕ} (hd : d ≤ 5*K/3)
    (hf : InClockFibre d p y x) (h : StrictTo d x) :
    clockCentre d p y - x ≤ (16:ℝ) * 2^(K/2) := by
  rw [← hf.score, shortcutEndpointScore_eq_sum, add_sub_cancel_left]
  calc
    _ ≤ ∑ _i ∈ range d, (2:ℝ)^(K/4+1) := by
      refine sum_le_sum fun i hi => ?_
      split
      · positivity
      exact short_summand hd (mem_range.mp hi) h
    _ = (d:ℝ)*2^(K/4+1) := by simp
    _ ≤ _ := by
      have hl := Nat.lt_two_pow_self (n:=K/4)
      have hd' : d ≤ 8*2^(K/4) := by omega
      have hp : d*2^(K/4+1) ≤ 16*2^(K/2) := by
        calc
          _ ≤ 8*2^(K/4)*2^(K/4+1) := Nat.mul_le_mul_right _ hd'
          _ = 16*2^(K/4+K/4) := by rw [pow_succ, pow_add]; ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      exact_mod_cast hp

def LocalRecordCount (K C : ℕ) : Prop :=
  ∀ S : Finset ℕ, (∀ x ∈ S, ∀ z ∈ S, x < z + 2^K) →
    (∀ x ∈ S, StrictTo (5*K/3) x) → S.card ≤ C

theorem short_card {K d p y : ℕ} {S : Finset ℕ}
    (hd : d ≤ 5*K/3) (hf : ∀ x ∈ S, InClockFibre d p y x)
    (hs : ∀ x ∈ S, StrictTo d x) : S.card ≤ 16*2^(K/2)+1 := by
  rcases S.eq_empty_or_nonempty with he|hn
  · simp [he]
  let z := S.min' hn
  have hz : z ∈ S := S.min'_mem hn
  have hsub : S ⊆ Icc z (z + 16*2^(K/2)) := by
    intro x hx
    refine mem_Icc.mpr ⟨S.min'_le x hx,?_⟩
    have hw := short_width hd (hf z hz) (hs z hz)
    have ha := (hf x hx).above
    have hu : (x:ℝ) ≤ z + 16*2^(K/2) := by linarith
    exact_mod_cast hu
  have hc := card_le_card hsub
  rw [Nat.card_Icc] at hc
  omega

theorem strict_clock_card {K C d p y : ℕ} {S : Finset ℕ} {D : ℝ}
    (hm : LocalRecordCount K C) (hf : ∀ x ∈ S, InClockFibre d p y x)
    (hs : ∀ x ∈ S, StrictTo d x) (hb : ∀ x ∈ S, pathBill d x ≤ D)
    (hz : clockCentre d p y * D < 2^K) :
    S.card ≤ max C (16*2^(K/2)+1) := by
  by_cases ht : d ≤ 5*K/3
  · exact (short_card ht hf hs).trans (le_max_right _ _)
  apply le_trans _ (le_max_left _ _)
  apply hm S
  · intro x hx z hz'
    have h := (clock_interval hf hb x hx z hz').trans_lt hz
    have h' : (x:ℝ) < z + 2^K := by linarith
    exact_mod_cast h'
  intro x hx j hj hi
  exact hs x hx j hj (by omega)


end CollatzConjecture.ATG.Hankel

/-!
# A local count for a strict clock group, without a mixed moment assumption

Each word in the group lives in a single interval controlled by its
reciprocal cost. We bound the number of strict words using the complete
dyadic moment. The finite bound is expressed with integer exponents.
-/
namespace CollatzConjecture.ATG.Hankel
open Finset

theorem local_mod_inj {K : ℕ} {S : Finset ℕ} (hw : ∀ x ∈ S, ∀ z ∈ S, x < z + 2^K) :
    Set.InjOn (fun x => x % 2^K) (↑S : Set ℕ) := by
  intro x hx z hz he
  change x % 2^K = z % 2^K at he
  have hxz := hw x hx z hz
  have hzx := hw z hz x hx
  have ax := Nat.mod_add_div x (2^K)
  have az := Nat.mod_add_div z (2^K)
  rcases lt_trichotomy (x/2^K) (z/2^K) with h|h|h
  · have hh := Nat.mul_le_mul_left (2^K) (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hh
    omega
  · rw [he,h] at ax
    omega
  have hh := Nat.mul_le_mul_left (2^K) (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at hh
  omega

theorem local_record_moment {K : ℕ} {S : Finset ℕ}
    (hw : ∀ x ∈ S, ∀ z ∈ S, x < z + 2^K)
    (hs : ∀ x ∈ S, StrictTo K x) :
    (S.card : ℝ) * (12/7:ℝ)^((200*K+316)/317) ≤ (19/7:ℝ)^K := by
  let a : ℝ := 12/7
  have ha : 1 ≤ a := by norm_num [a]
  let A := S.image (fun x => x % 2^K)
  have hsub : A ⊆ range (2^K) := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (Nat.mod_lt _ (by positivity))
  calc
    _ = ∑ _x ∈ S, a^((200*K+316)/317) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ S, a^shortcutOddCount K x := by
      refine sum_le_sum fun x hx => pow_le_pow_right₀ ha ?_
      by_cases hK : K = 0
      · simp [hK]
      have hh := hs x hx K (by omega) le_rfl
      unfold parityScore at hh
      omega
    _ = ∑ x ∈ A, a^shortcutOddCount K x := by
      unfold A
      rw [sum_image (local_mod_inj hw)]
      simp only [shortcutOddCount_mod_pow]
    _ ≤ ∑ x ∈ range (2^K), a^shortcutOddCount K x :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg (by linarith) _)
    _ = _ := by
      have eq := sum_shortcutOddCount_pow_dyadic a K 1
      rw [mul_one,one_smul,show 1+a=(19/7:ℝ) by norm_num [a]] at eq
      exact eq

set_option exponentiation.threshold 6500 in
set_option maxHeartbeats 1200000 in
theorem tilt_power_comparison :
    (19/7:ℝ)^6340 ≤ 2^6023*(12/7:ℝ)^4000 := by
  have h : (19:ℕ)^6340 * 7^4000 ≤ 2^6023 * 12^4000 * 7^6340 := by decide
  rw [div_pow, div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

theorem local_record_power {K : ℕ} {S : Finset ℕ}
    (hw : ∀ x ∈ S, ∀ z ∈ S, x < z + 2^K)
    (hs : ∀ x ∈ S, StrictTo K x) :
    S.card^6340 ≤ 2^(6023*K) := by
  have he := pow_le_pow_left₀ (by positivity) (local_record_moment hw hs) 6340
  rw [mul_pow,← pow_mul,← pow_mul, mul_comm K 6340] at he
  have hi := pow_le_pow_left₀ (by positivity) tilt_power_comparison K
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul] at hi
  have hh : (S.card : ℝ)^6340 ≤ 2^(6023*K) := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (12/7:ℝ)^(4000*K))
    refine le_trans ?_ (he.trans hi)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  exact_mod_cast hh


set_option exponentiation.threshold 6500 in
theorem strict_fibre_power {K d p y : ℕ} {S : Finset ℕ} {D : ℝ}
    (hf : ∀ x ∈ S, InClockFibre d p y x)
    (hs : ∀ x ∈ S, StrictTo d x) (hb : ∀ x ∈ S, pathBill d x ≤ D)
    (hz : clockCentre d p y * D < 2^K) :
    S.card^20 ≤ 17^20 * 2^(19*K) := by
  by_cases ht : d ≤ 5*K/3
  · have hcard : S.card ≤ 17*2^(K/2) := by
      have hp : 0 < (2:ℕ)^(K/2) := by positivity
      have hc := short_card ht hf hs
      omega
    apply le_trans (Nat.pow_le_pow_left hcard 20)
    rw [mul_pow,← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have hw : ∀ x ∈ S, ∀ z ∈ S, x < z + 2^K := by
    intro x hx z hz'
    have h := (clock_interval hf hb x hx z hz').trans_lt hz
    have h' : (x:ℝ) < z + 2^K := by linarith
    exact_mod_cast h'
  have hc := local_record_power hw (fun x hx j hj hi => hs x hx j hj (by omega))
  have h : S.card^20 ≤ 2^(19*K) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 317 ≠ 0)).mp
    rw [← pow_mul,← pow_mul,show 19*K*317=6023*K by omega]
    exact hc
  exact h.trans (Nat.le_mul_of_pos_left _ (by positivity))

end CollatzConjecture.ATG.Hankel

/-!
# Squared prices of groups of strict origins

Square the price after grouping. Small sums of squares suffice for the
official boundedness step, for any assignment of a tag to each record.
-/
namespace CollatzConjecture.ATG.Hankel
open Function Finset

abbrev ExitTag := ℕ × ℕ × ℕ × ℕ

def clockTag (band time : ℕ → ℕ) (a : ℕ) : ExitTag :=
  (band a, time a, shortcutOddCount (time a) a, shortcutStep^[time a] a)

noncomputable def groupPrice (L X : ℕ) (tag : ℕ → ExitTag) (g : ExitTag) : ℝ :=
  ∑ a ∈ (recordSet L X).filter (fun a => tag a = g), (1:ℝ)/a

noncomputable def groupEnergy (L X : ℕ) (tag : ℕ → ExitTag) : ℝ :=
  ∑ g ∈ (recordSet L X).image tag, (groupPrice L X tag g)^2

theorem record_price_sq_le_groups {L H X : ℕ} (hh : H ≤ X) (tag : ℕ → ExitTag) :
    (recordPrice L H)^2 ≤ ((recordSet L H).card : ℝ) * groupEnergy L X tag := by
  have hsub : recordSet L H ⊆ recordSet L X := by
    intro a ha
    obtain ⟨h,g⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp h) (by omega)),g⟩
  let G := (recordSet L H).image tag
  have hs : G ⊆ (recordSet L X).image tag := image_mono tag hsub
  have hcard : (G.card : ℝ) ≤ ((recordSet L H).card : ℝ) := by
    exact_mod_cast (card_image_le (s := recordSet L H) (f := tag))
  have he : recordPrice L H ≤ ∑ g ∈ G, groupPrice L X tag g := by
    have hmap : ∀ i ∈ recordSet L H, tag i ∈ G := fun i hi => mem_image_of_mem tag hi
    unfold recordPrice
    rw [← sum_fiberwise_of_maps_to hmap (fun i : ℕ => (1:ℝ)/i)]
    apply sum_le_sum
    intro g _
    exact sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter _ hsub) (fun i _ _ => by positivity)
  have hh' : 0 ≤ recordPrice L H := by unfold recordPrice; positivity
  have hcs := sum_mul_sq_le_sq_mul_sq G (fun _ => (1:ℝ)) (groupPrice L X tag)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  apply le_trans (pow_le_pow_left₀ hh' he 2)
  apply le_trans hcs
  exact mul_le_mul hcard (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => sq_nonneg _))
    (by positivity) (by positivity)

def SmallGroupEnergy : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ L X : ℕ, ∃ tag : ℕ → ExitTag,
    M ≤ X ∧ X ≤ L ∧ groupEnergy L X tag ≤ ε

theorem price_of_small_group_energy (h : SmallGroupEnergy) : SmallRecordPrice := by
  intro ε hp M
  have hM : 0 < (M : ℝ)+1 := by positivity
  obtain ⟨L,X,tag,hx,hl,he⟩ := h (ε^2 / (M+1:ℝ)) (by positivity) M
  refine ⟨L,M,le_rfl,hx.trans hl,?_⟩
  have hcard : ((recordSet L M).card : ℝ) ≤ (M:ℝ)+1 := by
    have hc : (recordSet L M).card ≤ M+1 := by
      simpa [recordSet] using card_le_card (filter_subset (fun a => fullRecord L a = true) (range (M+1)))
    exact_mod_cast hc
  have hv : (recordPrice L M)^2 ≤ ε^2 := by
    calc
      _ ≤ _ := record_price_sq_le_groups (L:=L) hx tag
      _ ≤ ((M:ℝ)+1) * (ε^2 / ((M:ℝ)+1)) :=
        mul_le_mul hcard he (by unfold groupEnergy; positivity) hM.le
      _ = ε^2 := by field_simp
  nlinarith

theorem stay_of_small_group_energy (h : SmallGroupEnergy) : NoDivergentOrbit :=
  stay_of_record_price (price_of_small_group_energy h)

end CollatzConjecture.ATG.Hankel
