import Collatz.Community.Ledger.ATGHankel
import Collatz.Ledger.MazurPredecessorDensity
import Collatz.Ledger.BoundedOrbitDensity

/-!
# Relative error for the all-ones approximation

The squared Frobenius error counts pairs, including repeated occurrences
of the same failed input in a Hankel window. This finite argument moves
small failed starts into the octave without a logarithmic loss.
-/
namespace CollatzConjecture.ATG.Hankel
open Finset

def failures (b : ℕ → Bool) (X : ℕ) : Finset ℕ :=
  (range X).filter (fun i => b (X+i) = false)

def errors (b : ℕ → Bool) (X : ℕ) : Finset (ℕ × ℕ) :=
  ((range X) ×ˢ (range (X/32))).filter (fun ij => b (X+ij.1+ij.2) = false)

theorem trim_left (b : ℕ → Bool) {X B : ℕ} (hb : B ≤ X/32) :
    B * (failures b X).card ≤ B^2 + (errors b X).card := by
  let s := failures b X
  have hlo : (s.filter (fun i => i < B)).card ≤ B := by
    conv_rhs => rw [← card_range B]
    exact card_le_card fun _ hi => mem_range.mpr (mem_filter.mp hi).2
  let t := s.filter (fun i => ¬ i < B)
  have hhi : B * t.card ≤ (errors b X).card := by
    rw [← card_range B, ← card_product]
    apply card_le_card_of_injOn (fun ji => (ji.2-ji.1, ji.1))
    · rintro ⟨j,i⟩ h
      obtain ⟨hj,hi⟩ := mem_product.mp h
      have hj' : j < B := mem_range.mp hj
      obtain ⟨hf,hb'⟩ := mem_filter.mp hi
      obtain ⟨hx,he⟩ := mem_filter.mp hf
      have hx' : i < X := mem_range.mp hx
      apply mem_filter.mpr
      constructor
      · exact mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),mem_range.mpr (by dsimp; omega)⟩
      · change b (X+(i-j)+j) = false
        change b (X+i) = false at he
        change ¬i < B at hb'
        rwa [show X+(i-j)+j = X+i by omega]
    · rintro ⟨j,i⟩ h ⟨j',i'⟩ h' he
      simp only [mem_coe, t, mem_product, mem_range, mem_filter] at h h'
      simp only [Prod.mk.injEq] at he ⊢
      omega
  have ht := card_filter_add_card_filter_not (s := s) (fun i => i < B)
  change B * s.card ≤ _
  rw [← ht, Nat.mul_add, pow_two]
  exact Nat.add_le_add (Nat.mul_le_mul_left B hlo) hhi

open scoped Classical in
noncomputable def liftTime (X y : ℕ) : ℕ :=
  if h : ∃ t : ℕ, X ≤ 2^t * y then Nat.find h else 0

theorem liftTime_spec (b : ℕ → Bool) {X y K : ℕ}
    (hd : ∀ z, 0 < z → z < X → b (2*z) = b z)
    (hy : 0 < y) (hx : y ≤ X) (hk : X < K*y) (hbad : b y = false) :
    liftTime X y < K ∧ X ≤ 2^liftTime X y * y ∧
      2^liftTime X y * y < 2*X ∧ b (2^liftTime X y * y) = false := by
  have hk0 : 0 < K := Nat.pos_of_mul_pos_right (by omega : 0 < K*y)
  have hk1 : K ≤ 2^(K-1) := by
    have := Nat.lt_two_pow_self (n := K-1)
    omega
  have ht : X ≤ 2^(K-1)*y := le_trans hk.le (Nat.mul_le_mul_right _ hk1)
  have h : ∃ t : ℕ, X ≤ 2^t * y := ⟨K-1,ht⟩
  rw [liftTime, dite_eq_left h]
  refine ⟨lt_of_le_of_lt (Nat.find_min' h ht) (by omega), Nat.find_spec h, ?_, ?_⟩
  · cases e : Nat.find h with
    | zero => simp only [pow_zero,one_mul]; omega
    | succ j =>
      have hj : 2^j*y < X := lt_of_not_ge (Nat.find_min h (show j < Nat.find h by omega))
      rw [pow_succ',mul_assoc]
      omega
  · suffices ∀ i, i ≤ Nat.find h → b (2^i*y) = false from this _ le_rfl
    intro i
    induction i with
    | zero => intro _; simpa using hbad
    | succ i ih =>
      intro hi
      have hi' : 2^i*y < X := lt_of_not_ge (Nat.find_min h hi)
      rw [pow_succ',mul_assoc,hd _ (by positivity) hi']
      exact ih (by omega)

theorem lift_count (b : ℕ → Bool) {X K : ℕ} (hk : 0 < K)
    (hd : ∀ z, 0 < z → z < X → b (2*z) = b z)
    (s : Finset ℕ) (hs : ∀ j ∈ s, j < X ∧ b (j+1) = false) :
    s.card ≤ X/K + K * (failures b X).card := by
  have hlo : (s.filter (fun j => K*(j+1) ≤ X)).card ≤ X/K := by
    rw [← card_range (X/K)]
    apply card_le_card
    intro j hj
    apply mem_range.mpr
    apply (Nat.le_div_iff_mul_le hk).mpr
    rw [mul_comm]
    exact (mem_filter.mp hj).2
  let t := s.filter (fun j => ¬K*(j+1) ≤ X)
  have spec : ∀ j ∈ t, liftTime X (j+1) < K ∧ X ≤ 2^liftTime X (j+1) * (j+1) ∧
      2^liftTime X (j+1) * (j+1) < 2*X ∧ b (2^liftTime X (j+1) * (j+1)) = false := by
    intro j hj
    obtain ⟨hs',he⟩ := mem_filter.mp hj
    obtain ⟨h1,h2⟩ := hs j hs'
    exact liftTime_spec b hd (by omega) h1 (by omega) h2
  have hhi : t.card ≤ K * (failures b X).card := by
    rw [← card_range K, ← card_product]
    apply card_le_card_of_injOn (fun j =>
      (liftTime X (j+1),2^liftTime X (j+1) * (j+1)-X))
    · intro j hj
      obtain ⟨ha,hb,hc,hf⟩ := spec j hj
      apply mem_product.mpr
      refine ⟨mem_range.mpr ha,mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega), ?_⟩⟩
      dsimp
      rwa [Nat.add_sub_of_le hb]
    · intro i hi j hj h
      have hi' := (spec i hi).2.1
      have hj' := (spec j hj).2.1
      obtain ⟨he,hf⟩ := Prod.mk.inj h
      rw [he] at hi' hf
      have : 2^liftTime X (j+1)*(i+1) = 2^liftTime X (j+1)*(j+1) := by omega
      exact Nat.add_right_cancel (Nat.mul_left_cancel (by positivity) this)
  rw [← card_filter_add_card_filter_not (s := s) (fun j => K*(j+1) ≤ X)]
  exact Nat.add_le_add hlo hhi

/-- Every failed input in the prefix costs error in the overlapping window.
K may be large but remains fixed as X grows. -/
theorem fail_rate (b : ℕ → Bool) {X K : ℕ} (hk : 32 ≤ K) (hx : K^2 ≤ X)
    (hd : ∀ z, 0 < z → z < X → b (2*z) = b z)
    (s : Finset ℕ) (hs : ∀ j ∈ s, j < X ∧ b (j+1) = false)
    (he : 4*K^4 * (errors b X).card ≤ X^2) :
    K*s.card ≤ 3*X := by
  let B := X / (K^2)
  have hk0 : 0 < K := by omega
  have h2 : 0 < K^2 := by positivity
  have hb0 : 0 < B := Nat.div_pos hx h2
  have hb : B ≤ X/32 := Nat.div_le_div_left (by nlinarith) (by decide)
  have hB : K^2 * B ≤ X := Nat.mul_div_le X _
  have hX : X ≤ 2*K^2*B := by
    have h1 : X < K^2*(B+1) := Nat.lt_mul_div_succ X h2
    have h2 := Nat.mul_le_mul_left (K^2) (show B+1 ≤ 2*B by omega)
    nlinarith
  have he' : (errors b X).card ≤ B^2 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 4*K^4)
    calc
      _ ≤ X^2 := he
      _ ≤ (2*K^2*B)^2 := Nat.pow_le_pow_left hX _
      _ = _ := by ring
  have htrim := trim_left b hb
  have hf : (failures b X).card ≤ 2*B := by
    apply Nat.le_of_mul_le_mul_left _ hb0
    nlinarith
  have hcard := lift_count b hk0 hd s hs
  calc
    _ ≤ K*(X/K + K*(2*B)) := Nat.mul_le_mul_left _ (hcard.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left K hf) _))
    _ = K*(X/K) + 2*(K^2*B) := by ring
    _ ≤ _ := by have := Nat.mul_div_le X K; omega

/-- Squared Frobenius error can be relatively arbitrarily small
along a cofinal sequence of windows. -/
def SmallOnesError (b : ℕ → ℕ → Bool) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ X, M ≤ X ∧
    ((errors (b X) X).card : ℝ) ≤ ε * X * ((X/32 : ℕ) : ℝ)

/-- A uniform comparison with any failed fraction δ. -/
theorem relative_contradiction {δ : ℝ} {K X : ℕ}
    (hk : 32 ≤ K) (hkδ : 3 < (K : ℝ)*δ) (hx : K^2 ≤ X)
    (b : ℕ → Bool) (hd : ∀ z, 0 < z → z < X → b (2*z) = b z)
    (s : Finset ℕ) (hs : ∀ j ∈ s, j < X ∧ b (j+1) = false)
    (hm : δ ≤ (s.card : ℝ) / X)
    (he : ((errors b X).card : ℝ) ≤ (1 / (4*(K : ℝ)^4)) * X * ((X/32 : ℕ) : ℝ)) :
    False := by
  have hk' : 0 < K := by omega
  have hx' : 0 < (X : ℝ) := by exact_mod_cast lt_of_lt_of_le (by positivity : 0 < K^2) hx
  have hN : ((X/32 : ℕ) : ℝ) ≤ X := by exact_mod_cast Nat.div_le_self X 32
  have hε := he.trans (mul_le_mul_of_nonneg_left hN (by positivity))
  have hn : 4*K^4 * (errors b X).card ≤ X^2 := by
    have hd' : 0 < 4*(K : ℝ)^4 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hε hd'.le
    have he' : 4*(K : ℝ)^4 * (1/(4*(K : ℝ)^4) * X * X) = (X : ℝ)^2 := by field_simp
    rw [he'] at hmul
    exact_mod_cast hmul
  have hh : (K : ℝ) * s.card ≤ 3 * (X : ℝ) := by
    exact_mod_cast fail_rate b hk hx hd s hs hn
  have h1 := mul_le_mul_of_nonneg_left ((le_div_iff₀ hx').mp hm) (Nat.cast_nonneg K)
  have h2 := mul_lt_mul_of_pos_right hkδ hx'
  linarith

theorem pick_K {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℕ, 32 ≤ K ∧ 3 < (K : ℝ)*δ := by
  obtain ⟨k,hk⟩ := exists_nat_gt (3/δ)
  refine ⟨k+32, by omega, (div_lt_iff₀ hδ).mp ?_⟩
  push_cast
  linarith

end CollatzConjecture.ATG.Hankel

/-!
# The rank-one alternative with the formal positive predecessor theorem

For the stay bit one can choose the cap at each scale. For the cycle bit
the unconditional argument here requires arbitrarily high caps at each
chosen scale. It does not assume any claim concerning entrance times.
-/
namespace CollatzConjecture.ATG.Hankel
open Finset Function

def RelativeAt (b : ℕ → Bool) (X : ℕ) (ε : ℝ) : Prop :=
  ((errors b X).card : ℝ) ≤ ε * X * ((X/32 : ℕ) : ℝ)

def RelativeStay : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ M, ∃ X L : ℕ, M ≤ X ∧ 3*X ≤ L ∧ RelativeAt (stayBit L) X ε

def RelativeCycle : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ M, ∃ X : ℕ, M ≤ X ∧
    ∀ B : ℕ, ∃ L : ℕ, B ≤ L ∧ RelativeAt (cycleBit L) X ε

/-- A positive prefix mass and doubling contradict the proposed relative error. -/
theorem exclude_prefix {P : ℕ → Prop} {δ : ℝ} {K X : ℕ}
    (hk : 32 ≤ K) (hK : 3 < (K : ℝ)*δ) (hx : K^2 ≤ X)
    (b : ℕ → Bool)
    (hstep : ∀ n, 0 < n → n ≤ 2*X → b n = b (shortcutStep n))
    (hm : δ ≤ positiveStartsFraction P X)
    (hp : ∀ n, 0 < n → n ≤ X → P n → b n = false)
    (he : RelativeAt b X (1 / (4*(K : ℝ)^4))) : False := by
  classical
  let s := (range X).filter fun j => P (j+1)
  have hd : ∀ z, 0 < z → z < X → b (2*z) = b z := by
    intro z hz hz'
    rw [hstep (2*z) (by omega) (by omega), shortcutStep,
      ite_eq_left (show Even (2*z) by exact ⟨z, by omega⟩),Nat.mul_div_cancel_left _ (by omega)]
  apply relative_contradiction hk hK hx b hd s _ hm he
  intro j hj
  obtain ⟨h1,h2⟩ := mem_filter.mp hj
  have h3 := mem_range.mp h1
  exact ⟨h3,hp (j+1) (by omega) h3 h2⟩

theorem stay_of_relative (h : RelativeStay) : NoDivergentOrbit := by
  intro n hn
  change HasBoundedOrbit n
  by_contra hu
  have hd := (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).mpr hu
  obtain ⟨δ,hδ,M,hm⟩ :=
    unboundedOrbitFraction_eventually_lower_bound positiveUnitPredecessorMass_fromMazur hn hd
  obtain ⟨K,hk,hK⟩ := pick_K hδ
  have hk0 : 0 < K := by omega
  obtain ⟨X,L,hx,hl,he⟩ := h (1 / (4*(K : ℝ)^4)) (by positivity) (M+K^2)
  refine exclude_prefix (P := HasUnboundedOrbit) hk hK (by omega) (stayBit L)
    (fun i hi hi' => stay_internal L i hi (by omega)) (hm X (by omega)) ?_ he
  intro i hi _ hfail
  by_contra! htrue
  have hb := (stay_spec L hi).mp (by simpa using htrue)
  obtain ⟨j,hj⟩ := hfail (2*L)
  obtain ⟨a,ha|ha⟩ := compare_steps i j <;> have := hb a <;> omega

theorem direct_of_relative (h : SmallOnesError (fun _ => reachesBit)) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  apply open_steps_of_collatz
  intro n hn
  change ReachesOne n
  by_contra hb
  obtain ⟨δ,hδ,M,hm⟩ :=
    badStartFraction_eventually_lower_bound positiveUnitPredecessorMass_fromMazur hn hb
  obtain ⟨K,hk,hK⟩ := pick_K hδ
  have hk0 : 0 < K := by omega
  obtain ⟨X,hx,he⟩ := h (1 / (4*(K : ℝ)^4)) (by positivity) (M+K^2)
  refine exclude_prefix (P := fun i => ¬ ReachesOne i) hk hK (by omega) reachesBit
    (fun i _ _ => reaches_shortcut i) (hm X (by omega)) ?_ he
  intro i _ _ hi
  change ¬ ∃ j, collatzStep^[j] i = 1 at hi
  simpa [reachesBit] using hi


def boundedBad (n : ℕ) : Prop := HasBoundedOrbit n ∧ ¬ReachesOne n

theorem boundedBad_mono {x y : ℕ} (hy : boundedBad y) (h : reachesTarget y x) :
    boundedBad x := by
  obtain ⟨k,hk⟩ := h
  refine ⟨?_,fun hr => hy.2 (hk ▸ (reachesOne_iff_iterate k x).mpr hr)⟩
  obtain ⟨B,hb⟩ := hy.1
  refine ⟨B + ∑ j ∈ range k, collatzStep^[j] x, fun t => ?_⟩
  by_cases ht : t < k
  · exact le_trans (Finset.single_le_sum (f := fun i => collatzStep^[i] x)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr ht)) (by omega)
  · have he : collatzStep^[t] x = collatzStep^[t-k] y := by
      rw [← hk, ← iterate_add_apply,Nat.sub_add_cancel (by omega : k ≤ t)]
    rw [he]
    exact (hb _).trans (by omega)

theorem boundedBad_density {n : ℕ} (hn : 0 < n) (hb : boundedBad n) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M, ∀ X ≥ M, δ ≤ positiveStartsFraction boundedBad X := by
  obtain ⟨δ,hδ,J,M,hm⟩ :=
    late_predecessorFraction_uniform_lower_bound positiveUnitPredecessorMass_fromMazur hn
  have hj : boundedBad (collatzStep^[J] n) := by
    obtain ⟨B,hB⟩ := hb.1
    exact ⟨⟨B,fun t => by rw [← iterate_add_apply]; exact hB _⟩,
      fun h => hb.2 ((reachesOne_iff_iterate J n).mp h)⟩
  refine ⟨δ,hδ,M,fun X hx => ?_⟩
  exact (hm J le_rfl X hx).trans
    (positiveStartsFraction_mono (fun _ h => boundedBad_mono hj h) X)

theorem capture_prefix (X : ℕ) :
    ∃ B : ℕ, ∀ L ≥ B, ∀ n, 0 < n → n ≤ X → boundedBad n → cycleBit L n = false := by
  induction X with
  | zero => exact ⟨0,by intros; omega⟩
  | succ X ih =>
    obtain ⟨B,hB⟩ := ih
    by_cases h : boundedBad (X+1)
    · obtain ⟨C,hC⟩ := h.1
      refine ⟨B+C,fun L hL n hn hx hb => ?_⟩
      by_cases hi : n ≤ X
      · exact hB L (by omega) n hn hi hb
      have : n = X+1 := by omega
      subst n
      refine (cycle_spec L hn).mpr ?_
      intro i
      obtain ⟨j,hj⟩ := exists_collatzIterate_eq_shortcutIterate i (X+1)
      rw [← hj]
      exact ⟨(hC j).trans (by omega), fun e => h.2 ⟨j,e⟩⟩
    · exact ⟨B,fun L hL n hn hx hb => hB L hL n hn (by
        by_contra! he
        exact h ((show n = X+1 by omega) ▸ hb)) hb⟩

theorem no_bounded_bad_of_relative (h : RelativeCycle) {n : ℕ} (hn : 0 < n) :
    ¬boundedBad n := by
  intro hb
  obtain ⟨δ,hδ,M,hm⟩ := boundedBad_density hn hb
  obtain ⟨K,hk,hK⟩ := pick_K hδ
  have hk0 : 0 < K := by omega
  obtain ⟨X,hx,he⟩ := h (1 / (4*(K : ℝ)^4)) (by positivity) (M+K^2)
  obtain ⟨B,hB⟩ := capture_prefix X
  obtain ⟨L,hL,herr⟩ := he (B + 3*X)
  exact exclude_prefix hk hK (by omega) (cycleBit L)
    (fun i hi hi' => cycle_internal L i hi (by omega)) (hm X (by omega))
    (hB L (by omega)) herr

theorem cycle_of_relative (h : RelativeCycle) : NoNontrivialCycle := by
  intro n p hn hp he
  let B := ∑ j ∈ Finset.range p, collatzStep^[j] n
  have hB : ∀ j, collatzStep^[j] n ≤ B := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases h : j < p
      · exact Finset.single_le_sum (f := fun j => collatzStep^[j] n)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h)
      have eh : collatzStep^[j-p+p] n = collatzStep^[j-p] n := by
        rw [iterate_add_apply,he]
      rw [Nat.sub_add_cancel (by omega : p ≤ j)] at eh
      rw [eh]
      exact ih _ (by omega)
  have hreach : ReachesOne n := by
    by_contra hb
    exact no_bounded_bad_of_relative h hn ⟨⟨B,hB⟩,hb⟩
  obtain ⟨j,hj⟩ := hreach
  have hpt : IsPeriodicPt collatzStep p n := he
  have hjp : collatzStep^[p*j] n = n := (hpt.mul_const j).eq
  have hle : j ≤ p*j := Nat.le_mul_of_pos_left j hp
  have htail : collatzStep^[p*j-j] 1 = n := by
    rw [← hj, ← iterate_add_apply, Nat.sub_add_cancel hle, hjp]
  rw [← htail]
  exact iterate_one_mem _

theorem errors_eq_normSq (b : ℕ → Bool) (X : ℕ) :
    ((errors b X).card : ℝ) =
    ∑ i : Fin X, ∑ j : Fin (X/32), (column (entries ℝ b) X (X/32) j i - 1)^2 := by
  rw [errors, ← Finset.sum_boole, Finset.sum_product]
  simp only [column, entries]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases b (X + i.val + j.val) <;> simp

end CollatzConjecture.ATG.Hankel
