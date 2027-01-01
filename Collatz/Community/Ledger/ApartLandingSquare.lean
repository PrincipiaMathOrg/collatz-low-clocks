import Collatz.Community.Ledger.ProgressionErasure
import Collatz.Community.Ledger.PairMergeRate
import Collatz.Community.Ledger.FirstEntranceSquare
import Collatz.Community.Ledger.SingleProgression

/-
Prepared for the Principia Collatz project by Fabian Franz with OpenAI ChatGPT.
SPDX-License-Identifier: Apache-2.0

Uses Collatz from the low clocks (Hou, Kolpakov, Kudeba, Shakov,
Ullrich and contributors), the project's port of Lech Mazur's work,
and community modules by jtsonis, uimspeedrun and fabianfranz.
See the upstream NOTICE and CITATION.cff. Adaptations are identified
below. No assertion of either open Collatz step.
-/

/-!
# First-landing multiplicities for unequal landings in the original octave

The square part of Anton Shakov n-4f04f92c49 for the sample of n-a9bd8a5d1a.
Follows the erasure strategy of Eric Hou n-a8a4989b01, with a much smaller
linear prefix and the finite ProgressionErasure comparison.

* apart_first_square. For all sufficiently large k, take any subset of
  [2^k,2^(k+1)) on which both original arms x and 3x+2 have unequal
  first landings strictly below K, with K<=2^(k/2). On one chosen arm
  (or 3x or 3x+1) require a first landing f strictly below H by 6k,
  k^100<=H<=2^(k/2). Then k H sum_y w_y^2 <= C (2^k)^2 for an absolute
  constant C, counting all original rows, with w_y=entryCount S f y.
* campaign_square instantiates the result with U=floor(k^(1/4)).
  Take K=2^U, with both landings by 5k. Count either landing, or use
  the first entry at or below k^100 from B's first landing on any
  subset where this takes at most k more steps. Both orders together.

An unequal first landing precludes any meeting on a short low-bit
prefix. PairMergeRate prices all unpaired prefixes. Apply erasure
on single arms, testing the actual first-landing multiplicity.
FirstEntranceSquare gives a dual bound on the full comparison intervals
and a peak bound on the original rows. The prefix length is a fixed
positive fraction depending on power 3. No practical constant is claimed.

This does not estimate the number of bad restart sites, prove the
signed block bound, or close either of the two open Collatz steps.
-/

namespace CollatzConjecture.Ceiling.ApartLandingSquare
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw ProgressionErasure PairMergeRate PassageCount FirstEntranceSquare SingleProgression
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

def ferryDue (H D x : ℕ) := ∃ y, ∃ i ≤ D, DropsBelow H i x y

noncomputable def ferryVal (H D x : ℕ) : ℕ :=
  if e : ferryDue H D x then Classical.choose e else 0

noncomputable def ferryPay (H D : ℕ) (w : ℕ → ℝ) (x : ℕ) : ℝ :=
  if ferryDue H D x then w (ferryVal H D x) else 0

lemma ferryDue.drop (a : ferryDue H D x) :
    ∃ i ≤ D, DropsBelow H i x (ferryVal H D x) := by
  rw [ferryVal,dite_eq_left a]
  exact Classical.choose_spec a

lemma ferry_value (e : DropsBelow H i x y) (a : i ≤ D) :
    ferryVal H D x = y := by
  obtain ⟨j,_,b⟩ := ferryDue.drop (show ferryDue H D x from ⟨y,i,a,e⟩)
  have he : i=j := by
    rcases lt_trichotomy i j with u|u|u
    · have h := b.2.2 i u
      rw [e.1] at h
      exact False.elim (e.2.1.not_ge h)
    · exact u
    · have h := e.2.2 j u
      rw [b.1] at h
      exact False.elim (b.2.1.not_ge h)
  exact b.1.symm.trans (he ▸ e.1)

lemma ferry_pay (w : ℕ → ℝ) (e : DropsBelow H i x y) (a : i ≤ D) :
    ferryPay H D w x = w y := by
  rw [ferryPay,ite_eq_left (show ferryDue H D x from ⟨y,i,a,e⟩),ferry_value e a]

lemma ferry_pos (hw : ∀ y, 0 ≤ w y) (H D x : ℕ) : 0 ≤ ferryPay H D w x := by
  unfold ferryPay
  split
  · exact hw _
  · exact le_rfl

lemma ferry_bound (hw : ∀ y, w y ≤ W) (hW : 0 ≤ W) (H D x : ℕ) :
    ferryPay H D w x ≤ W := by
  unfold ferryPay
  split
  · exact hw _
  · exact hW

theorem ferry_before (hx : 2^t*H ≤ x) (hi : i ≤ t) : H ≤ T^[i] x := by
  have hh : 2^i*H ≤ 2^t*H := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hi)
  have hu : x ≤ 2^i*T^[i] x := by
    change x ≤ 2^i*shortcutStep^[i] x
    rw [← intercept_sum]
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_left _ _)
  exact Nat.le_of_mul_le_mul_left (hh.trans (hx.trans hu)) (by positivity)

lemma ferry_late (e : DropsBelow H i x y) (hx : 2^t*H ≤ x) :
    DropsBelow H (i-t) (T^[t] x) y := by
  have hi : t ≤ i := le_of_not_gt fun h =>
    e.2.1.not_ge (e.1 ▸ ferry_before hx h.le)
  refine ⟨by rw [← Function.iterate_add_apply,Nat.sub_add_cancel hi,e.1],e.2.1,fun j hj => ?_⟩
  rw [← Function.iterate_add_apply]
  exact e.2.2 _ (by omega)

lemma ferry_early (e : DropsBelow H i (T^[t] x) y) (hx : 2^t*H ≤ x) :
    DropsBelow H (i+t) x y := by
  refine ⟨by rw [Function.iterate_add_apply,e.1],e.2.1,fun j hj => ?_⟩
  rcases le_total j t with h|h
  · exact ferry_before hx h
  have he := e.2.2 (j-t) (by omega)
  rwa [← Function.iterate_add_apply,Nat.sub_add_cancel h] at he

end CollatzConjecture.Ceiling.ApartLandingSquare

namespace CollatzConjecture.Ceiling.ApartLandingSquare
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw ProgressionErasure PairMergeRate PassageCount FirstEntranceSquare SingleProgression
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

noncomputable def ferryCost (H : ℕ) (w : ℕ → ℝ) : ℝ :=
  (H:ℝ)*(∑ y ∈ range H, w y ^ 2)

lemma ferry_count (S : Finset ℕ) (f : ℕ → ℕ) (y : ℕ) :
    0 ≤ entryCount S f y := by unfold entryCount; positivity

theorem ferry_read (e : EntryTable H N D S f) (w : ℕ → ℝ) :
    (∑ x ∈ S, (H:ℝ) * w (f x)) =
      (H:ℝ) * ∑ y ∈ range H, w y * entryCount S f y := by
  have he : ∀ x ∈ S, f x ∈ range H := by
    intro x hx
    obtain ⟨i,_,h⟩ := e.2.2.2 x hx
    exact mem_range.mpr h.2.1
  rw [← mul_sum,← sum_fiberwise_of_maps_to he (fun x => w (f x))]
  refine congrArg ((H:ℝ) * ·) (sum_congr rfl fun y _ => ?_)
  rw [entryCount,mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun x hx => congrArg w (mem_filter.mp hx).2

lemma ferry_self (e : EntryTable H N D S f) :
    ∑ x ∈ S, (H:ℝ) * entryCount S f (f x) = ferryCost H (entryCount S f) := by
  rw [ferry_read e,ferryCost]
  simp only [sq]

noncomputable def ferryRows (H D N : ℕ) :=
  (Ico N (2*N)).filter (ferryDue H D)

theorem ferry_table (hH : 0 < H) (hN : H ≤ N) (D : ℕ) :
    EntryTable H N D (ferryRows H D N) (ferryVal H D) :=
  ⟨hH,by omega,filter_subset _ _,fun _ hx => ferryDue.drop (mem_filter.mp hx).2⟩

theorem ferry_full_pay (hH : 0 < H) (hN : H ≤ N) (D : ℕ) (w : ℕ → ℝ) :
    (∑ x ∈ Ico N (2*N), ferryPay H D (fun y => (H:ℝ)*w y) x) =
    (H:ℝ)*∑ y ∈ range H, w y * entryCount (ferryRows H D N) (ferryVal H D) y := by
  rw [← ferry_read (ferry_table hH hN D),ferryRows,sum_filter]
  rfl

theorem ferry_test_shift (hw : ∀ y, 0 ≤ w y) (hx : 2^t*H ≤ x) (D : ℕ) :
    ferryPay H D w (T^[t] x) ≤ ferryPay H (D+t) w x := by
  by_cases e : ferryDue H D (T^[t] x)
  · obtain ⟨i,hi,h⟩ := e.drop
    rw [ferry_pay w (ferry_early h hx) (Nat.add_le_add_right hi t),ferryPay,ite_eq_left e]
  · rw [ferryPay,ite_eq_right e]
    exact ferry_pos hw _ _ _

end CollatzConjecture.Ceiling.ApartLandingSquare

namespace CollatzConjecture.Ceiling.ApartLandingSquare
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw ProgressionErasure PairMergeRate PassageCount FirstEntranceSquare SingleProgression
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

lemma ferry_cost_nn (H : ℕ) (w : ℕ → ℝ) : 0 ≤ ferryCost H w := by
  unfold ferryCost
  positivity

lemma ferry_product (H : ℕ) (w g : ℕ → ℝ) (P V : ℝ) :
    V * (2*P*((H:ℝ)*∑ y ∈ range H, w y*g y)) ≤
      V^2*ferryCost H w + P^2*ferryCost H g := by
  have hh (y : ℕ) : V*(2*P*((H:ℝ)*(w y*g y))) ≤
      V^2*((H:ℝ)*w y^2) + P^2*((H:ℝ)*g y^2) := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) H) (sq_nonneg (V*w y-P*g y))]
  unfold ferryCost
  simpa only [sum_add_distrib,← mul_sum] using sum_le_sum (s:=range H) (fun y _ => hh y)

/-- Dual form of the full-interval first-entrance square. The weight
may be chosen from the selected rows on a different interval. -/
theorem ferry_dual :
    ∃ B : ℝ, 0 < B ∧ ∀ h H n N t : ℕ, 151 ≤ h → 175*n+1 ≤ h → 2^(h-1) ≤ H →
      H ≤ 2^h → H ≤ N → ∀ (P : ℝ) (w : ℕ → ℝ),
      2*P*(∑ x ∈ Ico N (2*N), ferryPay H t (fun y => (H:ℝ)*w y) x) ≤
        (N:ℝ)*(ferryCost H w + B*(1+(t+1:ℝ)^2/2^(5*n))*P^2) := by
  obtain ⟨B,hB,h⟩ := first_entrance_square
  refine ⟨B,hB,?_⟩
  intro l H n N t hl hn hlo hhi hN P w
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hlo
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hH.trans_le hN
  let g := entryCount (ferryRows H t N) (ferryVal H t)
  have he : ferryCost H g ≤ B*(1+(t+1:ℝ)^2/2^(5*n))*N^2 :=
    h l H n N t hl hn hlo hhi _ _ (ferry_table hH hN t)
  rw [ferry_full_pay hH hN]
  apply le_of_mul_le_mul_left _ hN'
  refine (ferry_product H w g P N).trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (sq_nonneg P))).trans ?_
  exact le_of_eq (by ring)

end CollatzConjecture.Ceiling.ApartLandingSquare

namespace CollatzConjecture.Ceiling.ApartLandingSquare
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw ProgressionErasure PairMergeRate PassageCount FirstEntranceSquare SingleProgression
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

noncomputable def ferryObs (H D : ℕ) (w : ℕ → ℝ) (_j x : ℕ) :=
  ferryPay H D (fun y => (H:ℝ)*w y) x

lemma ferry_height (p t : ℕ) (hU : H ≤ U) : 2^t*H ≤ 3^p*(2^t*U) :=
  (Nat.mul_le_mul_left _ hU).trans (Nat.le_mul_of_pos_left _ (by positivity))

lemma ferry_shift_pay (hU : H ≤ U) (t p D : ℕ) (hw : ∀ y, 0 ≤ w y) :
    trackFull t p U U (ferryObs H D w) ≤
      ∑ x ∈ Ico (3^p*(2^t*U)) (2*(3^p*(2^t*U))),
        ferryPay H (D+t) (fun y => (H:ℝ)*w y) x := by
  rw [trackFull,show 3^p*(2^t*(U+U))=2*(3^p*(2^t*U)) by ring]
  refine sum_le_sum fun x hx => ?_
  exact ferry_test_shift (fun y => mul_nonneg (Nat.cast_nonneg H) (hw y))
    ((ferry_height p t hU).trans (mem_Ico.mp hx).1) D

theorem ferry_full :
    ∃ B : ℝ, 0 < B ∧ ∀ h H n U t p D : ℕ, 151 ≤ h → 175*n+1 ≤ h → 2^(h-1) ≤ H →
      H ≤ 2^h → H ≤ U → ∀ (P : ℝ), 0 ≤ P → ∀ w : ℕ → ℝ, (∀ y, 0 ≤ w y) →
      2*P*(trackFull t p U U (ferryObs H D w) / 3^p) ≤
        (2:ℝ)^t*U*(ferryCost H w + B*(1+(D+t+1:ℝ)^2/2^(5*n))*P^2) := by
  obtain ⟨B,hB,h⟩ := ferry_dual
  refine ⟨B,hB,?_⟩
  intro l H n U t p D hl hn hlo hhi hU P hp w hw
  have hN : H ≤ 3^p*(2^t*U) :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans (ferry_height p t hU)
  have he := (mul_le_mul_of_nonneg_left (ferry_shift_pay hU t p D hw)
    (show (0:ℝ) ≤ 2*P by positivity)).trans (h l H n _ (D+t) hl hn hlo hhi hN P w)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  push_cast at he
  exact he.trans_eq (by ring)

end CollatzConjecture.Ceiling.ApartLandingSquare

namespace CollatzConjecture.Ceiling.ApartLandingSquare
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw ProgressionErasure PairMergeRate PassageCount FirstEntranceSquare SingleProgression
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

noncomputable def ferryError (C : ℝ) (A t U : ℕ) :=
  C/(t:ℝ)^A + 20/U

theorem ferry_scale (A : ℕ) :
    ∃ (B : ℕ) (C : ℝ), 0 < B ∧ 0 < C ∧
    ∀ t p r U : ℕ, 0 < t → B*p ≤ t → 0 < U → r ≤ 3*3^p →
      ∀ W : ℝ, 0 < W → ∀ F : ℕ → ℕ → ℝ, (∀ j y, |F j y| ≤ W) →
        trackSum t p r U U F ≤ trackFull t p U U F / 3^p +
          (2:ℝ)^t*U*(W*ferryError C A t U) := by
  obtain ⟨B,C,hB,hC,h⟩ := track_erase A
  refine ⟨B,C,hB,hC,?_⟩
  intro t p r U ht hp hU hr W hW F hf
  have he := h t p r U U 3 ht hp hU (by decide) hr (fun j y => F j y / W) (by
    intro j y
    rw [abs_div,abs_of_pos hW,div_le_iff₀ hW,one_mul]
    exact hf _ _)
  have he1 : trackSum t p r U U (fun j y => F j y / W) = trackSum t p r U U F / W := by
    rw [trackSum,trackSum,sum_div]
  have he2 : trackFull t p U U (fun j y => F j y / W) = trackFull t p U U F / W := by
    rw [trackFull,trackFull,sum_div]
  rw [he1,he2,div_right_comm _ W,← sub_div] at he
  have hq := (div_le_iff₀ hW).mp ((le_abs_self _).trans he)
  rw [add_comm,← sub_le_iff_le_add]
  refine hq.trans (le_of_eq ?_)
  rw [ferryError]
  have hu : (0:ℝ) < U := by exact_mod_cast hU
  push_cast
  field_simp
  ring

end CollatzConjecture.Ceiling.ApartLandingSquare

namespace CollatzConjecture.Ceiling.ApartLandingSquare
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw ProgressionErasure PairMergeRate PassageCount FirstEntranceSquare SingleProgression
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

noncomputable def ferryBill (B C : ℝ) (A D n t U : ℕ) (P W : ℝ) :=
  B*(1+(D+t+1:ℝ)^2/2^(5*n))*P^2 + 2*P*(W*ferryError C A t U)

lemma ferry_bill_nn (hB : 0 < B) (hC : 0 < C) (A D n t U : ℕ) (hp : 0 ≤ J) (hw : 0 < W) :
    0 ≤ ferryBill B C A D n t U J W := by
  unfold ferryBill ferryError
  positivity

theorem ferry_block (A : ℕ) :
    ∃ (L : ℕ) (B C : ℝ), 0 < L ∧ 0 < B ∧ 0 < C ∧
    ∀ h H n U t p D r : ℕ, 151 ≤ h → 175*n+1 ≤ h → 2^(h-1) ≤ H →
      H ≤ 2^h → H ≤ U → 0 < t → L*p ≤ t → r ≤ 3*3^p →
      ∀ P W : ℝ, 0 ≤ P → 0 < W → ∀ w : ℕ → ℝ, (∀ y, 0 ≤ w y) → (∀ y, (H:ℝ)*w y ≤ W) →
      2*P*trackSum t p r U U (ferryObs H D w) ≤
        (2:ℝ)^t*U*(ferryCost H w + ferryBill B C A D n t U P W) := by
  obtain ⟨L,C,hL,hC,h⟩ := ferry_scale A
  obtain ⟨B,hB,g⟩ := ferry_full
  refine ⟨L,B,C,hL,hB,hC,?_⟩
  intro l H n U t p D r hl hn hlo hhi hU ht hp hr P W hP hW w hw hw'
  have hu : 0 < U := lt_of_lt_of_le (by positivity) (hlo.trans hU)
  have he := h t p r U ht hp hu hr W hW (ferryObs H D w) (by
    intro j y
    have hh := ferry_pos (fun z => mul_nonneg (Nat.cast_nonneg H) (hw z)) H D y
    exact (abs_of_nonneg hh).trans_le (ferry_bound hw' hW.le _ _ _))
  refine (mul_le_mul_of_nonneg_left he (show 0 ≤ 2*P by positivity)).trans ?_
  rw [mul_add (2*P)]
  refine (add_le_add (g l H n U t p D hl hn hlo hhi hU P hP w hw) le_rfl).trans ?_
  exact le_of_eq (by unfold ferryBill; ring)

end CollatzConjecture.Ceiling.ApartLandingSquare

namespace CollatzConjecture.Ceiling.ApartLandingSquare
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw ProgressionErasure PairMergeRate PassageCount FirstEntranceSquare SingleProgression
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

def ferrySource (s d c u b : ℕ) := 3^d*(u+2^s*b)+c

def ferryDepth (s d c u : ℕ) := shortcutOddCount s (3^d*u+c)+d

def ferryStart (s d c u : ℕ) := shortcutStep^[s] (3^d*u+c)

lemma ferry_depth (s d c u : ℕ) : ferryDepth s d c u ≤ s+d :=
  Nat.add_le_add_right (shortcutOddCount_le s _) d

lemma ferry_start (hu : u < 2^s) (hc : c < 3^p) :
    ferryStart s p c u ≤ 3*3^ferryDepth s p c u := by
  have hh : c ≤ 1*3^p := by simpa using hc.le
  exact (track_image hu hh).le

lemma ferry_enter (s d c u b : ℕ) :
    T^[s] (ferrySource s d c u b) = 3^ferryDepth s d c u*b + ferryStart s d c u := by
  change shortcutStep^[s] (ferrySource s d c u b) = _
  rw [show ferrySource s d c u b = 3^d*u+c+2^s*(3^d*b) by unfold ferrySource; ring,
    shortcutIterate_add_two_pow_mul,ferryDepth,pow_add,mul_assoc,ferryStart,add_comm]

def ferryCover (s d c t U : ℕ) (G : Finset ℕ) :=
  (G ×ˢ Ico (2^t*U) (2^t*(U+U))).image fun q => ferrySource s d c q.1 q.2

lemma ferry_unique (hu : u < 2^s) (hv : v < 2^s)
    (e : ferrySource s p c u b = ferrySource s p c v a) : u=v ∧ b=a := by
  unfold ferrySource at e
  have h := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^p) (Nat.add_right_cancel e)
  have he := congrArg (· % 2^s) h
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hv] at he
  subst v
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel h)⟩

lemma ferry_sum_cover (hG : G ⊆ range (2^s)) (p c t U : ℕ) (g : ℕ → ℝ) :
    ∑ x ∈ ferryCover s p c t U G, g x =
      ∑ u ∈ G, ∑ b ∈ Ico (2^t*U) (2^t*(U+U)), g (ferrySource s p c u b) := by
  rw [ferryCover,sum_image,sum_product]
  intro q hq z hz h
  obtain ⟨e,f⟩ := ferry_unique (mem_range.mp (hG (mem_product.mp hq).1))
    (mem_range.mp (hG (mem_product.mp hz).1)) h
  exact Prod.ext e f

end CollatzConjecture.Ceiling.ApartLandingSquare

namespace CollatzConjecture.Ceiling.ApartLandingSquare
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw ProgressionErasure PairMergeRate PassageCount FirstEntranceSquare SingleProgression
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

noncomputable def ferryOctave (s p t U : ℕ) := 3^p*(2^s*(2^t*U))

lemma ferry_octave_height (s p t : ℕ) (hu : H ≤ U) :
    2^(t+s)*H ≤ ferryOctave s p t U := by
  rw [ferryOctave,add_comm t s,pow_add,mul_assoc]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu)).trans (Nat.le_mul_of_pos_left _ (by positivity))

lemma ferry_selected (e : EntryTable H (ferryOctave s p t U) D S f) (hu : H ≤ U)
    (hx : x ∈ S) (w : ℕ → ℝ) :
    ferryObs H D w 0 (T^[t] (T^[s] x)) = (H:ℝ)*w (f x) := by
  obtain ⟨i,hi,h⟩ := e.2.2.2 x hx
  have hh := (ferry_octave_height s p t hu).trans (mem_Ico.mp (e.2.2.1 hx)).1
  rw [ferryObs,← Function.iterate_add_apply]
  exact ferry_pay _ (ferry_late h hh) ((Nat.sub_le ..).trans hi)

theorem ferry_sweep (e : EntryTable H (ferryOctave s p t U) D S f) (hu : H ≤ U)
    (hG : G ⊆ range (2^s)) (hs : S ⊆ ferryCover s p c t U G) :
    ferryCost H (entryCount S f) ≤
      ∑ u ∈ G, trackSum t (ferryDepth s p c u) (ferryStart s p c u) U U
        (ferryObs H D (entryCount S f)) := by
  let g (x : ℕ) := ferryObs H D (entryCount S f) 0 (T^[t] (T^[s] x))
  have hg (x : ℕ) : 0 ≤ g x :=
    ferry_pos (fun y => mul_nonneg (Nat.cast_nonneg H) (ferry_count S f y)) _ _ _
  calc
    _ = ∑ x ∈ S, g x := (ferry_self e).symm.trans
      (sum_congr rfl fun x hx => (ferry_selected e hu hx _).symm)
    _ ≤ ∑ x ∈ ferryCover s p c t U G, g x :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hg _)
    _ = _ := by
      rw [ferry_sum_cover hG]
      refine sum_congr rfl fun u _ => sum_congr rfl fun b _ => ?_
      unfold g
      rw [ferry_enter]
      rfl

end CollatzConjecture.Ceiling.ApartLandingSquare

namespace CollatzConjecture.Ceiling.ApartLandingSquare
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw ProgressionErasure PairMergeRate PassageCount FirstEntranceSquare SingleProgression
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

lemma ferry_absorb (S : Finset ℕ) {P V : ℝ} (p : 0 < P) (hV : (S.card:ℝ)*V ≤ P)
    (a : 0 ≤ A) (b : 0 ≤ B) (g : ℕ → ℝ) (e : A ≤ ∑ u ∈ S, g u)
    (h : ∀ u ∈ S, 2*P*g u ≤ V*(A+B)) : A ≤ B := by
  have v := sum_le_sum h
  rw [← mul_sum,sum_const,nsmul_eq_mul,← mul_assoc] at v
  have z := (mul_le_mul_of_nonneg_left e (show 0 ≤ 2*P by positivity)).trans
    (v.trans (mul_le_mul_of_nonneg_right hV (by positivity)))
  exact le_of_mul_le_mul_left (show P*A ≤ P*B by linarith only [z]) p

/-- Selection may depend on the complete pair of paths. Only the
restriction to a union of low-bit classes is used in the comparison. -/
theorem ferry_square (A : ℕ) :
    ∃ (L : ℕ) (B C : ℝ), 0 < L ∧ 0 < B ∧ 0 < C ∧
    ∀ h H n U t s p c D : ℕ, 151 ≤ h → 175*n+1 ≤ h → 2^(h-1) ≤ H →
      H ≤ 2^h → H ≤ U → 0 < t → L*(s+p) ≤ t → c < 3^p →
      ∀ (G S : Finset ℕ) (f : ℕ → ℕ), G ⊆ range (2^s) → S ⊆ ferryCover s p c t U G →
      EntryTable H (ferryOctave s p t U) D S f →
      ∀ P W : ℝ, 0 < P → 0 < W → (G.card:ℝ)*(2^t*U) ≤ P →
        12*(D+1:ℝ)^2*ferryOctave s p t U ≤ W →
        ferryCost H (entryCount S f) ≤ ferryBill B C A D n t U P W := by
  obtain ⟨L,B,C,hL,hB,hC,h⟩ := ferry_block A
  refine ⟨L,B,C,hL,hB,hC,?_⟩
  intro l H n U t s p c D hl hn hlo hhi hU ht hp hc G S f hG hs e P W hP hW hv hw
  refine ferry_absorb G hP hv (ferry_cost_nn _ _) (ferry_bill_nn hB hC _ _ _ _ _ hP.le hW)
    _ (ferry_sweep e hU hG hs) ?_
  intro u hu
  refine h l H n U t _ D _ hl hn hlo hhi hU ht
    ((Nat.mul_le_mul_left L (ferry_depth s p c u)).trans hp)
    (ferry_start (mem_range.mp (hG hu)) hc)
    P W hP.le hW _ (ferry_count S f) ?_
  intro y
  rw [mul_comm]
  exact (e.peak y).trans hw

end CollatzConjecture.Ceiling.ApartLandingSquare

namespace CollatzConjecture.Ceiling.ApartLandingSquare
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw ProgressionErasure PairMergeRate PassageCount FirstEntranceSquare SingleProgression
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

noncomputable def ferryGate (s : ℕ) :=
  (range (2^s)).filter (fun u => ¬ Aligned 1 s u (3*u+2))

lemma ferry_gate_sub (s : ℕ) : ferryGate s ⊆ range (2^s) :=
  filter_subset _ _

theorem ferry_gate_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, Real.sqrt ((s:ℝ)+1)*(ferryGate s).card ≤ C*2^s := by
  obtain ⟨C,hC,h⟩ := affine_block_rate
  refine ⟨C*2,by have : 0 < C := zero_lt_one.trans_le hC; positivity,?_⟩
  intro s
  have he := h 1 s 0 2 0 0 (by norm_num [relation]) (by decide)
  have heq : unpaired 1 s 0 2 = ((ferryGate s).card:ℝ) := by
    simp only [unpaired,pow_one,zero_add,add_comm 2 (3*_)]
    exact marked_card _ _
  rw [heq] at he
  norm_num at he
  exact he

lemma ferry_lift (e : Aligned 1 s u (3*u+2)) (b : ℕ) :
    T^[s] (u+2^s*b) = T^[s] (3*(u+2^s*b)+2) := by
  change shortcutStep^[s] (u+2^s*b) = shortcutStep^[s] (3*(u+2^s*b)+2)
  rw [show 3*(u+2^s*b)+2=3*u+2+2^s*(3*b) by ring,shortcutIterate_add_two_pow_mul,
    shortcutIterate_add_two_pow_mul,e.1,e.2,pow_succ,mul_assoc]

lemma ferry_no_meeting (h : T^[s] x ≠ T^[s] (3*x+2)) :
    x%2^s ∈ ferryGate s := by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),fun he => ?_⟩
  have hh := ferry_lift he (x/2^s)
  rw [Nat.mod_add_div] at hh
  exact h hh

end CollatzConjecture.Ceiling.ApartLandingSquare

namespace CollatzConjecture.Ceiling.ApartLandingSquare
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw ProgressionErasure PairMergeRate PassageCount FirstEntranceSquare SingleProgression
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

/-- Both original first landings at K exist and differ, in either order. -/
def ferryApart (K x : ℕ) :=
  ∃ i j u v, DropsBelow K i x u ∧ DropsBelow K j (3*x+2) v ∧ u ≠ v

lemma ferry_apart (h : ferryApart K x) (hx : 2^s*K ≤ x) :
    T^[s] x ≠ T^[s] (3*x+2) := by
  obtain ⟨i,j,u,v,a,b,hne⟩ := h
  intro he
  have ha := ferry_late a hx
  have hb := ferry_late b (show 2^s*K ≤ 3*x+2 by omega)
  rw [← he] at hb
  have hi := ferry_value ha (show i-s ≤ i+j by omega)
  have hj := ferry_value hb (show j-s ≤ i+j by omega)
  exact hne (hi.symm.trans hj)

def ferryBase (s t U : ℕ) := 2^s*(2^t*U)

def ferryArm (p c x : ℕ) := 3^p*x+c

lemma ferry_arm_box (hx : x ∈ Ico (ferryBase s t U) (2*ferryBase s t U))
    (hc : c < 3^p) :
    ferryArm p c x ∈ Ico (ferryOctave s p t U) (2*ferryOctave s p t U) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hx
  change _ ∈ Ico (3^p*ferryBase s t U) (2*(3^p*ferryBase s t U))
  refine mem_Ico.mpr ⟨(Nat.mul_le_mul_left _ hl).trans (Nat.le_add_right ..),?_⟩
  calc
    _ < 3^p*x+3^p := Nat.add_lt_add_left hc _
    _ = 3^p*(x+1) := by ring
    _ ≤ 3^p*(2*ferryBase s t U) := Nat.mul_le_mul_left _ hu
    _ = _ := by ring

lemma ferry_arm_cover (hx : x ∈ Ico (ferryBase s t U) (2*ferryBase s t U))
    (ha : ferryApart K x) (hk : K ≤ 2^t*U) (p c : ℕ) :
    ferryArm p c x ∈ ferryCover s p c t U (ferryGate s) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hx
  have hm := ferry_no_meeting (ferry_apart ha ((Nat.mul_le_mul_left _ hk).trans hl))
  refine mem_image.mpr ⟨(x%2^s,x/2^s),mem_product.mpr ⟨hm,mem_Ico.mpr ⟨?_,?_⟩⟩,?_⟩
  · rw [Nat.le_div_iff_mul_le (by positivity),mul_comm]
    exact hl
  · rw [Nat.div_lt_iff_lt_mul (by positivity),show 2^t*(U+U)*2^s = 2*ferryBase s t U by
      unfold ferryBase; ring]
    exact hu
  · change 3^p*(x%2^s+2^s*(x/2^s))+c = 3^p*x+c
    rw [Nat.mod_add_div]

end CollatzConjecture.Ceiling.ApartLandingSquare

namespace CollatzConjecture.Ceiling.ApartLandingSquare
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw ProgressionErasure PairMergeRate PassageCount FirstEntranceSquare SingleProgression
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

lemma ferry_arm_inj (p c : ℕ) : Function.Injective (ferryArm p c) := by
  intro x y he
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^p) (Nat.add_right_cancel he)

lemma ferry_arm_left (hc : c < 3^p) (x : ℕ) : ferryArm p c x / 3^p = x := by
  rw [ferryArm,Nat.mul_add_div (by positivity),Nat.div_eq_of_lt hc,add_zero]

theorem ferry_arm_count (hc : c < 3^p) (S : Finset ℕ) (f : ℕ → ℕ) :
    entryCount (S.image (ferryArm p c)) (fun z => f (z/3^p)) = entryCount S f := by
  funext y
  have he : ((S.image (ferryArm p c)).filter (fun z => f (z/3^p)=y)) =
      (S.filter (fun x => f x=y)).image (ferryArm p c) := by
    ext z
    constructor
    · intro hz
      obtain ⟨hu,hv⟩ := mem_filter.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      rw [ferry_arm_left hc] at hv
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hv⟩,rfl⟩
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      rw [mem_filter,ferry_arm_left hc]
      exact ⟨mem_image_of_mem _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  rw [entryCount,entryCount,he,card_image_of_injOn (ferry_arm_inj _ _).injOn]

def ferrySample (X K H D p c : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) :=
  S ⊆ Ico X (2*X) ∧ (∀ x ∈ S, ferryApart K x) ∧
  ∀ x ∈ S, ∃ i ≤ D, DropsBelow H i (ferryArm p c x) (f x)

lemma ferry_sample_image (hH : 0 < H) (hu : H ≤ U) (hc : c < 3^p)
    (e : ferrySample (ferryBase s t U) K H D p c S f) :
    EntryTable H (ferryOctave s p t U) D (S.image (ferryArm p c)) (fun z => f (z/3^p)) := by
  have hh : H ≤ ferryOctave s p t U :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans (ferry_octave_height s p t hu)
  refine ⟨hH,by omega,image_subset_iff.mpr (fun x hx => ferry_arm_box (e.1 hx) hc),?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  simpa only [ferry_arm_left hc] using e.2.2 x hx

lemma ferry_sample_cover (e : ferrySample (ferryBase s t U) K H D p c S f)
    (hk : K ≤ 2^t*U) :
    S.image (ferryArm p c) ⊆ ferryCover s p c t U (ferryGate s) :=
  image_subset_iff.mpr (fun x hx => ferry_arm_cover (e.1 hx) (e.2.1 x hx) hk p c)

end CollatzConjecture.Ceiling.ApartLandingSquare

namespace CollatzConjecture.Ceiling.ApartLandingSquare
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw ProgressionErasure PairMergeRate PassageCount FirstEntranceSquare SingleProgression
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

lemma ferry_size (s t U : ℕ) :
    (ferryBase s t U : ℝ) = 2^s*(2^t*U) := by
  simp [ferryBase]

theorem ferry_quota :
    ∃ C : ℝ, 0 < C ∧ ∀ s t U : ℕ,
      ((ferryGate s).card:ℝ)*(2^t*U) ≤ C*ferryBase s t U / Real.sqrt ((s:ℝ)+1) := by
  obtain ⟨C,hC,h⟩ := ferry_gate_rate
  refine ⟨C,hC,fun s t U => ?_⟩
  rw [le_div_iff₀ (by positivity),ferry_size]
  refine le_trans (le_of_eq ?_) (le_trans
    (mul_le_mul_of_nonneg_right (h s) (show (0:ℝ) ≤ 2^t*U by positivity)) (le_of_eq ?_)) <;> ring

lemma ferry_peak (hp : p ≤ 1) (D s t U : ℕ) :
    12*(D+1:ℝ)^2*ferryOctave s p t U ≤ 36*(D+1:ℝ)^2*ferryBase s t U := by
  have he : ferryOctave s p t U ≤ 3*ferryBase s t U :=
    Nat.mul_le_mul_right _ (show 3^p ≤ 3 by simpa using Nat.pow_le_pow_right (by decide : 0 < 3) hp)
  have he' : (ferryOctave s p t U:ℝ) ≤ 3*ferryBase s t U := by exact_mod_cast he
  exact (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ 12*(D+1:ℝ)^2)).trans_eq (by ring)

lemma ferry_expand (B : ℝ) (hC : 0 < C) (hJ : 0 < J) (A D n t U s X : ℕ) :
    ((s:ℝ)+1)*ferryBill B C A D n t U
      (J*X / Real.sqrt ((s:ℝ)+1)) (36*(D+1:ℝ)^2*X) ≤
    (B*(1+(D+t+1:ℝ)^2/2^(5*n))*J^2 +
      72*J*(((s:ℝ)+1)*(D+1:ℝ)^2*ferryError C A t U)) * (X:ℝ)^2 := by
  have hp : (0:ℝ) < s+1 := by positivity
  have hr : 1 ≤ Real.sqrt ((s:ℝ)+1) := Real.one_le_sqrt.mpr (by simp)
  have hq : J*X / Real.sqrt ((s:ℝ)+1) ≤ J*X := div_le_self (by positivity) hr
  rw [ferryBill,mul_add,add_mul _ _ ((X:ℝ)^2)]
  refine add_le_add (le_of_eq ?_) ?_
  · rw [div_pow,Real.sq_sqrt hp.le]
    field_simp
  · have hh : 0 ≤ 36*((D:ℝ)+1)^2*X*ferryError C A t U := by unfold ferryError; positivity
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 2)) hh) hp.le).trans ?_
    exact le_of_eq (by ring)

end CollatzConjecture.Ceiling.ApartLandingSquare

namespace CollatzConjecture.Ceiling.ApartLandingSquare
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw ProgressionErasure PairMergeRate PassageCount FirstEntranceSquare SingleProgression
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

/-- The gate price and the erasure error, separately. K tests disjoint
landing values on the original pair. H prices one later or earlier table. -/
theorem ferry_apart_square (A : ℕ) :
    ∃ (L : ℕ) (B C J : ℝ), 0 < L ∧ 0 < B ∧ 0 < C ∧ 0 < J ∧
    ∀ h H K n U t s p c D : ℕ, 151 ≤ h → 175*n+1 ≤ h → 2^(h-1) ≤ H →
      H ≤ 2^h → H ≤ U → K ≤ 2^t*U → 0 < t → L*(s+1) ≤ t → p ≤ 1 → c < 3^p →
      ∀ S f, ferrySample (ferryBase s t U) K H D p c S f →
        ((s:ℝ)+1)*ferryCost H (entryCount S f) ≤
          (B*(1+(D+t+1:ℝ)^2/2^(5*n))*J^2 +
            72*J*(((s:ℝ)+1)*(D+1:ℝ)^2*ferryError C A t U)) * (ferryBase s t U:ℝ)^2 := by
  obtain ⟨L,B,C,hL,hB,hC,h⟩ := ferry_square A
  obtain ⟨J,hJ,hj⟩ := ferry_quota
  refine ⟨L,B,C,J,hL,hB,hC,hJ,?_⟩
  intro l H K n U t s p c D hl hn hlo hhi hU hk ht hs hp hc S f e
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hlo
  have hu : 0 < U := hH.trans_le hU
  have hx : 0 < (ferryBase s t U:ℝ) := by rw [ferry_size]; positivity
  have h0 := h l H n U t s p c D hl hn hlo hhi hU ht
    ((Nat.mul_le_mul_left L (Nat.add_le_add_left hp s)).trans hs) hc
    _ _ _ (ferry_gate_sub s) (ferry_sample_cover e hk) (ferry_sample_image hH hU hc e)
    (J*ferryBase s t U / Real.sqrt ((s:ℝ)+1)) (36*(D+1:ℝ)^2*ferryBase s t U)
    (by positivity) (by positivity) (hj s t U) (ferry_peak hp D s t U)
  rw [ferry_arm_count hc] at h0
  exact (mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ (s:ℝ)+1)).trans
    (ferry_expand B hC hJ A D n t U s _)

end CollatzConjecture.Ceiling.ApartLandingSquare

namespace CollatzConjecture.Ceiling.ApartLandingSquare
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw ProgressionErasure PairMergeRate PassageCount FirstEntranceSquare SingleProgression
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

lemma ferry_floor (hk : 1024 ≤ k) (hH : k^100 ≤ H) :
    ∃ h n : ℕ, 151 ≤ h ∧ 175*n+1 ≤ h ∧ 2^(h-1) ≤ H ∧ H ≤ 2^h ∧ k^2 ≤ 2^(5*n) := by
  let r := Nat.log 2 k
  let l := Nat.log 2 H
  have hp : 0 < k := by omega
  have hr : 10 ≤ r := Nat.le_log_of_pow_le (by decide) (by exact hk)
  have hl : r*100 ≤ l := Nat.le_log_of_pow_le (by decide) (by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (Nat.pow_log_le_self _ hp.ne') 100).trans hH)
  have hh : 0 < H := lt_of_lt_of_le (by positivity) hH
  refine ⟨l+1,l/175,by omega,by omega,Nat.pow_log_le_self 2 hh.ne',
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) H).le,?_⟩
  refine (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le 2).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (show (r+1)*2 ≤ 5*(l/175) by omega)

lemma ferry_cube (ht : 10 ≤ t) : t^3 ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ (2:ℕ) t]
    have he : 10*(t+1) ≤ 11*t := by omega
    have hh := Nat.pow_le_pow_left he 3
    rw [mul_pow,mul_pow] at hh
    omega

lemma ferry_clocks (hL : 0 < L) (hk : 1024+8*L ≤ k) :
    ∃ s t v : ℕ, s+(t+v) = k ∧ 10 ≤ t ∧ t ≤ k ∧ k ≤ 8*t ∧
      s+1 ≤ t ∧ L*(s+1) ≤ t ∧ k ≤ 16*L*(s+1) ∧ k/2 ≤ v ∧ t^3 ≤ 2^v := by
  let t := k/4
  let s := t/(2*L)
  have ht : 2*L ≤ t := by unfold t; omega
  have ha : 2*L*s ≤ t := Nat.mul_div_le _ _
  have hb : t < 2*L*(s+1) := Nat.lt_mul_div_succ _ (by positivity)
  have hs : L*(s+1) ≤ t := by nlinarith
  have h1 : s+1 ≤ t := (Nat.le_mul_of_pos_left _ hL).trans hs
  have h2 : k ≤ 8*t := by unfold t; omega
  have h3 : 10 ≤ t := by unfold t; omega
  have h4 : 4*t ≤ k := by unfold t; omega
  refine ⟨s,t,k-(s+t),by omega,h3,by omega,h2,h1,hs,?_,by omega,?_⟩
  · rw [show 16*L*(s+1)=8*(2*L*(s+1)) by ring]
    omega
  · exact (ferry_cube h3).trans (Nat.pow_le_pow_right (by decide) (by omega))

end CollatzConjecture.Ceiling.ApartLandingSquare

namespace CollatzConjecture.Ceiling.ApartLandingSquare
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw ProgressionErasure PairMergeRate PassageCount FirstEntranceSquare SingleProgression
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

lemma ferry_deadline (hk : 0 < k) (ht : t ≤ k) (hD : D ≤ 6*k) (hn : k^2 ≤ 2^(5*n)) :
    1+((D:ℝ)+t+1)^2/2^(5*n) ≤ 65 := by
  have he : (D:ℝ)+t+1 ≤ 8*k := by exact_mod_cast (show D+t+1 ≤ 8*k by omega)
  have he2 : (k:ℝ)^2 ≤ 2^(5*n) := by exact_mod_cast hn
  suffices hh : ((D:ℝ)+t+1)^2/2^(5*n) ≤ 64 by linarith
  rw [div_le_iff₀ (by positivity)]
  refine (pow_le_pow_left₀ (by positivity) he 2).trans ?_
  rw [mul_pow,show (8:ℝ)^2=64 by norm_num]
  exact mul_le_mul_of_nonneg_left he2 (by norm_num : (0:ℝ) ≤ 64)

lemma ferry_small (hC : 0 < C) (ht : 0 < t) (hD : D ≤ 6*k) (hk : k ≤ 8*t)
    (hs : s+1 ≤ t) (hu : t^3 ≤ U) :
    ((s:ℝ)+1)*(D+1:ℝ)^2*ferryError C 3 t U ≤ 56^2*(C+20) := by
  have hd : (D:ℝ)+1 ≤ 56*t := by exact_mod_cast (show D+1 ≤ 56*t by omega)
  have h1 : (s:ℝ)+1 ≤ t := by exact_mod_cast hs
  have h2 : (t:ℝ)^3 ≤ U := by exact_mod_cast hu
  have h3 : (0:ℝ) < t := by exact_mod_cast ht
  have he : ferryError C 3 t U ≤ (C+20)/(t:ℝ)^3 := by
    rw [ferryError,add_div]
    exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity) h2)
  have h0 : 0 ≤ ferryError C 3 t U := by unfold ferryError; positivity
  refine (mul_le_mul (mul_le_mul h1 (pow_le_pow_left₀ (by positivity) hd 2)
    (by positivity) (by positivity)) he h0 (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

noncomputable def ferryBound (B C J : ℝ) :=
  B*65*J^2 + 72*J*(56^2*(C+20))

lemma ferry_cash (hB : 0 < B) (hC : 0 < C) (hJ : 0 < J)
    (ht : 0 < t) (hD : D ≤ 6*k) (hk : k ≤ 8*t) (htk : t ≤ k)
    (hs : s+1 ≤ t) (hu : t^3 ≤ U) (hn : k^2 ≤ 2^(5*n)) :
    B*(1+(D+t+1:ℝ)^2/2^(5*n))*J^2 +
      72*J*(((s:ℝ)+1)*(D+1:ℝ)^2*ferryError C 3 t U) ≤ ferryBound B C J :=
  add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (ferry_deadline (ht.trans_le htk) htk hD hn) hB.le) (sq_nonneg J))
    (mul_le_mul_of_nonneg_left (ferry_small hC ht hD hk hs hu) (by positivity))

end CollatzConjecture.Ceiling.ApartLandingSquare

namespace CollatzConjecture.Ceiling.ApartLandingSquare
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw ProgressionErasure PairMergeRate PassageCount FirstEntranceSquare SingleProgression
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

/-- Selected first-entrance square on either original arm, or on
any of the progressions 3*x+c for 0<=c<3. The second height H
can vary independently of the height K used to test unequal landings. -/
theorem apart_first_square :
    ∃ (k₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ k H K D p c : ℕ, k₀ ≤ k → k^100 ≤ H → H ≤ 2^(k/2) → K ≤ 2^(k/2) →
      D ≤ 6*k → p ≤ 1 → c < 3^p → ∀ S f, ferrySample (2^k) K H D p c S f →
        (k:ℝ)*(H*(∑ y ∈ range H, entryCount S f y^2)) ≤ C*((2:ℝ)^k)^2 := by
  obtain ⟨L,B,C,J,hL,hB,hC,hJ,h⟩ := ferry_apart_square 3
  refine ⟨1024+8*L,16*L*ferryBound B C J,by unfold ferryBound; positivity,?_⟩
  intro k H K D p c hk hH h1 h2 hD hp hc S f e
  obtain ⟨s,t,v,hk',ht,htk,hkt,hs,hst,hls,hv,hu⟩ := ferry_clocks hL hk
  obtain ⟨l,n,hl,hn,hlo,hhi,h3⟩ := ferry_floor (by omega : 1024 ≤ k) hH
  have he : ferryBase s t (2^v) = 2^k := by
    conv => rhs; rw [← hk',pow_add,pow_add]
    rfl
  have hh : H ≤ 2^v := h1.trans (Nat.pow_le_pow_right (by decide) hv)
  have hh' : K ≤ 2^t*2^v := (h2.trans (Nat.pow_le_pow_right (by decide) hv)).trans
    (Nat.le_mul_of_pos_left _ (by positivity))
  have h0 := h l H K n (2^v) t s p c D hl hn hlo hhi hh hh' (by omega) hst hp hc S f (he.symm ▸ e)
  rw [he,Nat.cast_pow,Nat.cast_ofNat] at h0
  have h4 := h0.trans (mul_le_mul_of_nonneg_right
    (ferry_cash hB hC hJ (by omega : 0 < t) hD hkt htk hs hu h3) (sq_nonneg _))
  have h5 : (k:ℝ) ≤ 16*L*((s:ℝ)+1) := by exact_mod_cast hls
  refine (mul_le_mul_of_nonneg_right h5 (ferry_cost_nn H (entryCount S f))).trans ?_
  rw [mul_assoc (16*(L:ℝ)) ((s:ℝ)+1),mul_assoc (16*(L:ℝ)) (ferryBound B C J)]
  exact mul_le_mul_of_nonneg_left h4 (by positivity)

end CollatzConjecture.Ceiling.ApartLandingSquare

namespace CollatzConjecture.Ceiling.ApartLandingSquare
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw ProgressionErasure PairMergeRate PassageCount FirstEntranceSquare SingleProgression
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

lemma ferry_log_budget (hr : 16 ≤ r) : (r+1)*400 < 2^r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r _ ih =>
    rw [pow_succ]
    linarith only [ih]

set_option exponentiation.threshold 800 in
/-- Both heights in the 64-step question are admissible eventually. -/
theorem ferry_quarter (hk : 2^64 ≤ k) (hl : U^4 ≤ k) (hu : k < (U+1)^4) :
    k^100+1 ≤ 2^U ∧ 2^U ≤ (2:ℕ)^(k/2) := by
  have ha : 2^16 ≤ U+1 := by
    by_contra! h
    have := (Nat.pow_le_pow_left h.le 4).trans (show (2^16:ℕ)^4 ≤ k by
      rw [← pow_mul]; exact hk)
    omega
  let r := Nat.log 2 (U+1)
  have hr : 16 ≤ r := Nat.le_log_of_pow_le (by decide) ha
  have hh : (r+1)*400 ≤ U := by
    have h := ferry_log_budget hr
    have hx : 2^r ≤ U+1 := Nat.pow_log_le_self _ (by omega)
    omega
  have hb : (U+1)^400 ≤ (2:ℕ)^U := by
    refine (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (U+1)).le 400).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hh
  constructor
  · have hc := Nat.pow_lt_pow_left hu (by decide : 100 ≠ 0)
    rw [← pow_mul] at hc
    exact hc.trans_le hb
  · have hc : 2*U ≤ k := calc
      _ ≤ U*U := Nat.mul_le_mul_right _ (by omega)
      _ = U^2 := (sq _).symm
      _ ≤ U^4 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ k := hl
    exact Nat.pow_le_pow_right (by decide) (by omega)

end CollatzConjecture.Ceiling.ApartLandingSquare

namespace CollatzConjecture.Ceiling.ApartLandingSquare
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw ProgressionErasure PairMergeRate PassageCount FirstEntranceSquare SingleProgression
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

/-- Three first-landing tables. Only the hypotheses actually needed
for the upper bounds are imposed. The third always restarts on B,
whether its first landing preceded or followed A's. -/
def ferryUpper (k U : ℕ) (S : Finset ℕ) (a b : ℕ → ℕ) :=
  S ⊆ Ico (2^k) (2*2^k) ∧ ∀ x ∈ S, ∃ i ≤ 5*k, ∃ j ≤ 5*k,
    DropsBelow (2^U) i x (a x) ∧ DropsBelow (2^U) j (3*x+2) (b x) ∧ a x ≠ b x

theorem ferry_upper_sample {a b : ℕ → ℕ} (e : ferryUpper k U S a b) :
    ferrySample (2^k) (2^U) (2^U) (5*k) 0 0 S a ∧
    ferrySample (2^k) (2^U) (2^U) (5*k) 1 2 S b := by
  have ha (x) (hx : x ∈ S) : ferryApart (2^U) x := by
    obtain ⟨i,_,j,_,u,v,g⟩ := e.2 x hx
    exact ⟨i,j,a x,b x,u,v,g⟩
  refine ⟨⟨e.1,ha,?_⟩,⟨e.1,ha,?_⟩⟩
  · intro x hx
    obtain ⟨i,h,_,_,u,_,_⟩ := e.2 x hx
    exact ⟨i,h,by simpa [ferryArm] using u⟩
  · intro x hx
    obtain ⟨_,_,j,h,_,v,_⟩ := e.2 x hx
    exact ⟨j,h,by simpa [ferryArm] using v⟩

lemma ferry_restart_sample {a b : ℕ → ℕ} (hl : k^100+1 ≤ 2^U) (e : ferryUpper k U S a b)
    (hG : G ⊆ S) (hr : ∀ x ∈ G, ∃ i ≤ k, DropsBelow (k^100+1) i (b x) (f x)) :
    ferrySample (2^k) (2^U) (k^100+1) (6*k) 1 2 G f := by
  have hb := (ferry_upper_sample e).2
  refine ⟨hG.trans e.1,fun x hx => hb.2.1 x (hG hx),?_⟩
  intro x hx
  obtain ⟨j,hj,bj⟩ := hb.2.2 x (hG hx)
  obtain ⟨i,hi,bi⟩ := hr x hx
  exact ⟨i+j,by omega,SingleProgression.DropsBelow.chain bj bi hl⟩

/-- Sharp upper bounds on the multiplicities of original rows.
The cutoff and constant are common to both orders and both heights. -/
theorem campaign_square :
    ∃ (k₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ k U : ℕ, k₀ ≤ k → U^4 ≤ k → k < (U+1)^4 →
      ∀ S a b, ferryUpper k U S a b →
        (k:ℝ)*(2^U*(∑ y ∈ range (2^U), entryCount S a y^2)) ≤ C*((2:ℝ)^k)^2 ∧
        (k:ℝ)*(2^U*(∑ y ∈ range (2^U), entryCount S b y^2)) ≤ C*((2:ℝ)^k)^2 ∧
      ∀ (G : Finset ℕ) (f : ℕ → ℕ), G ⊆ S →
        (∀ x ∈ G, ∃ i ≤ k, DropsBelow (k^100+1) i (b x) (f x)) →
        (k:ℝ)*((k^100+1:ℝ)*(∑ y ∈ range (k^100+1), entryCount G f y^2)) ≤ C*((2:ℝ)^k)^2 := by
  obtain ⟨k₀,C,hC,h⟩ := apart_first_square
  refine ⟨max k₀ (2^64),C,hC,?_⟩
  intro k U hk hu hv S a b e
  obtain ⟨h0,h1⟩ := max_le_iff.mp hk
  obtain ⟨hl,hh⟩ := ferry_quarter h1 hu hv
  obtain ⟨ha,hb⟩ := ferry_upper_sample e
  have hx : k^100 ≤ 2^U := by omega
  have ea := h k _ _ _ _ _ h0 hx hh hh (by omega : 5*k ≤ 6*k)
    (by decide : 0 ≤ 1) (by decide : 0 < 3^0) S a ha
  have eb := h k _ _ _ _ _ h0 hx hh hh (by omega : 5*k ≤ 6*k)
    (by decide : 1 ≤ 1) (by decide : 2 < 3^1) S b hb
  push_cast at ea eb
  refine ⟨ea,eb,?_⟩
  intro G f hG hr
  have eg := h k _ _ _ _ _ h0 (Nat.le_succ _) (hl.trans hh) hh le_rfl
    (by decide : 1 ≤ 1) (by decide : 2 < 3^1) G f (ferry_restart_sample hl e hG hr)
  push_cast at eg
  exact eg

end CollatzConjecture.Ceiling.ApartLandingSquare
