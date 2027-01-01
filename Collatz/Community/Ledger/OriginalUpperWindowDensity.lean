import Collatz.Community.Ledger.OriginalTwelveJointResidual
import Collatz.Community.Ledger.OriginalRowZeroTwelveShortPath
import Collatz.Community.Ledger.OriginalRowZeroLateCount
import Collatz.Community.Ledger.LastAffordableCertificate
import Collatz.Community.Ledger.WidePaidVanishing

/-! From short-wallet counts on a chosen sequence of wide-stride blocks to the density
of physical parents with no affordable upper arrival through the full `2000*m`
window. A family may transfer this exclusion to any property of its physical indices.
The denominator throughout is the size of the selected block. -/
namespace CollatzConjecture.OriginalUpperWindowDensity

open Finset Filter Function
open WidePaidProgression (stride)
open WidePaidEnumeration (count)
open WidePaidDiophantine (CZRational23)
open OriginalTwelveJointResidual (NoUpper)
open OriginalRowZeroTwelveShortPath (accepts)
open OriginalRowZeroLateCount (bad)
open private last_point envelope from Collatz.Community.Ledger.LastAffordableCertificate

/-- Exclusion at the physical upper endpoint, at the original price. -/
def Success (A : ℕ → ℕ) (m t : ℕ) : Prop :=
  NoUpper (A m + stride m*t) (2000*m)

/-- Indices in the complete block that satisfy a given property. -/
noncomputable def sites (G : ℕ → ℕ → Prop) (m : ℕ) : Finset ℕ := by
  classical
  exact (range (count m)).filter (G m)

theorem mem_sites {G : ℕ → ℕ → Prop} {m t : ℕ} :
    t ∈ sites G m ↔ t < count m ∧ G m t := by
  classical
  simp [sites]

/-- Stride indexing counts distinct physical parents in every finite subblock. -/
theorem physical_card (a m : ℕ) (indices : Finset ℕ) :
    (indices.image (fun t => a + stride m*t)).card = indices.card := by
  apply card_image_of_injective
  intro x y equal
  exact Nat.eq_of_mul_eq_mul_left (by unfold stride; positivity) (Nat.add_left_cancel equal)

/-- Avoiding the short and long exceptional sets rules out every affordable incoming
path, including one passing through several affordable points. -/
theorem success_of_avoids {A : ℕ → ℕ} {m t : ℕ} (hm : 33 ≤ m) (ht : t < count m)
    (large : 2^(1000*m) ≤ A m + stride m*t)
    (sh : t ∉ accepts m (A m)) (long : t ∉ bad m (A m) (count m)) :
    Success A m t := by
  let B := A m + stride m*t
  have bp : 0 < B := (by positivity : 0 < (2:ℕ)^(1000*m)).trans_le large
  intro y j yp fee clock hit
  have path : ∃ z i : ℕ, 0 < z ∧ z ≤ B/196609 ∧ i ≤ 2000*m ∧
      shortcutStep^[i] z = 9*B-1 :=
    ⟨y,j,yp,(Nat.le_div_iff_mul_le (by decide)).mpr (by simpa only [Nat.mul_comm y] using fee),
      clock,hit⟩
  obtain ⟨z,i,zp,wallet,scope,arrive,band,high⟩ :=
    last_point (by omega : B/196609 < 9*B-1) path
  by_cases short : i ≤ 100*m
  · apply sh
    apply OriginalRowZeroTwelveShortPath.mem_accepts.mpr
    have cost := (Nat.le_div_iff_mul_le (by decide : 0 < 196609)).mp wallet
    exact ⟨ht,z,i,zp,by simpa only [Nat.mul_comm z] using cost,short,arrive⟩
  · exact long (OriginalRowZeroLateCount.mem_of_last_time hm ht zp (by omega) large scope
      wallet arrive band high (fun enough safe => envelope zp i enough safe))

variable (cz : CZRational23) (A : ℕ → ℕ)
  (floor : ∀ᶠ m in atTop, 2^(1000*m) ≤ A m)
  (short : ∀ K : ℕ, ∀ᶠ m in atTop, K*(accepts m (A m)).card ≤ count m)

include cz floor short

/-- Vanishing deficit for any family property implied by full physical exclusion on
the block. The physical intercept may vary freely with the scale. -/
theorem deficit (G : ℕ → ℕ → Prop)
    (consequence : ∀ᶠ m in atTop, ∀ t < count m, Success A m t → G m t) (K : ℕ) :
    ∀ᶠ m in atTop, K*(count m-(sites G m).card) ≤ count m := by
  classical
  filter_upwards [floor,short (2*K),OriginalRowZeroLateCount.scaled cz (2*K),consequence,
    eventually_ge_atTop (33 : ℕ)] with m low early later transfer hm
  have late := later (A m) ((by positivity : 0 < (2:ℕ)^(1000*m)).trans_le low)
  let excluded := accepts m (A m) ∪ bad m (A m) (count m)
  have cover : range (count m) \ excluded ⊆ sites G m := by
    intro t member
    obtain ⟨inside,outside⟩ := mem_sdiff.mp member
    have ht := mem_range.mp inside
    have good : Success A m t := success_of_avoids hm ht (low.trans (Nat.le_add_right ..))
      (fun h => outside (mem_union_left _ h)) (fun h => outside (mem_union_right _ h))
    exact mem_sites.mpr ⟨ht,transfer t ht good⟩
  have sub := card_le_card cover
  have miss := le_card_sdiff excluded (range (count m))
  rw [card_range] at miss
  have both : excluded.card ≤ (accepts m (A m)).card + (bad m (A m) (count m)).card :=
    card_union_le ..
  have size : count m-(sites G m).card ≤
      (accepts m (A m)).card + (bad m (A m) (count m)).card := by omega
  have est := Nat.mul_le_mul_left (2*K) size
  rw [Nat.mul_add] at est
  have budget := est.trans (Nat.add_le_add early late)
  rw [Nat.mul_assoc] at budget
  omega

/-- The fraction of the complete selected block satisfying the transferred property
converges to one. -/
theorem share (G : ℕ → ℕ → Prop)
    (consequence : ∀ᶠ m in atTop, ∀ t < count m, Success A m t → G m t) :
    Tendsto (fun m => ((sites G m).card : ℝ)/(count m : ℝ)) atTop (nhds 1) := by
  apply WidePaidVanishing.fraction_tends_one
  · intro m
    classical
    exact (Finset.card_filter_le ..).trans_eq (card_range _)
  · filter_upwards [eventually_ge_atTop (4 : ℕ)] with m hm
    exact (by positivity : 0 < (2:ℕ)^(200*m)).trans_le (WidePaidEnumeration.count_lower hm)
  · exact fun K => deficit cz A floor short G consequence K

/-- The same limit counts distinct physical parent values in both numerator and
denominator. -/
theorem physical_share (G : ℕ → ℕ → Prop)
    (consequence : ∀ᶠ m in atTop, ∀ t < count m, Success A m t → G m t) :
    Tendsto (fun m =>
      (((sites G m).image (fun t => A m + stride m*t)).card : ℝ) /
      (((range (count m)).image (fun t => A m + stride m*t)).card : ℝ)) atTop (nhds 1) := by
  simpa only [physical_card, card_range] using share cz A floor short G consequence

/-- The proportion with no affordable ordinary path to `9*B−1` at any clock through
`2000*m` tends to one. -/
theorem no_upper_share :
    Tendsto (fun m => ((sites (Success A) m).card : ℝ)/(count m : ℝ)) atTop (nhds 1) :=
  share cz A floor short (Success A) (Eventually.of_forall fun _ _ _ h => h)

/-- At every sufficiently large scale one may retain both the actual upper exclusion
and the property it implies, at a physical parent larger than the scale. -/
theorem eventually_exists (G : ℕ → ℕ → Prop)
    (consequence : ∀ᶠ m in atTop, ∀ t < count m, Success A m t → G m t) :
    ∀ᶠ m in atTop, ∃ t < count m, m < A m + stride m*t ∧ Success A m t ∧ G m t := by
  let both := fun m t => Success A m t ∧ G m t
  have lift : ∀ᶠ m in atTop, ∀ t < count m, Success A m t → both m t :=
    consequence.mono fun m h t ht ok => ⟨ok,h t ht ok⟩
  filter_upwards [deficit cz A floor short both lift 2, floor, eventually_ge_atTop (4 : ℕ)]
    with m small low hm
  have population : 0 < count m := (by positivity : 0 < (2:ℕ)^(200*m)).trans_le
    (WidePaidEnumeration.count_lower hm)
  have positiveSites : 0 < (sites both m).card := by omega
  obtain ⟨t,member⟩ := card_pos.mp positiveSites
  obtain ⟨ht,ok,good⟩ := mem_sites.mp member
  have growth : m < 2^(1000*m) := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by decide) (by omega : m ≤ 1000*m))
  exact ⟨t,ht,(growth.trans_le low).trans_le (Nat.le_add_right ..),ok,good⟩

/-- A selected physical parent with both properties exists beyond any bound. -/
theorem cofinal (G : ℕ → ℕ → Prop)
    (consequence : ∀ᶠ m in atTop, ∀ t < count m, Success A m t → G m t) (L : ℕ) :
    ∃ m > L, ∃ t < count m, L < A m + stride m*t ∧ Success A m t ∧ G m t := by
  obtain ⟨m,after,t,ht,large,yes⟩ :=
    ((eventually_ge_atTop (L+1)).and (eventually_exists cz A floor short G consequence)).exists
  exact ⟨m,by omega,t,ht,by omega,yes⟩

#print axioms deficit
#print axioms no_upper_share
#print axioms cofinal
end CollatzConjecture.OriginalUpperWindowDensity
