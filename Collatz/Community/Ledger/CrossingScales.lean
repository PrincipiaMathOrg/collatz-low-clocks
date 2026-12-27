import Collatz.Community.Ledger.TaoFourierDecay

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
# Polynomial damping when the walk stops a fixed fraction early

For every natural A and penalty lam > 0 there exist D,C such that the
expected product is at most C/M^A on J steps whenever 16^D*(M-J) <= M.
Here M > 0 is distance in columns to the cutoff. The constants are
uniform over the black set with the specified block geometry and over
the initial point. See frost_truncated. D may depend on A and lam.

This builds on the walk and triangle libraries of jtsonis, especially
TaoFourierDecay, TaoCountBridge and TaoLemma710, in the Principia
formalization of Tao's method. Specializations and adaptations of his
proofs are marked at frost_window, frost_count and frost_split. Compare
mali's discussion of premature cutoff in n-2129967883.

* Count a break at a white point or at a step exiting a black triangle.
  Use the community episode bound for many breaks.
* Few breaks force some deterministic early trial to be deep in a
  triangle. Around its likely height crossing, a scale s is good if
  there is no break during the steps [s,1024*s) after crossing.
* For every 1024*s consecutive possible crossing times a good scale
  uses at most 64 intervals of s integers. This already permits all
  ordinates up to 8*s above the top at the first observation.
  A weighted count over 11*q disjoint scales yields a fraction at
  most 2^(-29*q) after padding. The actual probability uses the
  pointwise crossing and deviation bounds in the community files.
* frost_block costs only floor(15*M/16) steps for one power saving.
  Iterate on the remaining columns and spend a fixed number of
  blocks for the requested exponent.

No selection law or Collatz conclusion follows from this walk estimate alone.
-/

namespace CollatzConjecture.Ceiling.CrossingScales
open Finset Filter Topology TaoGeom TaoWalk Real
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {q k b l X Y : ℕ} {P : ℕ → Prop} {F : ℕ → ℕ → Prop} {w : ℕ → ℕ}

/-- Local integral cover. The small intervals need not align with the large one. -/
def ThinLevel (P : ℕ → Prop) (s : ℕ) :=
  ∀ a : ℕ, ∃ U : Finset ℕ, U.card ≤ 64 ∧
    ∀ x ∈ Ico a (a + 1024 * s), P x → ∃ d ∈ U, x ∈ Ico d (d + s)

theorem slabs_cost (h : ∀ a, ∑ x ∈ Ico a (a+s), w x ≤ b) (a r : ℕ) :
    ∑ x ∈ Ico a (a + r*s), w x ≤ r*b := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul, Nat.succ_mul, ← Nat.add_assoc,
      ← sum_Ico_consecutive w (by omega : a ≤ a + r*s) (by omega : a + r*s ≤ a + r*s + s)]
    exact Nat.add_le_add ih (h _)

theorem cover_price (w : ℕ → ℕ) (U : Finset ℕ) (f : ℕ → Finset ℕ) :
    ∑ x ∈ U.biUnion f, w x ≤ ∑ d ∈ U, ∑ x ∈ f d, w x := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert d U hd ih =>
    rw [biUnion_insert, sum_insert hd]
    refine le_trans (Nat.le_add_right _ (∑ x ∈ f d ∩ U.biUnion f, w x)) ?_
    rw [sum_union_inter]
    exact Nat.add_le_add_left ih _

theorem ThinLevel.price (ht : ThinLevel P s) (h : ∀ a, ∑ x ∈ Ico a (a+s), w x ≤ b) (a : ℕ) :
    ∑ x ∈ Ico a (a + 1024*s) with P x, w x ≤ 64*b := by
  obtain ⟨U, hU, hcover⟩ := ht a
  calc
    _ ≤ ∑ x ∈ U.biUnion (fun d => Ico d (d+s)), w x := by
      refine sum_le_sum_of_subset ?_
      intro x hx
      exact mem_biUnion.mpr (hcover x (mem_filter.mp hx).1 (mem_filter.mp hx).2)
    _ ≤ ∑ d ∈ U, ∑ x ∈ Ico d (d+s), w x := cover_price _ _ _
    _ ≤ ∑ _ ∈ U, b := sum_le_sum fun d _ => h d
    _ ≤ _ := by simpa [sum_const] using Nat.mul_le_mul_right b hU

theorem ThinLevel.raise (ht : ThinLevel P s) (h : ∀ a, ∑ x ∈ Ico a (a+s), w x ≤ b) (a : ℕ) :
    ∑ x ∈ Ico a (a + 1024*s), (if P x then 16 else 1) * w x ≤ 2048*b := by
  let I := Ico a (a + 1024*s)
  calc
    _ = ∑ x ∈ I, (w x + if P x then 15 * w x else 0) := by
      refine sum_congr rfl fun x _ => ?_
      split <;> omega
    _ = ∑ x ∈ I, w x + 15 * ∑ x ∈ I with P x, w x := by
      rw [sum_add_distrib, ← sum_filter, ← mul_sum]
    _ ≤ _ := by
      have hh := ht.price h a
      have hg := slabs_cost h a 1024
      dsimp [I]
      omega

end CollatzConjecture.Ceiling.CrossingScales

namespace CollatzConjecture.Ceiling.CrossingScales
open Finset Filter Topology TaoGeom TaoWalk Real
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {q k b l X Y : ℕ} {P : ℕ → Prop} {F : ℕ → ℕ → Prop} {w : ℕ → ℕ}

def snowSpan (X i : ℕ) := 1024^i * X

theorem snowSpan_succ (X i : ℕ) : snowSpan X (i+1) = 1024 * snowSpan X i := by
  rw [snowSpan, snowSpan, pow_succ', mul_assoc]

noncomputable def snowWeight (F : ℕ → ℕ → Prop) (i x : ℕ) :=
  16^((range i).filter (fun j => F j x)).card

theorem snowWeight_succ (F : ℕ → ℕ → Prop) (i x : ℕ) :
    snowWeight F (i+1) x = (if F i x then 16 else 1) * snowWeight F i x := by
  unfold snowWeight
  rw [range_add_one, filter_insert]
  by_cases hi : F i x
  · rw [ite_eq_left hi, ite_eq_left hi, card_insert_of_notMem, pow_succ']
    simp
  · rw [ite_eq_right hi, ite_eq_right hi, one_mul]

theorem snow_bound (F : ℕ → ℕ → Prop) (X i : ℕ)
    (ht : ∀ j < i, ThinLevel (F j) (snowSpan X j)) (a : ℕ) :
    ∑ x ∈ Ico a (a + snowSpan X i), snowWeight F i x ≤ 2^i * snowSpan X i := by
  induction i generalizing a with
  | zero => simp [snowWeight]
  | succ i ih =>
    simp_rw [snowWeight_succ, snowSpan_succ]
    refine ((ht i (Nat.lt_succ_self _)).raise
      (ih fun j hj => ht j (by omega)) a).trans ?_
    rw [pow_succ]
    exact le_of_eq (by ring)

theorem snow_count (F : ℕ → ℕ → Prop) (X i a r L : ℕ)
    (ht : ∀ j < i, ThinLevel (F j) (snowSpan X j)) :
    16^L * ((Ico a (a + r*snowSpan X i)).filter
      (fun x => L ≤ ((range i).filter (fun j => F j x)).card)).card ≤
      r * (2^i * snowSpan X i) := by
  let I := Ico a (a + r*snowSpan X i)
  let S := I.filter fun x => L ≤ ((range i).filter (fun j => F j x)).card
  calc
    _ = ∑ _ ∈ S, 16^L := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ S, snowWeight F i x :=
      sum_le_sum fun x h => Nat.pow_le_pow_right (by omega) (mem_filter.mp h).2
    _ ≤ ∑ x ∈ I, snowWeight F i x := sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ _ := slabs_cost (snow_bound F X i ht) a r

end CollatzConjecture.Ceiling.CrossingScales

namespace CollatzConjecture.Ceiling.CrossingScales
open Finset Filter Topology TaoGeom TaoWalk Real
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {q k b l X Y : ℕ} {P : ℕ → Prop} {F : ℕ → ℕ → Prop} {w : ℕ → ℕ}

def ice (q : ℕ) := 1024^q
def snowTime (q i : ℕ) := snowSpan (ice q) i

theorem ice_pos (q : ℕ) : 0 < ice q := by unfold ice; positivity

theorem snowTime_end (q : ℕ) : snowTime q (11*q) = ice q ^ 12 := by
  rw [snowTime, snowSpan, ice, ← pow_add, ← pow_mul, show 11*q+q=q*12 by omega]

theorem snowTime_pos (q i : ℕ) : 0 < snowTime q i := by
  unfold snowTime snowSpan ice
  positivity

theorem snowTime_le (hi : i ≤ 11 * q) : snowTime q i ≤ ice q ^ 12 := by
  rw [← snowTime_end]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hi)

theorem snowTime_ge (q i : ℕ) : ice q ≤ snowTime q i :=
  Nat.le_mul_of_pos_left _ (by positivity)

theorem snow_pack (q : ℕ) (ht : ∀ i < 11*q, ThinLevel (F i) (snowTime q i)) (a r : ℕ) :
    2^(29*q) * ((Ico a (a + r*ice q^12)).filter
      (fun x => 10*q ≤ ((range (11*q)).filter (fun j => F j x)).card)).card ≤ r * ice q^12 := by
  have hh := snow_count F (ice q) (11*q) a r (10*q) ht
  rw [show snowSpan (ice q) (11*q) = ice q^12 from snowTime_end q] at hh
  have he : (16 : ℕ)^(10*q) = 2^(11*q)*2^(29*q) := by
    rw [← pow_add, show (16 : ℕ) = 2^4 by norm_num, ← pow_mul, show 4*(10*q)=11*q+29*q by omega]
  rw [he, mul_assoc, mul_left_comm r] at hh
  exact Nat.le_of_mul_le_mul_left hh (by positivity)

theorem snow_pack_window (q : ℕ) (ht : ∀ i < 11*q, ThinLevel (F i) (snowTime q i)) (a W : ℕ) :
    2^(29*q) * ((Icc a (a+W)).filter
      (fun x => 10*q ≤ ((range (11*q)).filter (fun j => F j x)).card)).card ≤ W + ice q^12 := by
  let L := ice q^12
  let r := W/L + 1
  have hl : 0 < L := pow_pos (ice_pos q) _
  have hx : W < r*L := by
    rw [show r = W/L+1 from rfl, Nat.succ_mul, mul_comm (W/L)]
    have := Nat.mod_add_div W L
    have := Nat.mod_lt W hl
    omega
  have hu : r*L ≤ W+L := by
    rw [show r = W/L+1 from rfl, Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    ((snow_pack q ht a r).trans hu)
  intro x h
  obtain ⟨hb, hp⟩ := mem_filter.mp h
  obtain ⟨ha, he⟩ := mem_Icc.mp hb
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨ha, he.trans_lt (Nat.add_lt_add_left hx _)⟩,hp⟩

end CollatzConjecture.Ceiling.CrossingScales

namespace CollatzConjecture.Ceiling.CrossingScales
open Finset Filter Topology TaoGeom TaoWalk Real
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {q k b l X Y : ℕ} {P : ℕ → Prop} {F : ℕ → ℕ → Prop} {w : ℕ → ℕ}

theorem octet_split (hs : 0 < s) (h : x ∈ Ico a (a + 8*s)) :
    ∃ i ∈ range 8, x ∈ Ico (a+i*s) (a+i*s+s) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp h
  refine ⟨(x-a)/s, mem_range.mpr ((Nat.div_lt_iff_lt_mul hs).mpr (by omega)), mem_Ico.mpr ?_⟩
  have he := Nat.div_add_mod (x-a) s
  rw [mul_comm] at he
  have hr := Nat.mod_lt (x-a) hs
  omega

theorem near_octet (hs : 0 < s)
    (hl : ∀ a x y, x ∈ Ico a (a + 128*s) → y ∈ Ico a (a + 128*s) →
      P x → P y → y < x + 8*s) : ThinLevel P s := by
  intro a
  let hit := fun i : ℕ => {x ∈ Ico (a+i*(128*s)) (a+i*(128*s)+128*s) | P x}
  let d := fun i => if h : (hit i).Nonempty then (hit i).min' h else 0
  let U := (range 8 ×ˢ range 8).image fun p => d p.1 + p.2*s
  refine ⟨U, card_image_le.trans (by simp), ?_⟩
  intro x hx hp
  obtain ⟨i,hi,hx₁⟩ := octet_split (by omega : 0 < 128*s)
    (show x ∈ Ico a (a+8*(128*s)) by rw [← mul_assoc]; exact hx)
  have he : x ∈ hit i := mem_filter.mpr ⟨hx₁,hp⟩
  have hne : (hit i).Nonempty := ⟨x,he⟩
  have hd : d i ∈ hit i := by
    dsimp [d]
    rw [dite_eq_left hne]
    exact min'_mem _ _
  have hdx : d i ≤ x := by
    dsimp [d]
    rw [dite_eq_left hne]
    exact min'_le _ _ he
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hd
  obtain ⟨j,hj,hx₂⟩ := octet_split hs (mem_Ico.mpr ⟨hdx, hl _ _ _ h₁ hx₁ h₂ hp⟩)
  exact ⟨d i+j*s,mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩,hx₂⟩

/-- A separated set of possible left corners works for every translated window. -/
theorem corner_cover {c : ℤ} {J : Set ℤ} (hs : 0 < s)
    (hsep : ∀ j ∈ J, ∀ j' ∈ J, j < j' → j + 256*(s:ℤ) < j')
    (hh : ∀ t, P t → ∃ j ∈ J, j ≤ c+t ∧ c+t < j + 8*(s:ℤ)) :
    ThinLevel P s := by
  refine near_octet hs ?_
  intro a x y hx hy hp hq
  obtain ⟨hx₁,hx₂⟩ := mem_Ico.mp hx
  obtain ⟨hy₁,hy₂⟩ := mem_Ico.mp hy
  obtain ⟨j,hj,h₁,h₂⟩ := hh x hp
  obtain ⟨k,hk,h₃,h₄⟩ := hh y hq
  by_cases e : j < k
  · have := hsep j hj k hk e
    omega
  · omega

end CollatzConjecture.Ceiling.CrossingScales

namespace CollatzConjecture.Ceiling.CrossingScales
open Finset Filter Topology TaoGeom TaoWalk Real
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {q k b l X Y : ℕ} {P : ℕ → Prop} {F : ℕ → ℕ → Prop} {w : ℕ → ℕ}

variable {Bad : ℤ → ℤ → Prop} {jD lD x₀ y₀ : ℤ} {uD : ℝ}

/-- Only the horizontal coordinate is kept. The entire vertical uncertainty
is included in this set before any walk is sampled. -/
def coldSpot (Bad : ℤ → ℤ → Prop) (R : ℕ) (jD lD : ℤ) (uD : ℝ) (s : ℕ) (x₀ : ℤ)
    (t : ℕ) : Prop :=
  ∃ (y j l : ℤ) (u : ℝ), Near jD lD uD (8*s) (x₀+t) y ∧ Blk Bad R j l u ∧
     u ≤ (1/2)^(1600*s) ∧ Tri j l u (x₀+t) y

theorem thin_corners (hR : 1 ≤ R) (BD : Blk Bad R jD lD uD) (x₀ : ℤ) (hs : 0 < s) :
    ThinLevel (coldSpot Bad R jD lD uD s x₀) s := by
  let J := {j : ℤ | ∃ (x y l : ℤ) (u : ℝ), Near jD lD uD (8*s) x y ∧ Blk Bad R j l u ∧
     u ≤ (1/2)^(1600*s) ∧ Tri j l u x y}
  apply corner_cover (J := J) (c := x₀) hs
  · rintro j ⟨x,y,l,u,hn,hb,hu,ht⟩ j' ⟨x',y',l',u',hn',hb',hu',ht'⟩ hj
    have hg := big_sep BD hR (q := 256*s) (by omega : 8*s + 4*(256*s) ≤ 1600*s)
      hb hb' hu hu' ht ht' hn hn' hj
    exact_mod_cast hg
  · rintro t ⟨y,j,l,u,hn,hb,hu,ht⟩
    have hh := big_corner BD hR hb hu ht hn
    refine ⟨j, ⟨_,_,_,_,hn,hb,hu,ht⟩, ?_, ?_⟩
    · exact (tri_iff.mp ht).1
    · exact_mod_cast hh.2.1

end CollatzConjecture.Ceiling.CrossingScales

namespace CollatzConjecture.Ceiling.CrossingScales
open Finset Filter Topology TaoGeom TaoWalk Real
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {q k b l X Y : ℕ} {P : ℕ → Prop} {F : ℕ → ℕ → Prop} {w : ℕ → ℕ}

variable {Bad : ℤ → ℤ → Prop} {jD lD x₀ y₀ : ℤ} {uD : ℝ}

/-- Possible crossing indices. We allow all vertical positions in the
collar over the old top row, independently at every scale. -/
noncomputable def coldTimes (Bad : ℤ → ℤ → Prop) (R : ℕ) (jD lD : ℤ) (uD : ℝ)
    (x₀ : ℤ) (q a W : ℕ) : Finset ℕ :=
  (Icc a (a+W)).filter (fun t => 10*q ≤ ((range (11*q)).filter (fun i =>
    coldSpot Bad R jD lD uD (snowTime q i) (x₀ + 2 + snowTime q i) t)).card)

theorem sparse_cold (hR : 1 ≤ R) (BD : Blk Bad R jD lD uD) (x₀ : ℤ) (q a W : ℕ) :
    2^(29*q) * (coldTimes Bad R jD lD uD x₀ q a W).card ≤ W + ice q^12 := by
  refine snow_pack_window q ?_ _ _
  intro i _
  exact thin_corners hR BD _ (snowTime_pos q i)

theorem sparse_cold_scaled (hR : 1 ≤ R) (BD : Blk Bad R jD lD uD) (x₀ : ℤ) (q a W : ℕ)
    {r : ℝ} (hr : (ice q : ℝ)^12 ≤ r) (hw : (W : ℝ) ≤ 2*ice q*r+1) :
    ((coldTimes Bad R jD lD uD x₀ q a W).card : ℝ) ≤ 4*r/ice q := by
  let T := coldTimes Bad R jD lD uD x₀ q a W
  have hx : (1 : ℝ) ≤ ice q := by exact_mod_cast ice_pos q
  have ho : (1 : ℝ) ≤ r := (one_le_pow₀ hx).trans hr
  have hqr : (ice q : ℝ)^2 * T.card ≤ W + (ice q : ℝ)^12 := by
    have hg : ice q ^ 2 ≤ 2^(29*q) := by
      rw [ice, show (1024:ℕ) = 2^10 by norm_num, ← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast (Nat.mul_le_mul_right T.card hg).trans (sparse_cold hR BD x₀ q a W)
  rw [le_div_iff₀ (by linarith : 0 < (ice q : ℝ))]
  apply le_of_mul_le_mul_left _ (by linarith : 0 < (ice q : ℝ))
  change (ice q : ℝ) * (T.card * (ice q : ℝ)) ≤ _
  nlinarith

end CollatzConjecture.Ceiling.CrossingScales

namespace CollatzConjecture.Ceiling.CrossingScales
open Finset Filter Topology TaoGeom TaoWalk Real
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {q k b l X Y : ℕ} {P : ℕ → Prop} {F : ℕ → ℕ → Prop} {w : ℕ → ℕ}

variable {Bad : ℤ → ℤ → Prop} {jD lD x₀ y₀ : ℤ} {uD : ℝ}

variable {Y₀ : ℕ → ℤ} {W : ℕ}

def iceBreak (Bad : ℤ → ℤ → Prop) (R : ℕ) (x₀ : ℤ) (Y₀ : ℕ → ℤ) (i : ℕ) :=
  ¬ Bad (x₀+i) (Y₀ i) ∨ (¬ ¬ Bad (x₀+i) (Y₀ i) ∧
    ¬ BB Bad R (x₀+i) (Y₀ i) (x₀+(i+1 : ℕ)) (Y₀ (i+1)))

def quiet (Bad : ℤ → ℤ → Prop) (R : ℕ) (x₀ : ℤ) (Y₀ : ℕ → ℤ) (i j : ℕ) :=
  ∀ r ∈ Ico i j, ¬iceBreak Bad R x₀ Y₀ r

theorem frozen_chain (hR : 1 ≤ R) (hB : Blk Bad R jD lD uD)
    (ht : Tri jD lD uD (x₀+i) (Y₀ i))
    (h : quiet Bad R x₀ Y₀ i j) (hi : i ≤ j) :
    Tri jD lD uD (x₀+j) (Y₀ j) := by
  induction j, hi using Nat.le_induction with
  | base => exact ht
  | succ j hj ih =>
    have hu := ih (fun r hr => h r (mem_Ico.mpr
      ⟨(mem_Ico.mp hr).1, (mem_Ico.mp hr).2.trans (Nat.lt_succ_self j)⟩))
    apply (BB_iff hR hB hu _ _).mp
    by_contra hn
    exact h j (mem_Ico.mpr ⟨hj, Nat.lt_succ_self _⟩)
      (Or.inr ⟨not_not.mpr (hB.sub _ _ hu), hn⟩)

theorem frozen_run (hR : 1 ≤ R)
    (hall : ∀ a c, Bad a c → ∃ j l : ℤ, ∃ u : ℝ, Blk Bad R j l u ∧ Tri j l u a c)
    (h : quiet Bad R x₀ Y₀ i j) (hi : i < j)
    (hy : ∀ t < j, Y₀ t + 2 ≤ Y₀ (t+1)) :
    ∃ (a b : ℤ) (u : ℝ), Blk Bad R a b u ∧ Tri a b u (x₀+i) (Y₀ i) ∧
      2 * ((j:ℤ)-i) ≤ b - Y₀ i := by
  have hb : Bad (x₀+i) (Y₀ i) := by
    by_contra hn
    exact h i (mem_Ico.mpr ⟨le_rfl,hi⟩) (Or.inl hn)
  obtain ⟨a,b,u,B,H⟩ := hall _ _ hb
  have hu := (tri_iff.mp (frozen_chain hR B H h hi.le)).2.1
  refine ⟨a,b,u,B,H,?_⟩
  suffices hh : ∀ t, i ≤ t → t ≤ j → 2 * ((t:ℤ)-i) ≤ Y₀ t - Y₀ i by
    have := hh j hi.le le_rfl
    omega
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t _ ih =>
    intro he
    have := hy t he
    have := ih (by omega)
    omega

end CollatzConjecture.Ceiling.CrossingScales

namespace CollatzConjecture.Ceiling.CrossingScales
open Finset Filter Topology TaoGeom TaoWalk Real
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {q k b l X Y : ℕ} {P : ℕ → Prop} {F : ℕ → ℕ → Prop} {w : ℕ → ℕ}

variable {Bad : ℤ → ℤ → Prop} {jD lD x₀ y₀ : ℤ} {uD : ℝ}

variable {Y₀ : ℕ → ℤ} {W : ℕ}

/-- Small exception count forces many silent intervals, without any
probabilistic independence requirement across the scales. -/
theorem quiet_intervals {f : ℕ → ℕ} (hm : Monotone f) (hn : f n ≤ k)
    (h : ((range k).filter (iceBreak Bad R x₀ Y₀)).card ≤ q) :
    n ≤ q + ((range n).filter
      (fun i => quiet Bad R x₀ Y₀ (f i) (f (i+1)))).card := by
  let I := (range n).filter fun i => ¬quiet Bad R x₀ Y₀ (f i) (f (i+1))
  have hg (i : ℕ) (hi : i ∈ I) :
      ∃ r ∈ Ico (f i) (f (i+1)), iceBreak Bad R x₀ Y₀ r := by
    have := (mem_filter.mp hi).2
    unfold quiet at this
    push Not at this
    exact this
  choose! g hw he using hg
  have hc : I.card ≤ q := by
    refine le_trans (card_le_card_of_injOn g ?_ ?_) h
    · intro i hi
      have hh := mem_range.mp (mem_filter.mp hi).1
      exact mem_filter.mpr ⟨mem_range.mpr
        ((mem_Ico.mp (hw i hi)).2.trans_le ((hm hh).trans hn)), he i hi⟩
    · have hlt : ∀ i ∈ I, ∀ j ∈ I, i < j → g i < g j := by
        intro i hi j hj hij
        exact (mem_Ico.mp (hw i hi)).2.trans_le ((hm hij).trans (mem_Ico.mp (hw j hj)).1)
      intro i hi j hj hq
      exact le_antisymm (le_of_not_gt (fun hl => (hlt j hj i hi hl).ne hq.symm))
        (le_of_not_gt (fun hl => (hlt i hi j hj hl).ne hq))
  have hh := card_filter_add_card_filter_not (s := range n)
    (fun i => quiet Bad R x₀ Y₀ (f i) (f (i+1)))
  rw [card_range] at hh
  dsimp [I] at hc
  omega

theorem deep_trial (hR : 1 ≤ R)
    (hall : ∀ a c, Bad a c → ∃ j l : ℤ, ∃ u : ℝ, Blk Bad R j l u ∧ Tri j l u a c)
    (hy : ∀ i < k, Y₀ i + 2 ≤ Y₀ (i+1))
    (h : ((range k).filter (iceBreak Bad R x₀ Y₀)).card ≤ q)
    (hp : 0 < L) (hl : (q+1)*L ≤ k) :
    ∃ i ∈ range (q+1), ∃ (a b : ℤ) (u : ℝ), Blk Bad R a b u ∧
      Tri a b u (x₀+(i*L:ℕ)) (Y₀ (i*L)) ∧ 2*(L:ℤ) ≤ b - Y₀ (i*L) := by
  have hm : Monotone (fun i => i*L) := fun _ _ he => Nat.mul_le_mul_right L he
  have he := quiet_intervals hm hl h
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < ((range (q+1)).filter
    (fun i => quiet Bad R x₀ Y₀ (i*L) ((i+1)*L))).card)
  obtain ⟨hi',hw⟩ := mem_filter.mp hi
  have hh := (hm (show i+1 ≤ q+1 from mem_range.mp hi')).trans hl
  obtain ⟨a,b,u,B,H,hb⟩ := frozen_run hR hall hw
    (by rw [Nat.succ_mul]; omega) (fun t ht => hy t (ht.trans_le hh))
  refine ⟨i,hi',a,b,u,B,H,?_⟩
  rw [Nat.succ_mul, Nat.cast_add] at hb
  omega

end CollatzConjecture.Ceiling.CrossingScales

namespace CollatzConjecture.Ceiling.CrossingScales
open Finset Filter Topology TaoGeom TaoWalk Real
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {q k b l X Y : ℕ} {P : ℕ → Prop} {F : ℕ → ℕ → Prop} {w : ℕ → ℕ}

variable {Bad : ℤ → ℤ → Prop} {jD lD x₀ y₀ : ℤ} {uD : ℝ}

variable {Y₀ : ℕ → ℤ} {W : ℕ}

theorem quiet_cold (hR : 1 ≤ R)
    (hall : ∀ a c, Bad a c → ∃ j l : ℤ, ∃ u : ℝ, Blk Bad R j l u ∧ Tri j l u a c)
    (h : quiet Bad R x₀ Y₀ (t+2+s) (t+2+1024*s)) (hs : 0 < s)
    (hy : ∀ i < t+2+1024*s, Y₀ i + 2 ≤ Y₀ (i+1))
    (hnear : Near jD lD uD (8*s) (x₀+(t+2+s:ℕ)) (Y₀ (t+2+s))) :
    coldSpot Bad R jD lD uD s (x₀+2+s) t := by
  obtain ⟨a,b,u,B,H,hb⟩ := frozen_run hR hall h (by omega) hy
  have he : u ≤ (1/2)^(1600*s) := by
    have hg := (tri_iff.mp H).2.2
    rw [one_div, inv_pow, ← one_div, le_div_iff₀ (by positivity)]
    calc
      _ ≤ u * (2:ℝ)^(b-Y₀ (t+2+s)).toNat :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) B.pos.le
      _ ≤ _ := by
        rw [mul_comm]
        refine le_trans ?_ hg
        apply mul_le_mul_of_nonneg_right _ B.pos.le
        exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  unfold coldSpot
  rw [show x₀+2+s+t=x₀+(t+2+s:ℕ) by omega]
  exact ⟨_,_,_,_,hnear,B,he,H⟩

theorem many_cold (hR : 1 ≤ R)
    (hall : ∀ a c, Bad a c → ∃ j l : ℤ, ∃ u : ℝ, Blk Bad R j l u ∧ Tri j l u a c)
    (hy : ∀ i < k, Y₀ i + 2 ≤ Y₀ (i+1))
    (h : ((range k).filter (iceBreak Bad R x₀ Y₀)).card ≤ q)
    (ht : t ∈ Icc a (a+W)) (hk : t+2+ice q^12 ≤ k)
    (hn : ∀ i < 11*q, Near jD lD uD (8*snowTime q i)
      (x₀+(t+2+snowTime q i:ℕ)) (Y₀ (t+2+snowTime q i))) :
    t ∈ coldTimes Bad R jD lD uD x₀ q a W := by
  let f := fun i => t+2+snowTime q i
  have hm : Monotone f := by
    intro i j hij
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hij)) _
  have hg : f (11*q) ≤ k := by simpa only [f,snowTime_end] using hk
  have he := quiet_intervals hm hg h
  refine mem_filter.mpr ⟨ht,le_trans (b := ((range (11*q)).filter (fun i =>
    quiet Bad R x₀ Y₀ (f i) (f (i+1)))).card) (by omega) (card_le_card ?_)⟩
  intro i hi
  obtain ⟨hl,hh⟩ := mem_filter.mp hi
  have hl' := mem_range.mp hl
  have hh' := (hm hl').trans hg
  have hs : f (i+1) = t+2+1024*snowTime q i := by
    simp only [f,snowTime,snowSpan_succ]
  rw [hs] at hh hh'
  exact mem_filter.mpr ⟨hl, quiet_cold hR hall hh (snowTime_pos _ _)
    (fun j hj => hy j (hj.trans_le hh')) (hn i hl')⟩

end CollatzConjecture.Ceiling.CrossingScales

namespace CollatzConjecture.Ceiling.CrossingScales
open Finset Filter Topology TaoGeom TaoWalk Real
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {q k b l X Y : ℕ} {P : ℕ → Prop} {F : ℕ → ℕ → Prop} {w : ℕ → ℕ}

variable {Bad : ℤ → ℤ → Prop} {jD lD x₀ y₀ : ℤ} {uD : ℝ}

variable {Y₀ : ℕ → ℤ} {W : ℕ}

theorem cold_cross (hR : 1 ≤ R) (BD : Blk Bad R jD lD uD) (x₀ y₀ : ℤ)
    {r : ℝ} (hr : (ice q : ℝ)^12 ≤ r) (hw : (W : ℝ) ≤ 2*ice q*r+1)
    (ha : r^2/16 ≤ 2*(a:ℝ)+2) (hk : a+W+2 ≤ K) :
    PE K (fun h => if ∃ t ∈ coldTimes Bad R jD lD uD x₀ q a W,
        Cross lD y₀ (t+2) h then 1 else 0) [] ≤ 128 / (ice q:ℝ) := by
  let T := coldTimes Bad R jD lD uD x₀ q a W
  have hp : (0:ℝ) < ice q := by exact_mod_cast ice_pos q
  have hr' : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hz : ∀ t ∈ T, a ≤ t ∧ t ≤ a+W :=
    fun t ht => mem_Icc.mp (mem_filter.mp ht).1
  have hcnt := sparse_cold_scaled hR BD x₀ q a W hr hw
  refine (cross_union _ _ T K (fun t ht => by have := hz t ht; omega)).trans ?_
  calc
    _ ≤ ∑ _t ∈ T, 32/r := by
      apply sum_le_sum
      intro t ht
      have hat : (a:ℝ) ≤ t := by exact_mod_cast (hz t ht).1
      have hs : r/4 ≤ √(2*(t:ℝ)+2) := by
        rw [← sqrt_sq (show 0 ≤ r/4 by positivity)]
        exact sqrt_le_sqrt (by linarith)
      rw [div_le_div_iff₀ (by positivity) hr']
      linarith
    _ = (T.card:ℝ) * (32/r) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (4*r/ice q)*(32/r) := mul_le_mul_of_nonneg_right hcnt (by positivity)
    _ = _ := by field_simp; ring

end CollatzConjecture.Ceiling.CrossingScales

namespace CollatzConjecture.Ceiling.CrossingScales
open Finset Filter Topology TaoGeom TaoWalk Real
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {q k b l X Y : ℕ} {P : ℕ → Prop} {F : ℕ → ℕ → Prop} {w : ℕ → ℕ}

variable {Bad : ℤ → ℤ → Prop} {jD lD x₀ y₀ : ℤ} {uD : ℝ}

variable {Y₀ : ℕ → ℤ} {W : ℕ}

theorem ice_high (hq : 1 ≤ q) : 1024 ≤ ice q :=
  (show 1024 = 1024^1 from (pow_one _).symm).trans_le
    (Nat.pow_le_pow_right (by decide) hq)

theorem frost_room {X r : ℝ} (hX : 1024 ≤ X) (hr : X^13 ≤ r) :
    X^12 ≤ r ∧ 32*X^3 ≤ r ∧ 1000*X+100*X^12+100*(8*X^12) ≤ r := by
  have hp : 1 ≤ X := by linarith
  have h1 := one_le_pow₀ (n := 12) hp
  have h2 : X^3 ≤ X^12 := pow_le_pow_right₀ hp (by decide)
  have h3 : 1000*X ≤ X^12 := by
    calc
      _ ≤ X^2 := by nlinarith
      _ ≤ _ := pow_le_pow_right₀ hp (by decide)
  have h4 : 1024*X^12 ≤ r := by
    refine le_trans ?_ hr
    rw [pow_succ X 12,mul_comm (X^12)]
    exact mul_le_mul_of_nonneg_right hX (by linarith)
  exact ⟨by linarith, by linarith, by linarith⟩

theorem frost_root (hq : 1 ≤ q) (hl : 2*((ice q^26:ℕ):ℤ) ≤ lD-y₀) :
    ∃ r : ℝ, (ice q:ℝ)^13 ≤ r ∧ r^2=((lD-y₀:ℤ):ℝ)+1 ∧ 0 < r := by
  have hh : 2*(ice q:ℝ)^26 ≤ ((lD-y₀:ℤ):ℝ) := by exact_mod_cast hl
  have hx : (1024:ℝ) ≤ ice q := by exact_mod_cast ice_high hq
  have hp : (0:ℝ) ≤ ((lD-y₀:ℤ):ℝ) := le_trans (by positivity) hh
  refine ⟨√(((lD-y₀:ℤ):ℝ)+1),?_,sq_sqrt (by positivity),sqrt_pos.mpr (by positivity)⟩
  rw [← sqrt_sq (show 0 ≤ (ice q:ℝ)^13 by positivity)]
  apply sqrt_le_sqrt
  rw [← pow_mul]
  norm_num
  push_cast at hh hp
  linarith only [hh,hp]

end CollatzConjecture.Ceiling.CrossingScales

namespace CollatzConjecture.Ceiling.CrossingScales
open Finset Filter Topology TaoGeom TaoWalk Real
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {q k b l X Y : ℕ} {P : ℕ → Prop} {F : ℕ → ℕ → Prop} {w : ℕ → ℕ}

variable {Bad : ℤ → ℤ → Prop} {jD lD x₀ y₀ : ℤ} {uD : ℝ}

variable {Y₀ : ℕ → ℤ} {W : ℕ}

noncomputable def gust (A : List ℕ → Prop) (h : List ℕ) : ℝ := if A h then 1 else 0
noncomputable def storm (K : ℕ) (A : List ℕ → Prop) := PE K (gust A) []

variable {A B : List ℕ → Prop}

theorem gust_01 (A : List ℕ → Prop) (h : List ℕ) : 0 ≤ gust A h ∧ gust A h ≤ 1 := by
  unfold gust; split <;> norm_num

theorem gust_abs (A : List ℕ → Prop) (h : List ℕ) : |gust A h| ≤ 1 :=
  (abs_of_nonneg (gust_01 _ _).1).le.trans (gust_01 _ _).2

theorem storm_mono (hab : ∀ h : List ℕ, h.length = K → (∀ b ∈ h, 2 ≤ b) → A h → B h) :
    storm K A ≤ storm K B := by
  unfold storm
  rw [PE_ae _ (gust A) [] (by simp)]
  refine PE_mono (C := 1) (fun h => ?_) (gust_abs B) (fun h => ?_) []
  · split
    · exact gust_abs _ _
    · norm_num
  · split
    next hc =>
      by_cases ha : A h
      · have hb := hab h (by simpa using hc.1) hc.2 ha
        simp [gust,ha,hb]
      · simp only [gust,ite_eq_right ha]
        split <;> norm_num
    · exact (gust_01 _ _).1

theorem storm_or (K : ℕ) (A B : List ℕ → Prop) :
    storm K (fun h => A h ∨ B h) ≤ storm K A + storm K B := by
  unfold storm
  rw [← PE_add_fun (gust_abs A) (gust_abs B)]
  refine PE_mono (C := 2) (fun h => (gust_abs _ _).trans (by norm_num))
    (fun h => (abs_add_le ..).trans ?_) (fun h => ?_) []
  · exact (add_le_add (gust_abs A h) (gust_abs B h)).trans (by norm_num)
  · unfold gust
    by_cases ha : A h <;> by_cases hb : B h <;> simp [ha,hb]

theorem storm_union (K : ℕ) {ι : Type*} (T : Finset ι) (G : ι → List ℕ → Prop) :
    storm K (fun h => ∃ i ∈ T, G i h) ≤ ∑ i ∈ T, storm K (G i) := by
  classical
  induction T using Finset.induction_on with
  | empty => unfold storm gust; simp [PE_const]
  | @insert a T h ih =>
    rw [sum_insert h]
    simp only [exists_mem_insert]
    exact (storm_or K _ _).trans (add_le_add le_rfl ih)

end CollatzConjecture.Ceiling.CrossingScales

namespace CollatzConjecture.Ceiling.CrossingScales
open Finset Filter Topology TaoGeom TaoWalk Real
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {q k b l X Y : ℕ} {P : ℕ → Prop} {F : ℕ → ℕ → Prop} {w : ℕ → ℕ}

variable {Bad : ℤ → ℤ → Prop} {jD lD x₀ y₀ : ℤ} {uD : ℝ}

variable {Y₀ : ℕ → ℤ} {W : ℕ}

def scarce (Bad : ℤ → ℤ → Prop) (R : ℕ) (x₀ y₀ : ℤ) (K q : ℕ) (h : List ℕ) :=
  ((range K).filter (iceBreak Bad R x₀ (fun i => y₀+pS i h))).card ≤ q

def whiteTop (lD y₀ : ℤ) (a W s : ℕ) (h : List ℕ) :=
  ∃ t, a ≤ t ∧ t ≤ a + W ∧ Cross lD y₀ (t+2) h ∧
        lD + s + ↑(7*s:ℕ) < y₀ + pS (t + 2 + s) h

def through (lD y₀ : ℤ) (a W : ℕ) (h : List ℕ) :=
  ∃ t, a ≤ t ∧ t ≤ a + W ∧ Cross lD y₀ (t+2) h

def under (Bad : ℤ → ℤ → Prop) (R : ℕ) (jD lD : ℤ) (uD : ℝ)
    (x₀ y₀ : ℤ) (q a W : ℕ) (h : List ℕ) :=
  ∃ t ∈ coldTimes Bad R jD lD uD x₀ q a W, Cross lD y₀ (t+2) h

theorem frost_near (BD : Blk Bad R jD lD uD) (hT : Tri jD lD uD x₀ y₀)
    (hm : 15 * ((a+W+2+ice q^12:ℕ):ℤ) ≤ 4 * (lD-y₀))
    (hf : jD+8*(ice q:ℤ)^12 ≤ x₀+a+2)
    (hk : a+W+2+ice q^12 ≤ K) {h : List ℕ} (ht : a ≤ t) (ht' : t ≤ a+W)
    (ha : Cross lD y₀ (t+2) h) (hs : s ≤ ice q^12)
    (hy : ∀ i < K, y₀+pS i h+2 ≤ y₀+pS (i+1) h)
    (he : ¬whiteTop lD y₀ a W s h) :
    Near jD lD uD (8*s) (x₀+(t+2+s:ℕ)) (y₀+pS (t+2+s) h) := by
  have hh : ∀ i : ℕ, t+2+i ≤ K → lD < y₀+pS (t+2+i) h := by
    intro i
    induction i with
    | zero => intro; exact ha.2
    | succ i ih =>
      intro hi
      have := ih (by omega)
      have := hy (t+2+i) (by omega)
      rw [show t+2+(i+1) = t+2+i+1 by omega]
      omega
  have hq : (s:ℤ) ≤ (ice q:ℤ)^12 := by exact_mod_cast hs
  refine ⟨hh s (by omega),?_,by omega,nine_pow_le BD.pos hT hm ?_⟩
  · have := not_lt.mp (fun hlt => he ⟨t,ht,ht',ha,hlt⟩ :
      ¬lD+s+↑(7*s:ℕ) < y₀+pS (t+2+s) h)
    omega
  · have := (tri_iff.mp hT).1
    omega

theorem scarce_cases (hR : 1 ≤ R)
    (hall : ∀ a c, Bad a c → ∃ j l : ℤ, ∃ u : ℝ, Blk Bad R j l u ∧ Tri j l u a c)
    (BD : Blk Bad R jD lD uD) (hT : Tri jD lD uD x₀ y₀)
    (hm : 15 * ((a+W+2+ice q^12:ℕ):ℤ) ≤ 4 * (lD-y₀))
    (hf : jD+8*(ice q:ℤ)^12 ≤ x₀+a+2)
    (hk : a+W+2+ice q^12 ≤ K) :
    storm K (scarce Bad R x₀ y₀ K q) ≤
      storm K (fun h => ¬through lD y₀ a W h) +
      (storm K (under Bad R jD lD uD x₀ y₀ q a W) +
       ∑ i ∈ range (11*q), storm K (whiteTop lD y₀ a W (snowTime q i))) := by
  refine le_trans ?_ ((storm_or _ _ _).trans (add_le_add le_rfl
    ((storm_or _ _ _).trans (add_le_add le_rfl
      (storm_union K (range (11*q)) (fun i => whiteTop lD y₀ a W (snowTime q i)))))))
  apply storm_mono
  intro h he hh hs
  by_cases hu : through lD y₀ a W h
  · right
    obtain ⟨t,ht,ht',hc⟩ := hu
    by_cases hw : ∃ i ∈ range (11*q), whiteTop lD y₀ a W (snowTime q i) h
    · exact Or.inr hw
    have hy : ∀ i < K, y₀+pS i h+2 ≤ y₀+pS (i+1) h := by
      intro i hi
      have := pS_succ_ge h hh (show i < h.length by omega)
      omega
    refine Or.inl ⟨t,many_cold hR hall hy hs (mem_Icc.mpr ⟨ht,ht'⟩) (by omega) ?_, hc⟩
    exact fun i hi => frost_near BD hT hm hf hk ht ht' hc (snowTime_le hi.le) hy
      (fun he => hw ⟨i,mem_range.mpr hi,he⟩)
  · exact Or.inl hu

end CollatzConjecture.Ceiling.CrossingScales

namespace CollatzConjecture.Ceiling.CrossingScales
open Finset Filter Topology TaoGeom TaoWalk Real
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {q k b l X Y : ℕ} {P : ℕ → Prop} {F : ℕ → ℕ → Prop} {w : ℕ → ℕ}

variable {Bad : ℤ → ℤ → Prop} {jD lD x₀ y₀ : ℤ} {uD : ℝ}

variable {Y₀ : ℕ → ℤ} {W : ℕ}

/-- Specialize the window part of jtsonis's b710_le, independent of the
triangle count. Here the width parameter grows with the number of scales. -/
theorem frost_window (hy : y₀ ≤ lD) (hk : a+W+2 ≤ K)
    {M r : ℝ} (hM : 1 ≤ M) (hr : 32 * M ^ 3 ≤ r)
    (hs : ((lD-y₀:ℤ):ℝ) + 1 ≤ r ^ 2)
    (hn1 : 4 * M * r ≤ ((lD-y₀ + 1 - ((4 * (a + 1) : ℕ) : ℤ) : ℤ) : ℝ))
    (hn2 : 4 * M * r ≤ ((((4 * (a + W + 2) : ℕ) : ℤ) - (lD-y₀) : ℤ) : ℝ)) :
    PE K (fun h => if ∃ t, a ≤ t ∧ t ≤ a + W ∧ Cross lD y₀ (t + 2) h then 0 else 1) [] ≤
      2/M := by
  set s := lD - y₀
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hM3 : M ≤ M ^ 3 := by nlinarith
  have hr0 : 0 < r := by nlinarith
  have hrM : 32 * M ≤ r := by nlinarith
  set δ := 2 * M / r with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := by rw [hδ, div_le_iff₀ hr0]; nlinarith
  -- window
  have hwin := window_gauss s a W hδ0 hδ1 (by positivity : (0 : ℝ) ≤ 4 * M * r) hn1 hn2
  have hexp : -(δ - 2 * δ ^ 2) * (4 * M * r) + δ ^ 2 * (s + 1) ≤ 1 - 4 * M ^ 2 := by
    have e1 : δ * (4 * M * r) = 8 * M ^ 2 := by rw [hδ]; field_simp; ring
    have e2 : δ ^ 2 * (4 * M * r) = 16 * M ^ 3 / r := by rw [hδ]; field_simp; ring
    have e3 : 16 * M ^ 3 / r ≤ 1 / 2 := by rw [div_le_iff₀ hr0]; linarith
    have e4 : δ ^ 2 * (s + 1) ≤ 4 * M ^ 2 := by
      rw [hδ, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg M]
    nlinarith
  have hwin' := hwin.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hexp) zero_le_two)
  refine ((cross_window lD y₀ hy a W K hk hδ0 (by linarith)).trans hwin').trans ?_
  rw [show 1-4*M^2=-(4*M^2-1) by ring,exp_neg,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith)
    ((show M ≤ 4*M^2-1+1 by nlinarith).trans (add_one_le_exp _))

end CollatzConjecture.Ceiling.CrossingScales

namespace CollatzConjecture.Ceiling.CrossingScales
open Finset Filter Topology TaoGeom TaoWalk Real
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {q k b l X Y : ℕ} {P : ℕ → Prop} {F : ℕ → ℕ → Prop} {w : ℕ → ℕ}

variable {Bad : ℤ → ℤ → Prop} {jD lD x₀ y₀ : ℤ} {uD : ℝ}

variable {Y₀ : ℕ → ℤ} {W : ℕ}

lemma frost_tail (s : ℕ) :
    (2*(s:ℝ)+4)*s ≤ 4*2^s := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    by_cases h : s ≤ 1
    · interval_cases s <;> norm_num
    have hg : (2:ℝ) ≤ s := by exact_mod_cast (show 2 ≤ s by omega)
    rw [pow_succ,Nat.cast_succ]
    nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 2) hg]

lemma frost_z (s : ℕ) : (s:ℝ) ≤ 2*(3/2)^s := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith [one_le_pow₀ (n := s) (by norm_num : (1:ℝ) ≤ 3/2)]

theorem frost_vertical (hy : y₀ ≤ lD) (hs : 0 < s) (hK : a+W+2+s ≤ K) :
    PE K (fun h => if ∃ t, a ≤ t ∧ t ≤ a + W ∧ Cross lD y₀ (t + 2) h ∧
        lD + s + ↑(7*s:ℕ) < y₀ + pS (t + 2 + s) h then 1 else 0) [] ≤
      6 / (s:ℝ) := by
  refine (cross_vertical lD y₀ hy s (7*s) s a W K hK
    (by norm_num : (1:ℝ) ≤ 3/2) (by norm_num)).trans ?_
  have h1 : (2*(s:ℝ)+4)*(1/2)^s ≤ 4/s := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    exact frost_tail s
  have h2 : (2/3:ℝ)^s ≤ 2/s := by
    rw [show (2/3:ℝ)=(3/2:ℝ)⁻¹ by norm_num,inv_pow,← one_div,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact frost_z s
  rw [show (6:ℝ)=4+2 by norm_num,add_div]
  exact add_le_add h1 ((ztail_le s s (7*s) (by omega)).trans h2)

end CollatzConjecture.Ceiling.CrossingScales

namespace CollatzConjecture.Ceiling.CrossingScales
open Finset Filter Topology TaoGeom TaoWalk Real
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {q k b l X Y : ℕ} {P : ℕ → Prop} {F : ℕ → ℕ → Prop} {w : ℕ → ℕ}

variable {Bad : ℤ → ℤ → Prop} {jD lD x₀ y₀ : ℤ} {uD : ℝ}

variable {Y₀ : ℕ → ℤ} {W : ℕ}

theorem warm_scales (hy : y₀ ≤ lD) (q : ℕ) (hk : a+W+2+ice q^12 ≤ K) :
    ∑ i ∈ range (11*q), storm K (whiteTop lD y₀ a W (snowTime q i)) ≤
      (11*(q:ℝ))*(6/(ice q:ℝ)) := by
  calc
    _ ≤ ∑ _i ∈ range (11*q), 6/(ice q:ℝ) := by
      refine sum_le_sum fun i hi => ?_
      have he := snowTime_le (mem_range.mp hi).le
      have hh := Nat.add_le_add_left he (a+W+2)
      exact (frost_vertical hy (snowTime_pos _ _) (hh.trans hk)).trans
        (div_le_div_of_nonneg_left (by norm_num)
          (by exact_mod_cast ice_pos q) (by exact_mod_cast snowTime_ge q i))
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; push_cast; rfl

theorem storm_deep (hR : 1 ≤ R)
    (hall : ∀ a c, Bad a c → ∃ j l : ℤ, ∃ u : ℝ, Blk Bad R j l u ∧ Tri j l u a c)
    (BD : Blk Bad R jD lD uD) (hT : Tri jD lD uD x₀ y₀) (hq : 1 ≤ q)
    (hl : 2*((ice q^26:ℕ):ℤ) ≤ lD-y₀) (hk : 4*(lD-y₀) ≤ 15*(K:ℤ)) :
    storm K (scarce Bad R x₀ y₀ K q) ≤ (130+66*(q:ℝ))/(ice q:ℝ) := by
  obtain ⟨r, hr, hs, hp⟩ := frost_root hq hl
  have hx : (1024:ℝ) ≤ ice q := by exact_mod_cast ice_high hq
  have hM : (1:ℝ) ≤ ice q := by linarith
  obtain ⟨hr',hr2,hr3⟩ := frost_room hx hr
  obtain ⟨w1,w2,w3⟩ := window_arith hM (by positivity) (by positivity) hs hr3
  obtain ⟨a,W,h1,h2,h3,h4,h5,h6⟩ := window_choice (lD-y₀) (M := ice q) (r := r)
    (by positivity) hp.le w1
  have hm : 15 * ((a+W+2+ice q^12:ℕ):ℤ) ≤ 4 * (lD-y₀) := by
    have e : (15:ℝ) * ((a+W+2+ice q^12:ℕ):ℝ) ≤ 4 * ((lD-y₀:ℤ):ℝ) := by
      push_cast only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_pow]
      linarith only [w2,h6]
    exact_mod_cast e
  have he : a+W+2+ice q^12 ≤ K := by omega
  have hf : jD+8*(ice q:ℤ)^12 ≤ x₀+a+2 := by
    have hh : 8*(ice q:ℝ)^12 ≤ (a:ℝ)+2 := by linarith only [w3,h5]
    have hi : 8*(ice q:ℤ)^12 ≤ (a:ℤ)+2 := by exact_mod_cast hh
    have := (tri_iff.mp hT).1
    omega
  have hy := (tri_iff.mp hT).2.1
  have ha : a+W+2 ≤ K := by omega
  have hw : storm K (fun h => ¬through lD y₀ a W h) ≤ 2/(ice q:ℝ) := by
    refine le_trans (le_of_eq ?_) (frost_window hy ha hM hr2 hs.ge h1 h2)
    unfold storm
    refine congrArg (fun F => PE K F []) (funext fun h => ?_)
    by_cases hh : through lD y₀ a W h <;> unfold through at hh <;> simp [gust,through,hh]
  have hc : storm K (under Bad R jD lD uD x₀ y₀ q a W) ≤ 128/(ice q:ℝ) := by
    refine le_trans (le_of_eq ?_) (cold_cross hR BD x₀ y₀ hr' h3 h4 ha)
    unfold storm
    refine congrArg (fun F => PE K F []) (funext fun h => ?_)
    by_cases hh : under Bad R jD lD uD x₀ y₀ q a W h <;> unfold under at hh <;>
      simp [gust,under,hh]
  refine (scarce_cases hR hall BD hT hm hf he).trans ?_
  refine (add_le_add hw (add_le_add hc
    (warm_scales hy q he))).trans ?_
  exact le_of_eq (by ring)

end CollatzConjecture.Ceiling.CrossingScales

namespace CollatzConjecture.Ceiling.CrossingScales
open Finset Filter Topology TaoGeom TaoWalk Real
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {q k b l X Y : ℕ} {P : ℕ → Prop} {F : ℕ → ℕ → Prop} {w : ℕ → ℕ}

variable {Bad : ℤ → ℤ → Prop} {jD lD x₀ y₀ : ℤ} {uD : ℝ}

variable {Y₀ : ℕ → ℤ} {W : ℕ}

theorem snow_suffix_height (l h : List ℕ) (s : ℕ) :
    pS (h.length+s) (l++h) = pS s l + h.sum := by
  unfold pS
  rw [List.length_append, show l.length+h.length-(h.length+s)=l.length-s by omega,
    List.drop_append_of_le_length (Nat.sub_le _ _),List.sum_append]

theorem snow_suffix {l h : List ℕ} (ht : h.length=t)
    (hs : scarce Bad R x₀ y₀ (t+k) q (l++h)) :
    scarce Bad R (x₀+t) (y₀+h.sum) k q l := by
  subst t
  unfold scarce at *
  refine le_trans (card_le_card_of_injOn (fun s => h.length + s) ?_ ?_) hs
  · intro s hs
    obtain ⟨hl,he⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.add_lt_add_left (mem_range.mp hl) _),?_⟩
    simp only [iceBreak, Nat.add_assoc h.length s 1, snow_suffix_height,Nat.cast_add] at he ⊢
    ring_nf at he ⊢
    exact he
  · exact fun _ _ _ _ hh => Nat.add_left_cancel hh

theorem storm_split {A : List ℕ → Prop} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ p : List ℕ, p.length=t → storm k (fun l => A (l++p)) ≤ C) :
    storm (t+k) A ≤ C := by
  unfold storm
  rw [PE_add]
  let F := fun p : List ℕ => if p.length=t then PE k (gust A) p else 0
  have he : PE t (PE k (gust A)) [] = PE t F [] := by
    refine PE_congr_len (fun p hp => ?_)
    simp [F,hp]
  rw [he, ← PE_const C t []]
  refine PE_mono (C := 1+C) (fun p => ?_) (fun _ => ?_) (fun p => ?_) []
  · dsimp [F]
    split
    · exact (PE_abs_le (gust_abs A) p).trans (by linarith)
    · rw [abs_zero]; linarith
  · rw [abs_of_nonneg hC]; linarith
  · dsimp [F]
    split
    next ht =>
      rw [PE_shift]
      exact h p ht
    · exact hC

end CollatzConjecture.Ceiling.CrossingScales

namespace CollatzConjecture.Ceiling.CrossingScales
open Finset Filter Topology TaoGeom TaoWalk Real
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {q k b l X Y : ℕ} {P : ℕ → Prop} {F : ℕ → ℕ → Prop} {w : ℕ → ℕ}

variable {Bad : ℤ → ℤ → Prop} {jD lD x₀ y₀ : ℤ} {uD : ℝ}

variable {Y₀ : ℕ → ℤ} {W : ℕ}

def iceTrial (Bad : ℤ → ℤ → Prop) (R : ℕ) (x₀ y₀ : ℤ) (K q t : ℕ) (h : List ℕ) :=
  scarce Bad R x₀ y₀ K q h ∧ ∃ (a b : ℤ) (u : ℝ), Blk Bad R a b u ∧
    Tri a b u (x₀+t) (y₀+pS t h) ∧ 2*((ice q^26:ℕ):ℤ) ≤ b - (y₀+pS t h)

theorem early_trial (hR : 1 ≤ R)
    (hall : ∀ a c, Bad a c → ∃ j l : ℤ, ∃ u : ℝ, Blk Bad R j l u ∧ Tri j l u a c)
    {e : ℤ} (hstrip : ∀ x y, Bad x y → x < e) (hq : 1 ≤ q)
    (he : 64*(e-(x₀+t)) ≤ 75*(k:ℤ)) :
    storm (t+k) (iceTrial Bad R x₀ y₀ (t+k) q t) ≤ (130+66*(q:ℝ))/(ice q:ℝ) := by
  apply storm_split (by positivity)
  intro p hp
  have hn : ∀ l, pS t (l++p) = p.sum := fun l =>
    (pS_app l p hp.ge).trans (by rw [← hp,pS_len])
  by_cases hv : ∃ (a b : ℤ) (u : ℝ), Blk Bad R a b u ∧
      Tri a b u (x₀+t) (y₀+p.sum) ∧ 2*((ice q^26:ℕ):ℤ) ≤ b-(y₀+p.sum)
  · obtain ⟨a,b,u,B,H,hl⟩ := hv
    have hc : x₀+t < e := hstrip _ _ (B.sub _ _ H)
    have hm := depth_lt hstrip B H (K := (e-(x₀+t)).toNat) (by omega)
    refine le_trans ?_ (storm_deep hR hall B H hq hl (K := k) (by omega))
    exact storm_mono (fun _ _ _ h => snow_suffix hp h.1)
  · have hb : ∀ l, ¬iceTrial Bad R x₀ y₀ (t+k) q t (l++p) := by
      intro l h
      exact hv (by simpa only [hn] using h.2)
    unfold storm gust
    simp [hb,PE_const,show (0:ℝ) ≤ (130+66*(q:ℝ))/ice q by positivity]

theorem trial_fits (hq : 1 ≤ q) (hM : ice q^32 ≤ M) :
    32*((q+1)*ice q^26) ≤ M := by
  have he : q+1 ≤ ice q := by
    clear hM hq
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [show ice (q+1) = ice q*1024 by unfold ice; rw [pow_succ]]
      omega
  have hr := ice_high hq
  have hh : 32 ≤ ice q^5 := (show 32 ≤ ice q by omega).trans
    (Nat.le_self_pow (by decide) _)
  calc
    _ ≤ 32*(ice q*ice q^26) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he)
    _ ≤ ice q^5*(ice q*ice q^26) := Nat.mul_le_mul_right _ hh
    _ = ice q^32 := by rw [← pow_succ' (ice q) 26,← pow_add]
    _ ≤ _ := hM

theorem scarce_trials (hR : 1 ≤ R)
    (hall : ∀ a c, Bad a c → ∃ j l : ℤ, ∃ u : ℝ, Blk Bad R j l u ∧ Tri j l u a c)
    {e : ℤ} (hstrip : ∀ x y, Bad x y → x < e) (hq : 1 ≤ q)
    (hM : ice q^32 ≤ M) (he : x₀+M=e) (hk : K=15*M/16) :
    storm K (scarce Bad R x₀ y₀ K q) ≤
      ((q:ℝ)+1)*((130+66*(q:ℝ))/(ice q:ℝ)) := by
  let L := ice q^26
  have hp : 0 < L := pow_pos (ice_pos _) _
  have ht : 32*((q+1)*L) ≤ M := trial_fits hq hM
  have hpos : 0 < (q+1)*L := by positivity
  have hv : (q+1)*L ≤ K := by omega
  refine le_trans ?_ ((storm_union K (range (q+1)) (fun i =>
    iceTrial Bad R x₀ y₀ K q (i*L))).trans ?_)
  · apply storm_mono
    intro h hl hh hs
    have hy : ∀ i < K, y₀+pS i h+2 ≤ y₀+pS (i+1) h := by
      intro i hi
      have := pS_succ_ge h hh (show i < h.length by omega)
      omega
    obtain ⟨i,hi,hb⟩ := deep_trial hR hall hy hs hp hv
    exact ⟨i,hi,hs,hb⟩
  · have hb : ∀ i ∈ range (q+1), storm K (iceTrial Bad R x₀ y₀ K q (i*L)) ≤
        (130+66*(q:ℝ))/(ice q:ℝ) := by
      intro i hi
      have hw : i*L ≤ (q+1)*L := Nat.mul_le_mul_right _ (mem_range.mp hi).le
      have ha : K = i*L+(K-i*L) := by omega
      rw [ha]
      refine early_trial hR hall hstrip hq ?_
      omega
    refine (sum_le_sum hb).trans ?_
    rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]

end CollatzConjecture.Ceiling.CrossingScales

namespace CollatzConjecture.Ceiling.CrossingScales
open Finset Filter Topology TaoGeom TaoWalk Real
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {q k b l X Y : ℕ} {P : ℕ → Prop} {F : ℕ → ℕ → Prop} {w : ℕ → ℕ}

variable {Bad : ℤ → ℤ → Prop} {jD lD x₀ y₀ : ℤ} {uD : ℝ}

variable {Y₀ : ℕ → ℤ} {W : ℕ}

theorem scarce_count (x y : ℤ) {h : List ℕ} (hl : h.length=K)
    (hc : Ep (fun a c => ¬Bad a c) (BB Bad R) x y h + Gc (WB Bad) x y h ≤ q) :
    scarce Bad R x y K q h := by
  subst K
  rw [Ep_eq_sum,Gc_eq_sum] at hc
  rw [add_comm] at hc
  refine le_trans ?_ hc
  refine le_trans ?_ (card_union_le _ _)
  apply card_le_card
  intro i hi
  simp only [mem_union,mem_filter]
  obtain ⟨hl,hg|hg⟩ := mem_filter.mp hi
  · exact Or.inl ⟨hl,by simpa [WB] using hg⟩
  · exact Or.inr ⟨hl,hg⟩

/-- Use the episode estimate exactly as in jtsonis's case3_damping.
Only the residual event is changed. -/
theorem frost_count {X1 : ℤ}
    (hall : ∀ a c, a ≤ X1 → Bad a c → ∃ j l : ℤ, ∃ u : ℝ, Blk Bad R j l u ∧ Tri j l u a c)
    (hR : 1 ≤ R) (x y : ℤ) (m g0 k : ℕ) (hX : x + k ≤ X1)
    {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hαβ : α / β + α * ((R + 1) * (1 / 2) ^ R) ≤ 1)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    Qrec (wt (WB Bad) lam) (fun _ _ => 1) k x y ≤ (1 - (1 - exp (-lam)) / 4) ^ g0 +
      (α⁻¹) ^ m * β ^ (g0 + 1) + storm k (scarce Bad R x y k (m+g0)) := by
  have hw : ∀ a c : ℤ, WB Bad (a + 1) (c + 3) ↔ ¬ Bad a c := fun a c => by simp [WB]
  have h1 := Qrec_episode_bound (W := WB Bad) (B := BB Bad R) (L := BL Bad R) (R := R) (X1 := X1)
    x y
    (fun a c ha hb => bb_in hall a c ha (by rwa [hw] at hb))
    (fun a c a' c' ha hb hB => by
      obtain ⟨h1, h2, h3⟩ := bb_cons hall hR a c a' c' ha (by rwa [hw] at hb) hB
      exact ⟨by rwa [hw], h2, h3⟩)
    (fun a c a' c' ha hb hB => bb_top hall hR a c a' c' ha (by rwa [hw] at hb) hB)
    (fun a c b ha hb hB htop => by
      rw [hw]; exact bb_exit hall hR a c b ha (by rwa [hw] at hb) hB htop)
    hα hβ hαβ hlam m g0 k (by omega)
  rw [WB_shift] at h1
  refine h1.trans (add_le_add le_rfl ?_)
  let A := fun h => Ep (fun a c => ¬Bad a c) (BB Bad R) x y h < m ∧ Gc (WB Bad) x y h < g0
  refine le_trans (b := storm k A) (le_of_eq ?_) (storm_mono ?_)
  · unfold storm
    refine congrArg (fun F => PE k F []) (funext fun h => ?_)
    by_cases hA : A h <;> unfold A at hA <;> simp [gust,A,hA]
  · intro h hl _ ha
    unfold A at ha
    exact scarce_count _ _ hl (by omega)

end CollatzConjecture.Ceiling.CrossingScales

namespace CollatzConjecture.Ceiling.CrossingScales
open Finset Filter Topology TaoGeom TaoWalk Real
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {q k b l X Y : ℕ} {P : ℕ → Prop} {F : ℕ → ℕ → Prop} {w : ℕ → ℕ}

variable {Bad : ℤ → ℤ → Prop} {jD lD x₀ y₀ : ℤ} {uD : ℝ}

variable {Y₀ : ℕ → ℤ} {W : ℕ}

noncomputable def frostRate (lam : ℝ) := 1 - (1 - exp (-lam))/4

lemma frost_range {lam : ℝ} (hlam : 0 < lam) :
    1/2 ≤ frostRate lam ∧ frostRate lam < 1 := by
  unfold frostRate
  have he : exp (-lam) < 1 := exp_lt_one_iff.mpr (by linarith)
  constructor <;> linarith [exp_pos (-lam)]

theorem residual_price (q : ℕ) :
    ((q:ℝ)+1)*((130+66*(q:ℝ))/(ice q:ℝ)) ≤ 130*(1/2:ℝ)^q := by
  have hp : (q:ℝ)+1 ≤ 2^q := by
    induction q with
    | zero => norm_num
    | succ q ih =>
      rw [pow_succ,Nat.cast_succ]; linarith [Nat.cast_nonneg (α := ℝ) q]
  rw [← mul_div_assoc]
  calc
    _ ≤ (2^q*(130*2^q))/(ice q:ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul hp (by linarith [Nat.cast_nonneg (α := ℝ) q])
        (by positivity) (by positivity)) (by positivity)
    _ = 130*((4:ℝ)/1024)^q := by
      unfold ice
      rw [show (4:ℝ)=2*2 by norm_num,div_pow,mul_pow,Nat.cast_pow,Nat.cast_ofNat]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
      (by norm_num)

theorem frost_price (g : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    (1-(1-exp (-lam))/4)^g + ((2:ℝ)⁻¹)^(3*g)*4^(g+1) +
      ((↑(4*g:ℕ):ℝ)+1)*((130+66*(↑(4*g:ℕ):ℝ))/(ice (4*g):ℝ)) ≤
      135*frostRate lam^g := by
  have hv := (frost_range hlam).1
  have hd : (1/2:ℝ)^g ≤ frostRate lam^g := pow_le_pow_left₀ (by norm_num) hv _
  have hs : (1/2:ℝ)^(4*g) ≤ (1/2:ℝ)^g :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have he : ((2:ℝ)⁻¹)^(3*g)*4^(g+1)=4*(1/2:ℝ)^g := by
    rw [pow_mul,pow_succ (4:ℝ),← mul_assoc,← mul_pow]
    norm_num
    ring
  refine (add_le_add le_rfl (residual_price (4*g))).trans ?_
  rw [he]
  change frostRate lam^g + _ + _ ≤ _
  linarith

end CollatzConjecture.Ceiling.CrossingScales

namespace CollatzConjecture.Ceiling.CrossingScales
open Finset Filter Topology TaoGeom TaoWalk Real
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {q k b l X Y : ℕ} {P : ℕ → Prop} {F : ℕ → ℕ → Prop} {w : ℕ → ℕ}

variable {Bad : ℤ → ℤ → Prop} {jD lD x₀ y₀ : ℤ} {uD : ℝ}

variable {Y₀ : ℕ → ℤ} {W : ℕ}

/-- In a strip of M columns, saving a polynomial factor costs only the
first floor(15 M / 16) steps. No restriction on the initial ordinate. -/
theorem frost_block
    (hall : ∀ a c, Bad a c → ∃ j l : ℤ, ∃ u : ℝ, Blk Bad 5 j l u ∧ Tri j l u a c)
    {e : ℤ} (hstrip : ∀ x y, Bad x y → x < e) {g : ℕ} (hg : 1 ≤ g)
    (hM : ice (4*g)^32 ≤ M) (he : x₀+M=e) (y₀ : ℤ) {lam : ℝ} (hlam : 0 < lam) :
    Qrec (wt (WB Bad) lam) (fun _ _ => 1) (15*M/16) x₀ y₀ ≤
      135*frostRate lam^g := by
  have hh := frost_count (R := 5) (X1 := x₀+(↑(15*M/16:ℕ):ℤ))
    (fun a c _ h => hall a c h) (by omega) x₀ y₀ (3*g) g (15*M/16)
    le_rfl (α := 2) (β := 4) (by norm_num) (by norm_num) (by norm_num) hlam.le
  rw [show 3*g+g=4*g by omega] at hh
  exact hh.trans ((add_le_add le_rfl (scarce_trials (by norm_num) hall hstrip (by omega)
    hM he rfl)).trans (frost_price g hlam))

end CollatzConjecture.Ceiling.CrossingScales

namespace CollatzConjecture.Ceiling.CrossingScales
open Finset Filter Topology TaoGeom TaoWalk Real
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {q k b l X Y : ℕ} {P : ℕ → Prop} {F : ℕ → ℕ → Prop} {w : ℕ → ℕ}

variable {Bad : ℤ → ℤ → Prop} {jD lD x₀ y₀ : ℤ} {uD : ℝ}

variable {Y₀ : ℕ → ℤ} {W : ℕ}

theorem frost_terminal {w : ℤ → ℤ → ℕ → ℝ} {F G : ℤ → ℤ → ℝ}
    (h : ∀ y, F (x₀+k) y = G (x₀+k) y) :
    Qrec w F k x₀ y₀ = Qrec w G k x₀ y₀ := by
  induction k generalizing x₀ y₀ with
  | zero => simpa [Qrec] using h y₀
  | succ k ih =>
    simp only [Qrec]
    congr 1; funext b
    rw [ih (x₀ := x₀+1) (y₀ := y₀+b) (by rwa [show x₀+1+k = x₀+(↑(k+1:ℕ):ℤ) by omega])]

/-- At step k the column is deterministic. A bound on that column alone suffices. -/
theorem frost_split {W₀ : ℤ → ℤ → Prop} {lam C : ℝ} (hlam : 0 ≤ lam) (hC : 0 ≤ C)
    (h : ∀ y, Qrec (wt W₀ lam) (fun _ _ => 1) m (x₀+k) y ≤ C) :
    Qrec (wt W₀ lam) (fun _ _ => 1) (k+m) x₀ y₀ ≤
      C * Qrec (wt W₀ lam) (fun _ _ => 1) k x₀ y₀ := by
  let w := wt W₀ lam
  have hw0 := wt_nonneg W₀ lam
  have hw1 := wt_le_one W₀ hlam
  have hb := fun j x y => Qrec_bounds hw0 hw1 (fun _ _ => zero_le_one) (fun _ _ => le_rfl) j x y
  let F : ℤ → ℤ → ℝ := fun _ y => Qrec w (fun _ _ => 1) m (x₀+k) y
  rw [Qrec_horizon,← Qrec_const,frost_terminal (x₀:=x₀) (k:=k) (F:= Qrec (wt W₀ lam) (fun _ _ => 1) m) (G := F) (fun _ => rfl)]
  exact Qrec_le hw0 hw1 (fun _ y => (hb m (x₀+k) y).1) (fun _ y => (hb m (x₀+k) y).2)
    (fun j x y => Qrec w (fun _ _ => C) j x y)
    (fun j x y => by rw [Qrec_const]; exact mul_nonneg hC (hb j x y).1)
    (fun j => ⟨C, fun x y => by rw [Qrec_const]; nlinarith [(hb j x y).1,(hb j x y).2]⟩)
    (fun _ y => h y) (fun j x y => le_of_eq (by simp only [Qrec]; rfl)) k x₀ y₀

end CollatzConjecture.Ceiling.CrossingScales

namespace CollatzConjecture.Ceiling.CrossingScales
open Finset Filter Topology TaoGeom TaoWalk Real
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {q k b l X Y : ℕ} {P : ℕ → Prop} {F : ℕ → ℕ → Prop} {w : ℕ → ℕ}

variable {Bad : ℤ → ℤ → Prop} {jD lD x₀ y₀ : ℤ} {uD : ℝ}

variable {Y₀ : ℕ → ℤ} {W : ℕ}

variable {D J g : ℕ} {e : ℤ} {lam : ℝ}

theorem frost_fit (hf : 16^(D+1)*(M-J) ≤ M) (hM : 16^(D+1)*X ≤ M)
    (hk : k=15*M/16) :
    k ≤ J ∧ k ≤ M ∧ 16^D*X ≤ M-k ∧ 16^D*((M-k)-(J-k)) ≤ M-k := by
  rw [pow_succ',mul_assoc] at hf hM
  have hh : M-J ≤ 16^D*(M-J) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have he : k ≤ J := by omega
  have hz : (M-k)-(J-k)=M-J := by omega
  rw [hz]
  omega

theorem frost_strip
    (hall : ∀ a c, Bad a c → ∃ j l : ℤ, ∃ u : ℝ, Blk Bad 5 j l u ∧ Tri j l u a c)
    (hstrip : ∀ x y, Bad x y → x < e) (hg : 1 ≤ g) (hlam : 0 < lam)
    (hM : 16^D * ice (4*g)^32 ≤ M) (he : x₀+M=e) (y₀ : ℤ)
    (hf : 16^D*(M-J) ≤ M) :
    Qrec (wt (WB Bad) lam) (fun _ _ => 1) J x₀ y₀ ≤ (135*frostRate lam^g)^D := by
  induction D generalizing x₀ y₀ J M with
  | zero =>
    rw [pow_zero]
    exact (Qrec_bounds (wt_nonneg _ _) (wt_le_one _ hlam.le)
      (fun _ _ => zero_le_one) (fun _ _ => le_rfl) _ _ _).2
  | succ D ih =>
    let k := 15*M/16
    obtain ⟨hk,hm,hM',hf'⟩ := frost_fit hf hM (k:=k) rfl
    have hu : ice (4*g)^32 ≤ M := (Nat.le_mul_of_pos_left _ (by positivity)).trans hM
    have hp : 0 < frostRate lam := lt_of_lt_of_le (by norm_num) (frost_range hlam).1
    have hs := frost_split (W₀ := WB Bad) (x₀:=x₀) (y₀:=y₀) (k:=k) (m:=J-k)
      hlam.le (by positivity : 0 ≤ (135*frostRate lam^g)^D)
      (fun y => ih hM' (by omega) y hf')
    rw [show k+(J-k)=J by omega] at hs
    rw [pow_succ _ D]
    exact hs.trans (mul_le_mul_of_nonneg_left (frost_block hall hstrip hg hu he y₀ hlam)
      (by positivity))

end CollatzConjecture.Ceiling.CrossingScales

namespace CollatzConjecture.Ceiling.CrossingScales
open Finset Filter Topology TaoGeom TaoWalk Real
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {q k b l X Y : ℕ} {P : ℕ → Prop} {F : ℕ → ℕ → Prop} {w : ℕ → ℕ}

variable {Bad : ℤ → ℤ → Prop} {jD lD x₀ y₀ : ℤ} {uD : ℝ}

variable {Y₀ : ℕ → ℤ} {W : ℕ}

def frostBase : ℕ := 1024^128

theorem frost_scale (g : ℕ) : ice (4*g)^32 = frostBase^g := by
  unfold ice frostBase
  rw [← pow_mul,← pow_mul]
  congr 1
  ring

theorem frost_interval (M D : ℕ) :
    ∃ g : ℕ, (g=0 ∨ 16^D * ice (4*g)^32 ≤ M) ∧ M < (16^D*frostBase)*frostBase^g := by
  have hb : 1 < frostBase := by unfold frostBase; exact one_lt_pow₀ (by norm_num) (by decide)
  let g := Nat.log frostBase (M/16^D)
  refine ⟨g,?_,?_⟩
  · by_cases h : M/16^D = 0
    · exact Or.inl (by simp [g,h])
    right
    rw [frost_scale,mul_comm]
    exact (Nat.le_div_iff_mul_le (by positivity)).mp (Nat.pow_log_le_self _ h)
  · have hh := Nat.lt_pow_succ_log_self hb (M/16^D)
    have ht : M < frostBase^(g+1)*16^D := (Nat.div_lt_iff_lt_mul (by positivity)).mp hh
    rw [pow_succ] at ht
    convert ht using 1
    ring

theorem frost_goal {ρ : ℝ} (hρ : ρ < 1) (A : ℕ) :
    ∃ D : ℕ, (frostBase:ℝ)^A * ρ^D ≤ 1 := by
  have hb : (0:ℝ) < frostBase := by unfold frostBase; positivity
  obtain ⟨D,hD⟩ := exists_pow_lt_of_lt_one
    (by positivity : 0 < 1/(frostBase:ℝ)^A) hρ
  exact ⟨D, by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hD.le⟩

theorem frost_power {C X ρ : ℝ} {D g A : ℕ} (hC : 0 < C) (hX : 0 < X)
    (hρ : 0 < ρ) (hd : X^A * ρ^D ≤ 1) (hm : (M:ℝ) ≤ C*X^g) :
    (M:ℝ)^A * (135*ρ^g)^D ≤ C^A*135^D := by
  calc
    _ ≤ (C*X^g)^A * (135*ρ^g)^D :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm _) (by positivity)
    _ = C^A*135^D*(X^A*ρ^D)^g := by
      rw [mul_pow,mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
        Nat.mul_comm g A,Nat.mul_comm g D]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hd)

end CollatzConjecture.Ceiling.CrossingScales

namespace CollatzConjecture.Ceiling.CrossingScales
open Finset Filter Topology TaoGeom TaoWalk Real
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {q k b l X Y : ℕ} {P : ℕ → Prop} {F : ℕ → ℕ → Prop} {w : ℕ → ℕ}

variable {Bad : ℤ → ℤ → Prop} {jD lD x₀ y₀ : ℤ} {uD : ℝ}

variable {Y₀ : ℕ → ℤ} {W : ℕ}

/-- Polynomial decay with a fixed fractional shortfall. No lower bound
on the initial height, and no last column condition on the walk. -/
theorem frost_truncated (A : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ (D : ℕ) (C : ℝ), 0 < C ∧
    ∀ (Bad : ℤ → ℤ → Prop) (e x y : ℤ) (M J : ℕ),
      (∀ a c, Bad a c → ∃ j l : ℤ, ∃ u : ℝ, Blk Bad 5 j l u ∧ Tri j l u a c) →
      (∀ a c, Bad a c → a < e) → x+M=e → 0 < M → 16^D*(M-J) ≤ M →
      Qrec (wt (WB Bad) lam) (fun _ _ => 1) J x y ≤ C/(M:ℝ)^A := by
  obtain ⟨hl,hu⟩ := frost_range hlam
  have hp : 0 < frostRate lam := lt_of_lt_of_le (by norm_num) hl
  obtain ⟨D,hD⟩ := frost_goal hu A
  have hb : (0:ℝ) < frostBase := by unfold frostBase; positivity
  let C := (↑(16^D*frostBase:ℕ):ℝ)
  have hc : 0 < C := by unfold C frostBase; positivity
  refine ⟨D,C^A*135^D,by positivity,?_⟩
  intro Bad e x y M J hall hstrip he hM hf
  obtain ⟨g,hg,hm⟩ := frost_interval M D
  have h : Qrec (wt (WB Bad) lam) (fun _ _ => 1) J x y ≤ (135*frostRate lam^g)^D := by
    by_cases h : g=0
    · rw [h,pow_zero,mul_one]
      exact (Qrec_bounds (wt_nonneg _ _) (wt_le_one _ hlam.le)
        (fun _ _ => zero_le_one) (fun _ _ => le_rfl) _ _ _).2.trans (one_le_pow₀ (by norm_num))
    exact frost_strip hall hstrip (by omega) hlam (hg.resolve_left h) he y hf
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans
    (frost_power hc hb hp hD (by unfold C; exact_mod_cast hm.le))

end CollatzConjecture.Ceiling.CrossingScales
