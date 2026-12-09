import Collatz.Community.Ledger.HV06SubspaceDescent
import Collatz.Community.Ledger.PhysicalFirstHitTransfer

/-!
# Actual first-hit prefix packets for HV06

This is the algebraic adapter assigned by the holder of m-4d5251f32f34.
All coordinates come from actual positive affine words to 13 and 53.
The uniform retained-band genealogy and source-mass estimates are not
asserted here. The rational Subspace Theorem remains an explicit input
of the downstream theorems in HV06SubspaceDescent.
-/

namespace CollatzConjecture.HV06ActualPackets

open Function Finset EqualSlopeSkeleton FirstHitOddWords

set_option maxHeartbeats 2500000

private theorem orbit13_closed {n : ℕ}
    (h : n ∈ ([13,20,10,5,8,4,2,1] : List ℕ)) :
    shortcutStep n ∈ ([13,20,10,5,8,4,2,1] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [shortcutStep, Nat.even_iff]

private theorem orbit53_closed {n : ℕ}
    (h : n ∈ ([53,80,40,20,10,5,8,4,2,1] : List ℕ)) :
    shortcutStep n ∈ ([53,80,40,20,10,5,8,4,2,1] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [shortcutStep, Nat.even_iff]

theorem thirteen_never_fiftythree (k : ℕ) : shortcutStep^[k] 13 ≠ 53 := by
  have h : shortcutStep^[k] 13 ∈ ([13,20,10,5,8,4,2,1] : List ℕ) := by
    induction k with
    | zero => simp
    | succ k ih => simpa only [iterate_succ_apply'] using orbit13_closed ih
  intro he
  norm_num [he] at h

theorem fiftythree_never_thirteen (k : ℕ) : shortcutStep^[k] 53 ≠ 13 := by
  have h : shortcutStep^[k] 53 ∈ ([53,80,40,20,10,5,8,4,2,1] : List ℕ) := by
    induction k with
    | zero => simp
    | succ k ih => simpa only [iterate_succ_apply'] using orbit53_closed ih
  intro he
  norm_num [he] at h

/-- A deterministic trajectory cannot visit these two incomparable roots. -/
theorem no_common_future {x u v : ℕ}
    (h13 : shortcutStep^[u] x = 13) (h53 : shortcutStep^[v] x = 53) : False := by
  rcases le_total u v with huv|hvu
  · have hv : v = (v-u)+u := by omega
    rw [hv, iterate_add_apply, h13] at h53
    exact thirteen_never_fiftythree (v-u) h53
  · have hu : u = (u-v)+v := by omega
    rw [hu, iterate_add_apply, h53] at h13
    exact fiftythree_never_thirteen (u-v) h13

theorem affine_append_iff (u v : List ℕ) (x z : ℕ) :
    AffineWord (u++v) x z ↔ ∃ y, AffineWord u x y ∧ AffineWord v y z := by
  induction u generalizing x with
  | nil =>
    constructor
    · intro h; exact ⟨x, .nil x, h⟩
    · rintro ⟨y,h,hv⟩; cases h; exact hv
  | cons a u ih =>
    constructor
    · intro h
      cases h with
      | cons hs ht =>
        obtain ⟨y,hu,hv⟩ := (ih _).mp ht
        exact ⟨y,.cons hs hu,hv⟩
    · rintro ⟨y,hu,hv⟩
      cases hu with
      | cons hs ht => exact .cons hs ((ih _).mpr ⟨y,ht,hv⟩)

def endpoint (w : List ℕ) (x : ℕ) : ℕ := shortcutStep^[w.sum] x

theorem affine_prefix {u v : List ℕ} {x z : ℕ}
    (h : AffineWord (u++v) x z) (hp : ∀ a ∈ u, 0 < a) :
    AffineWord u x (endpoint u x) ∧ AffineWord v (endpoint u x) z := by
  obtain ⟨y,hu,hv⟩ := (affine_append_iff u v x z).mp h
  have he : endpoint u x = y := InitialSiblingMerger.shortcut_of_affineWord hu hp
  simpa only [he] using And.intro hu hv

/-- Restarting at a complete-gap boundary preserves the genuine first-hit
word. This permits the packet adapter at internal retained blocks. -/
theorem firstHit_suffix {u v : List ℕ} {x z : ℕ}
    (h : FirstHitWord z x (u++v)) : FirstHitWord z (endpoint u x) v := by
  have hpu : ∀ a ∈ u, 0 < a := fun a ha => h.2.2.1 a (List.mem_append_left _ ha)
  have hpv : ∀ a ∈ v, 0 < a := fun a ha => h.2.2.1 a (List.mem_append_right _ ha)
  have ha := (affine_prefix h.2.2.2.1 hpu).2
  refine ⟨positive_affineWord_source_odd ha hpv h.2.1, h.2.1, hpv, ha, ?_⟩
  intro j hj he
  have ht : j+u.sum < (u++v).sum := by simp only [List.sum_append]; omega
  apply h.2.2.2.2 (j+u.sum) ht
  simpa only [iterate_add_apply, endpoint] using he

theorem Fits.append {a b : List Block} {u v w z : List ℕ}
    (ha : EqualSlopeSkeleton.Fits a u v) (hb : EqualSlopeSkeleton.Fits b w z) :
    EqualSlopeSkeleton.Fits (a++b) (u++w) (v++z) := by
  induction ha with
  | nil => simpa using hb
  | cons hf ht ih => simpa only [List.cons_append, List.append_assoc] using
      EqualSlopeSkeleton.Fits.cons hf ih

theorem fits_decompose {a b : List Block} {u v : List ℕ}
    (h : EqualSlopeSkeleton.Fits (a++b) u v) :
    ∃ u₀ u₁ v₀ v₁, u = u₀++u₁ ∧ v = v₀++v₁ ∧
      EqualSlopeSkeleton.Fits a u₀ v₀ ∧ EqualSlopeSkeleton.Fits b u₁ v₁ := by
  induction a generalizing u v with
  | nil => exact ⟨[],u,[],v,rfl,rfl,.nil,h⟩
  | cons c a ih =>
    cases h with
    | @cons _ _ p q u v hc ht =>
      obtain ⟨u₀,u₁,v₀,v₁,hu,hv,ha,hb⟩ := ih ht
      subst u v
      exact ⟨p++u₀,u₁,q++v₀,v₁,by simp [List.append_assoc],
        by simp [List.append_assoc],.cons hc ha,hb⟩

/-- A genuine prefix ending in a literal common run. The future words
are complete first-hit words, so nonzero output is proved, not supplied. -/
structure Prefix (x y : ℕ) where
  core : List Block
  shared : List ℕ
  left : List ℕ
  right : List ℕ
  leftTail : List ℕ
  rightTail : List ℕ
  fits : EqualSlopeSkeleton.Fits core left right
  leftHit : FirstHitWord 13 x ((left++shared)++leftTail)
  rightHit : FirstHitWord 53 y ((right++shared)++rightTail)

theorem shared_fits_eq {s j : ℕ} {u v : List ℕ}
    (h : Block.Fits (.shared s j) u v) : u = v ∧ u.sum = s ∧ u.length = j := by
  cases h
  exact ⟨rfl,rfl,rfl⟩

/-- Extract the actual retained prefix from a full fitted skeleton at any
specified shared block. In particular, the two prefix words and the
common literal word are constructed, rather than postulated. -/
theorem exists_prefix_of_full_fits {x y s j : ℕ} {core rest : List Block}
    {u v : List ℕ}
    (hf : EqualSlopeSkeleton.Fits (core++(.shared s j::rest)) u v)
    (hu : FirstHitWord 13 x u) (hv : FirstHitWord 53 y v) :
    ∃ P : Prefix x y, P.core = core ∧ P.shared.sum = s ∧ P.shared.length = j ∧
      (P.left++P.shared)++P.leftTail = u ∧
      (P.right++P.shared)++P.rightTail = v := by
  obtain ⟨u₀,u₁,v₀,v₁,heU,heV,hcore,ht⟩ := fits_decompose hf
  cases ht with
  | @cons _ _ p q l t hb ht =>
      obtain ⟨heq,hs,hj⟩ := shared_fits_eq hb
      subst q
      refine ⟨{
        core := core
        shared := p
        left := u₀
        right := v₀
        leftTail := l
        rightTail := t
        fits := hcore
        leftHit := ?_
        rightHit := ?_
      },rfl,hs,hj,?_,?_⟩
      · simpa only [heU, List.append_assoc] using hu
      · simpa only [heV, List.append_assoc] using hv
      · simpa only [List.append_assoc] using heU.symm
      · simpa only [List.append_assoc] using heV.symm

/-- Only the retained prefix must fit an equal-slope skeleton. The two
complete future tails can have arbitrary and unequal clocks/odd counts. -/
theorem exists_prefix_of_prefix_fits {x y s j : ℕ} {core : List Block}
    {u v tailL tailR : List ℕ}
    (hf : EqualSlopeSkeleton.Fits (core++[.shared s j]) u v)
    (hu : FirstHitWord 13 x (u++tailL)) (hv : FirstHitWord 53 y (v++tailR)) :
    ∃ P : Prefix x y, P.core = core ∧ P.shared.sum = s ∧ P.shared.length = j := by
  obtain ⟨u₀,u₁,v₀,v₁,heU,heV,hcore,ht⟩ := fits_decompose hf
  cases ht with
  | @cons _ _ p q l t hb ht =>
    cases ht
    obtain ⟨heq,hs,hj⟩ := shared_fits_eq hb
    subst q
    refine ⟨{
      core := core
      shared := p
      left := u₀
      right := v₀
      leftTail := tailL
      rightTail := tailR
      fits := hcore
      leftHit := ?_
      rightHit := ?_
    },rfl,hs,hj⟩
    · simpa only [heU, List.append_nil] using hu
    · simpa only [heV, List.append_nil] using hv

namespace Prefix

variable {x y : ℕ} (P : Prefix x y)

def blocks : List Block := P.core ++ [.shared P.shared.sum P.shared.length]
def leftWord : List ℕ := P.left++P.shared
def rightWord : List ℕ := P.right++P.shared
def output : ℤ := (endpoint P.leftWord x : ℤ)-endpoint P.rightWord y

theorem fits_blocks : EqualSlopeSkeleton.Fits P.blocks P.leftWord P.rightWord := by
  apply Fits.append P.fits
  simpa using EqualSlopeSkeleton.Fits.cons (Block.Fits.shared P.shared) .nil

theorem left_positive : ∀ a ∈ P.leftWord, 0 < a := by
  intro a ha
  exact P.leftHit.2.2.1 a (List.mem_append_left _ ha)

theorem right_positive : ∀ a ∈ P.rightWord, 0 < a := by
  intro a ha
  exact P.rightHit.2.2.1 a (List.mem_append_left _ ha)

theorem actual_left : AffineWord P.leftWord x (endpoint P.leftWord x) :=
  (affine_prefix P.leftHit.2.2.2.1 P.left_positive).1

theorem actual_right : AffineWord P.rightWord y (endpoint P.rightWord y) :=
  (affine_prefix P.rightHit.2.2.2.1 P.right_positive).1

theorem output_ne : P.output ≠ 0 := by
  intro hz
  have he : endpoint P.leftWord x = endpoint P.rightWord y := by
    exact_mod_cast sub_eq_zero.mp hz
  have hl := (affine_prefix P.leftHit.2.2.2.1 P.left_positive).2
  have hr := (affine_prefix P.rightHit.2.2.2.1 P.right_positive).2
  have hpL : ∀ a ∈ P.leftTail, 0 < a := fun a ha =>
    P.leftHit.2.2.1 a (List.mem_append_right _ ha)
  have hpR : ∀ a ∈ P.rightTail, 0 < a := fun a ha =>
    P.rightHit.2.2.1 a (List.mem_append_right _ ha)
  have h13 := InitialSiblingMerger.shortcut_of_affineWord hl hpL
  have h53 := InitialSiblingMerger.shortcut_of_affineWord hr hpR
  change shortcutStep^[P.leftTail.sum] (endpoint P.leftWord x) = 13 at h13
  change shortcutStep^[P.rightTail.sum] (endpoint P.rightWord y) = 53 at h53
  rw [he] at h13
  exact no_common_future h13 h53

theorem cleared_difference :
    (3:ℤ)^odds P.blocks*((x:ℤ)-y) + defect P.blocks =
      2^duration P.blocks*P.output := by
  exact (actual_difference P.fits_blocks P.actual_left P.actual_right).symm

end Prefix

def blockBridgeClock : Block → ℕ
  | .shared _ _ => 0
  | .bridge u _ => u.sum

def blockBridgeCount : Block → ℕ
  | .shared _ _ => 0
  | .bridge _ _ => 1

def bridgeClock (bs : List Block) : ℕ := (bs.map blockBridgeClock).sum
def bridgeCount (bs : List Block) : ℕ := (bs.map blockBridgeCount).sum

theorem duration_append (a b : List Block) : duration (a++b) = duration a+duration b := by
  induction a with
  | nil => simp [duration]
  | cons c a ih => simp [duration, ih, Nat.add_assoc]

theorem positive_length_le_sum {w : List ℕ} (hp : ∀ a ∈ w, 0 < a) :
    w.length ≤ w.sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ha := hp a (by simp)
    have ht := ih (fun b hb => hp b (by simp [hb]))
    simp only [List.length_cons, List.sum_cons]
    omega

theorem fits_coefficient_bounds {bs : List Block} {u v : List ℕ}
    (hf : EqualSlopeSkeleton.Fits bs u v) (hp : ∀ a ∈ u, 0 < a) :
    ∀ b ∈ bs, |b.defect| ≤ (6:ℤ)^(blockBridgeClock b) := by
  induction hf with
  | nil => simp
  | @cons b bs u v w z hb ht ih =>
    intro c hc
    have hpu : ∀ a ∈ u, 0 < a := fun a ha => hp a (List.mem_append_left _ ha)
    have hpw : ∀ a ∈ w, 0 < a := fun a ha => hp a (List.mem_append_right _ ha)
    rcases List.mem_cons.mp hc with rfl|hc
    · cases hb with
      | shared => simp [Block.defect, blockBridgeClock]
      | bridge u v hs hj =>
        exact EqualSlopeDefect.signed_defect_le_six_pow u v hs hj
          (positive_length_le_sum hpu)
    · exact ih hpw c hc

theorem weighted_length (bs : List Block) :
    (weightedDefects bs).length ≤ bridgeCount bs := by
  induction bs with
  | nil => simp [weightedDefects, bridgeCount]
  | cons b bs ih =>
    cases b with
    | shared s j => simpa [weightedDefects, Block.defect, bridgeCount,
        blockBridgeCount] using ih
    | bridge u v =>
      simp only [weightedDefects]
      split <;> simp only [List.length_cons, List.length_map, bridgeCount,
        List.map_cons, List.sum_cons, blockBridgeCount] at * <;> omega

theorem weighted_bounds {bs : List Block} {e : WeightedDefect}
    (hb : ∀ b ∈ bs, |b.defect| ≤ (6:ℤ)^(blockBridgeClock b))
    (he : e ∈ weightedDefects bs) :
    e.prefixClock ≤ duration bs ∧ e.suffixOdds ≤ odds bs ∧
      |e.coeff| ≤ (6:ℤ)^bridgeClock bs := by
  induction bs generalizing e with
  | nil => simp [weightedDefects] at he
  | cons b bs ih =>
    have ht : ∀ c ∈ bs, |c.defect| ≤ (6:ℤ)^(blockBridgeClock c) :=
      fun c hc => hb c (by simp [hc])
    have hmono : (6:ℤ)^bridgeClock bs ≤ (6:ℤ)^bridgeClock (b::bs) :=
      pow_le_pow_right₀ (by norm_num) (by simp [bridgeClock])
    have hhead : |b.defect| ≤ (6:ℤ)^bridgeClock (b::bs) :=
      (hb b (by simp)).trans (pow_le_pow_right₀ (by norm_num)
        (by simp [bridgeClock]))
    have htail : ∀ e ∈ (weightedDefects bs).map (WeightedDefect.shift b.duration),
        e.prefixClock ≤ duration (b::bs) ∧ e.suffixOdds ≤ odds (b::bs) ∧
          |e.coeff| ≤ (6:ℤ)^bridgeClock (b::bs) := by
      intro e he
      obtain ⟨e',hm,rfl⟩ := List.mem_map.mp he
      obtain ⟨h1,h2,h3⟩ := ih ht hm
      exact ⟨Nat.add_le_add_left h1 _, h2.trans (by simp [odds]), h3.trans hmono⟩
    simp only [weightedDefects] at he
    split at he
    · exact htail e he
    · rcases List.mem_cons.mp he with rfl|he
      · exact ⟨Nat.zero_le _, by simp [odds], hhead⟩
      · exact htail e he

/-- The dyadic coefficient of every retained defect precedes the entire
last shared run. This is an actual list identity, not a margin premise. -/
theorem weighted_chronological (bs : List Block) (s j : ℕ) {e : WeightedDefect}
    (he : e ∈ weightedDefects (bs++[.shared s j])) :
    e.prefixClock+s ≤ duration (bs++[.shared s j]) := by
  induction bs generalizing e with
  | nil => simp [weightedDefects, Block.defect] at he
  | cons b bs ih =>
    simp only [List.cons_append, weightedDefects] at he
    have ht : ∀ e ∈ (weightedDefects (bs++[.shared s j])).map
        (WeightedDefect.shift b.duration),
        e.prefixClock+s ≤ duration (b::(bs++[.shared s j])) := by
      intro e he
      obtain ⟨e',hm,rfl⟩ := List.mem_map.mp he
      have hh := ih hm
      simp only [WeightedDefect.shift, duration]
      omega
    split at he
    · exact ht e he
    · rcases List.mem_cons.mp he with rfl|he
      · simp only [List.cons_append, duration_append, duration, Block.duration]
        omega
      · exact ht e he

def zeroDefect : WeightedDefect := ⟨0,0,0⟩
def padded (bs : List Block) (i : ℕ) : WeightedDefect :=
  (weightedDefects bs).getD i zeroDefect

@[simp] theorem zero_value : zeroDefect.value = 0 := by
  simp [zeroDefect, WeightedDefect.value]

theorem padded_mem_or_zero (bs : List Block) (i : ℕ) :
    padded bs i ∈ weightedDefects bs ∨ padded bs i = zeroDefect := by
  by_cases hi : i < (weightedDefects bs).length
  · left
    simp only [padded, List.getD_eq_getElem (weightedDefects bs) zeroDefect hi]
    exact List.getElem_mem hi
  · right
    exact List.getD_eq_default _ _ (by omega)

theorem padded_sum {es : List WeightedDefect} {d : ℕ} (hd : es.length ≤ d) :
    ∑ i ∈ range d, (es.getD i zeroDefect).value = (es.map WeightedDefect.value).sum := by
  induction d generalizing es with
  | zero => have he : es = [] := List.eq_nil_of_length_eq_zero (by omega); simp [he]
  | succ d ih =>
    cases es with
    | nil => simp
    | cons e es =>
      rw [sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.sum_cons]
      rw [ih (by simpa using hd)]
      exact add_comm _ _

namespace Prefix

variable {x y : ℕ} (P : Prefix x y)

def point (i : ℕ) : ℤ :=
  if i = 0 then 3^odds P.blocks*((x:ℤ)-y) else (padded P.blocks (i-1)).value

theorem closes {d : ℕ} (hd : bridgeCount P.blocks ≤ d) :
    ∑ i ∈ range (d+1), P.point i = 2^duration P.blocks*P.output := by
  rw [sum_range_succ']
  simp only [point, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel]
  unfold padded
  rw [padded_sum ((weighted_length _).trans hd), weightedDefects_sum]
  simpa only [add_comm] using P.cleared_difference

theorem coefficient_bound (i : ℕ) :
    |(padded P.blocks i).coeff| ≤ (6:ℤ)^bridgeClock P.blocks := by
  rcases padded_mem_or_zero P.blocks i with hi|hi
  · exact (weighted_bounds (fits_coefficient_bounds P.fits_blocks P.left_positive) hi).2.2
  · simp [hi,zeroDefect]

theorem chronological (i : ℕ) (hi : (padded P.blocks i).coeff ≠ 0) :
    (padded P.blocks i).prefixClock + P.shared.sum ≤ duration P.blocks := by
  rcases padded_mem_or_zero P.blocks i with he|he
  · exact weighted_chronological P.core P.shared.sum P.shared.length he
  · simp [he, zeroDefect] at hi

theorem odds_le_clock : odds P.blocks ≤ duration P.blocks := by
  rw [← P.fits_blocks.invariants.2.2.1, ← P.fits_blocks.invariants.1]
  exact positive_length_le_sum P.left_positive

theorem exponent_bounds (i : ℕ) :
    (padded P.blocks i).prefixClock ≤ duration P.blocks ∧
      (padded P.blocks i).suffixOdds ≤ duration P.blocks := by
  rcases padded_mem_or_zero P.blocks i with hi|hi
  · have hb := weighted_bounds (fits_coefficient_bounds P.fits_blocks P.left_positive) hi
    exact ⟨hb.1, hb.2.1.trans P.odds_le_clock⟩
  · simp [hi, zeroDefect]

theorem real_coefficient_bound {E : ℝ}
    (hB : (bridgeClock P.blocks:ℝ)*Real.log 6 ≤ E) (i : ℕ) :
    |((padded P.blocks i).coeff:ℝ)| ≤ Real.exp E := by
  have hc : |((padded P.blocks i).coeff:ℝ)| ≤ (6:ℝ)^bridgeClock P.blocks := by
    exact_mod_cast P.coefficient_bound i
  apply hc.trans
  have he : (6:ℝ)^bridgeClock P.blocks =
      Real.exp ((bridgeClock P.blocks:ℝ)*Real.log 6) := by
    simpa only [Nat.cast_ofNat] using
      HV06Subspace.pow_eq_exp 6 (bridgeClock P.blocks) (by decide)
  rw [he]
  exact Real.exp_le_exp.mpr hB

theorem monomial_size (i : ℕ) :
    (2:ℝ)^(padded P.blocks i).prefixClock * 3^(padded P.blocks i).suffixOdds ≤
      Real.exp ((duration P.blocks:ℝ)*Real.log 6) := by
  obtain ⟨ha,hb⟩ := P.exponent_bounds i
  have ht : (6:ℝ)^duration P.blocks =
      Real.exp ((duration P.blocks:ℝ)*Real.log 6) := by
    simpa only [Nat.cast_ofNat] using HV06Subspace.pow_eq_exp 6 (duration P.blocks) (by decide)
  rw [← ht]
  calc
    _ ≤ (2:ℝ)^duration P.blocks * 3^duration P.blocks :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) ha)
        (pow_le_pow_right₀ (by norm_num) hb) (by positivity) (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

theorem point_size {H E : ℝ} (hH : 0 ≤ H)
    (hinput : |(((x:ℤ)-y:ℤ):ℝ)| ≤ Real.exp (H+E))
    (hB : (bridgeClock P.blocks:ℝ)*Real.log 6 ≤ E) (i : ℕ) :
    |(P.point i:ℝ)| ≤ Real.exp ((duration P.blocks:ℝ)*Real.log 6+H+E) := by
  by_cases hi : i = 0
  · subst i
    simp only [point, ↓reduceIte, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
    have hm : (3:ℝ)^odds P.blocks ≤ Real.exp ((duration P.blocks:ℝ)*Real.log 6) := by
      have hp : (3:ℝ)^odds P.blocks ≤ (6:ℝ)^duration P.blocks :=
        (pow_le_pow_right₀ (by norm_num) P.odds_le_clock).trans
          (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
      have he := HV06Subspace.pow_eq_exp 6 (duration P.blocks) (by decide)
      simpa only [Nat.cast_ofNat] using hp.trans_eq he
    have hh := mul_le_mul hm hinput (abs_nonneg _) (Real.exp_pos _).le
    simpa only [← Real.exp_add, add_assoc] using hh
  · simp only [point, ite_eq_right hi, WeightedDefect.value, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
    have hh := mul_le_mul (P.monomial_size (i-1)) (P.real_coefficient_bound hB (i-1))
      (abs_nonneg _) (Real.exp_pos _).le
    have hl : Real.exp ((duration P.blocks:ℝ)*Real.log 6+E) ≤
        Real.exp ((duration P.blocks:ℝ)*Real.log 6+H+E) :=
      Real.exp_le_exp.mpr (by linarith)
    apply le_trans _ hl
    simpa only [← Real.exp_add] using hh

theorem height_bound {d : ℕ} {A H E : ℝ}
    (hH : 0 ≤ H) (hE : E ≤ H) (hd : Real.log (d+2:ℕ) ≤ H)
    (hinput : |(((x:ℤ)-y:ℤ):ℝ)| ≤ Real.exp (H+E))
    (hB : (bridgeClock P.blocks:ℝ)*Real.log 6 ≤ E)
    (hT : (duration P.blocks:ℝ) ≤ A*H) :
    HV06Subspace.height (range (d+1)) P.point ≤ Real.exp ((A*Real.log 6+3)*H) := by
  let M := Real.exp ((duration P.blocks:ℝ)*Real.log 6+H+E)
  have hM : 1 ≤ M := Real.one_le_exp_iff.mpr (by
    have hEn : 0 ≤ E := (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))).trans hB
    exact add_nonneg (add_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))) hH) hEn)
  have hs : ∑ i ∈ range (d+1), |(P.point i:ℝ)| ≤ (d+1:ℕ)*M := by
    calc
      _ ≤ ∑ _i ∈ range (d+1), M :=
        sum_le_sum (fun i _ => P.point_size hH hinput hB i)
      _ = _ := by simp
  have hdim : (d+2:ℕ) ≤ Real.exp H := by
    exact (Real.log_le_iff_le_exp (by positivity)).mp hd
  have htime := mul_le_mul_of_nonneg_right hT (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 6))
  calc
    _ = 1+∑ i ∈ range (d+1), |(P.point i:ℝ)| := rfl
    _ ≤ (d+2:ℕ)*M := by push_cast at *; nlinarith
    _ ≤ Real.exp H * M := mul_le_mul_of_nonneg_right hdim (Real.exp_pos _).le
    _ = Real.exp (H+((duration P.blocks:ℝ)*Real.log 6+H+E)) := by rw [Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

end Prefix

/-! The clock schedule is a finite chronological presentation, not a
claim that every source has such a uniformly bounded presentation. -/

structure Schedule (r : ℕ) where
  bridge : Fin r → ℕ
  shared : Fin r → ℕ
  trailing : ℕ

namespace Schedule

variable {r : ℕ} (S : Schedule r)

def budget : ℕ := (∑ q, S.bridge q)+S.trailing
def total : ℕ := (∑ q, S.shared q)+S.budget
def cut (q : Fin r) : ℕ := ∑ i ∈ univ.filter (fun i => i ≤ q), (S.bridge i+S.shared i)

theorem cut_le_total (q : Fin r) : S.cut q ≤ S.total := by
  have h1 : (∑ i ∈ univ.filter (fun i => i ≤ q), S.bridge i) ≤ ∑ i, S.bridge i :=
    sum_le_sum_of_subset (filter_subset _ _)
  have h2 : (∑ i ∈ univ.filter (fun i => i ≤ q), S.shared i) ≤ ∑ i, S.shared i :=
    sum_le_sum_of_subset (filter_subset _ _)
  simp only [cut, sum_add_distrib, total, budget]
  omega

theorem tail_accounting (q : Fin r) :
    S.total ≤ S.cut q+(∑ i ∈ univ.filter (fun i => q < i), S.shared i)+S.budget := by
  have hsplit : (∑ i ∈ univ.filter (fun i => i ≤ q), S.shared i)+
      (∑ i ∈ univ.filter (fun i => q < i), S.shared i) = ∑ i, S.shared i := by
    simpa only [not_le] using
      sum_filter_add_sum_filter_not univ (fun i => i ≤ q) S.shared
  have hcut : (∑ i ∈ univ.filter (fun i => i ≤ q), S.shared i) ≤ S.cut q := by
    unfold cut
    exact sum_le_sum (fun i _ => Nat.le_add_left _ _)
  unfold total
  omega

end Schedule

/-- Exact actual prefixes fitted to one finite bridge/shared-run schedule.
Only the combinatorial genealogy is supplied: no signed closure, nonzero
output, monomial, coefficient, analytic height, or clock-bound conclusion
is assumed. A uniform construction on a cofinal good-source class remains
the separate retained-genealogy obligation. -/
structure Family (r d x y : ℕ) where
  schedule : Schedule r
  packet : Fin r → Prefix x y
  clock_eq : ∀ q, duration (packet q).blocks = schedule.cut q
  run_eq : ∀ q, (packet q).shared.sum = schedule.shared q
  bridge_clock : ∀ q, bridgeClock (packet q).blocks ≤ schedule.budget
  bridge_count : ∀ q, bridgeCount (packet q).blocks ≤ d

namespace Family

/-- General actual-source constructor: the supplied first-hit completions
need not fit the equal-slope skeleton after the current retained prefix. -/
noncomputable def ofPrefixFits {r d x y : ℕ}
    (S : Schedule r) (core : Fin r → List Block) (j : Fin r → ℕ)
    (left right tailL tailR : Fin r → List ℕ)
    (hu : ∀ q, FirstHitWord 13 x (left q++tailL q))
    (hv : ∀ q, FirstHitWord 53 y (right q++tailR q))
    (hf : ∀ q, EqualSlopeSkeleton.Fits
      (core q++[.shared (S.shared q) (j q)]) (left q) (right q))
    (hc : ∀ q, duration (core q)+S.shared q = S.cut q)
    (hb : ∀ q, bridgeClock (core q) ≤ S.budget)
    (hn : ∀ q, bridgeCount (core q) ≤ d) : Family r d x y := by
  classical
  have hex q := exists_prefix_of_prefix_fits (hf q) (hu q) (hv q)
  let P : Fin r → Prefix x y := fun q => Classical.choose (hex q)
  have hp q : (P q).core = core q ∧ (P q).shared.sum = S.shared q ∧
      (P q).shared.length = j q := Classical.choose_spec (hex q)
  have hblocks q : (P q).blocks = core q++[.shared (S.shared q) (j q)] := by
    unfold Prefix.blocks
    rw [(hp q).1, (hp q).2.1, (hp q).2.2]
  refine {
    schedule := S
    packet := P
    clock_eq := ?_
    run_eq := fun q => (hp q).2.1
    bridge_clock := ?_
    bridge_count := ?_
  }
  · intro q
    rw [hblocks q, duration_append]
    simpa only [duration, Block.duration, add_zero] using hc q
  · intro q
    simpa only [hblocks q, bridgeClock, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, blockBridgeClock, add_zero] using hb q
  · intro q
    simpa only [hblocks q, bridgeCount, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, blockBridgeCount, add_zero] using hn q

/-- Construct the finite family directly from the same two full first-hit
words and their fitted skeleton decompositions. Only chronological list
shapes and bridge budgets are supplied; the actual prefixes are extracted. -/
noncomputable def ofFullFits {r d x y : ℕ} {u v : List ℕ}
    (S : Schedule r) (core rest : Fin r → List Block) (j : Fin r → ℕ)
    (hu : FirstHitWord 13 x u) (hv : FirstHitWord 53 y v)
    (hf : ∀ q, EqualSlopeSkeleton.Fits
      (core q++(.shared (S.shared q) (j q)::rest q)) u v)
    (hc : ∀ q, duration (core q)+S.shared q = S.cut q)
    (hb : ∀ q, bridgeClock (core q) ≤ S.budget)
    (hn : ∀ q, bridgeCount (core q) ≤ d) : Family r d x y := by
  classical
  have hex q := exists_prefix_of_full_fits (hf q) hu hv
  let P : Fin r → Prefix x y := fun q => Classical.choose (hex q)
  have hp q : (P q).core = core q ∧ (P q).shared.sum = S.shared q ∧
      (P q).shared.length = j q ∧
      ((P q).left++(P q).shared)++(P q).leftTail = u ∧
      ((P q).right++(P q).shared)++(P q).rightTail = v :=
    Classical.choose_spec (hex q)
  have hblocks q : (P q).blocks = core q++[.shared (S.shared q) (j q)] := by
    unfold Prefix.blocks
    rw [(hp q).1, (hp q).2.1, (hp q).2.2.1]
  refine {
    schedule := S
    packet := P
    clock_eq := ?_
    run_eq := fun q => (hp q).2.1
    bridge_clock := ?_
    bridge_count := ?_
  }
  · intro q
    rw [hblocks q, duration_append]
    simpa only [duration, Block.duration, add_zero] using hc q
  · intro q
    simpa only [hblocks q, bridgeClock, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, blockBridgeClock, add_zero] using hb q
  · intro q
    simpa only [hblocks q, bridgeCount, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, blockBridgeCount, add_zero] using hn q

variable {r d x y : ℕ} (F : Family r d x y)

/-- Unconditional algebraic construction of the accepted raw BlockModel
from actual first-hit words and elementary numeric budgets. -/
noncomputable def toBlockModel {A H E : ℝ}
    (hH : 0 ≤ H) (hE0 : 0 ≤ E) (hE : E ≤ H)
    (hd : Real.log (d+2:ℕ) ≤ H)
    (hinput : |(((x:ℤ)-y:ℤ):ℝ)| ≤ Real.exp (H+E))
    (hB : (F.schedule.budget:ℝ)*Real.log 6 ≤ E)
    (hT : (F.schedule.total:ℝ) ≤ A*H) :
    HV06Subspace.BlockModel r (range (d+1)) (A*Real.log 6+3) := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have hcost2 : (F.schedule.budget:ℝ)*Real.log 2 ≤ E :=
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by norm_num))
      (Nat.cast_nonneg _)).trans hB
  have hcoeff : ∀ q, (bridgeClock (F.packet q).blocks:ℝ)*Real.log 6 ≤ E := by
    intro q
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast F.bridge_clock q) hlog6).trans hB
  refine {
    H := H
    E := E
    T := (F.schedule.total:ℝ)*Real.log 2
    input := (x:ℤ)-y
    output := fun q => (F.packet q).output
    odds := fun q => odds (F.packet q).blocks
    clock := fun q => duration (F.packet q).blocks
    point := fun q => (F.packet q).point
    binary := fun q i => (padded (F.packet q).blocks (i-1)).prefixClock
    ternary := fun q i => (padded (F.packet q).blocks (i-1)).suffixOdds
    coefficient := fun q i => (padded (F.packet q).blocks (i-1)).coeff
    runClock := fun q => (F.schedule.shared q:ℝ)*Real.log 2
    output_ne := fun q => (F.packet q).output_ne
    first := fun q => by simp [Prefix.point]
    monomial := fun q i _ hi => by simp [Prefix.point, hi, WeightedDefect.value]
    closes := fun q => (F.packet q).closes (F.bridge_count q)
    error_nonneg := hE0
    input_bound := hinput
    coefficient_bound := fun q i _ _ => (F.packet q).real_coefficient_bound (hcoeff q) (i-1)
    chronological := ?_
    height_bound := ?_
    total_clock := ?_
    tail_clock := ?_
  }
  · intro q i _ _ hi
    have hc := (F.packet q).chronological (i-1) hi
    rw [F.run_eq q] at hc
    have hr : ((padded (F.packet q).blocks (i-1)).prefixClock:ℝ)+F.schedule.shared q ≤
        (duration (F.packet q).blocks:ℝ) := by exact_mod_cast hc
    nlinarith [mul_le_mul_of_nonneg_right hr hlog2]
  · intro q
    apply (F.packet q).height_bound hH hE hd hinput (hcoeff q)
    rw [F.clock_eq q]
    exact (by exact_mod_cast F.schedule.cut_le_total q :
      (F.schedule.cut q:ℝ) ≤ F.schedule.total).trans hT
  · simp only [Schedule.total, Nat.cast_add, Nat.cast_sum, add_mul, sum_mul]
    linarith
  · intro q
    have ht := mul_le_mul_of_nonneg_right
      (by exact_mod_cast F.schedule.tail_accounting q :
        (F.schedule.total:ℝ) ≤ F.schedule.cut q+
          (∑ i ∈ univ.filter (fun i => q < i), F.schedule.shared i)+F.schedule.budget) hlog2
    rw [F.clock_eq q]
    push_cast at ht
    rw [add_mul, add_mul, sum_mul] at ht
    linarith

end Family

/-! A kernel-checked nonempty example. The leading bridge has unequal
literal words but equal clock and odd count, and nonzero signed defect.
The second bridge is in the future tail; padded coordinates really vanish. -/

private theorem example_left_hit : FirstHitWord 13 110029 [3,3,2,11,2] := by
  refine ⟨by decide, by decide, by simp, ?_, ?_⟩
  · exact .cons (y:=41261) (by norm_num)
      (.cons (y:=15473) (by norm_num)
      (.cons (y:=11605) (by norm_num)
      (.cons (y:=17) (by norm_num)
      (.cons (y:=13) (by norm_num) (.nil 13)))))
  · have ht : ∀ j : Fin 21, shortcutStep^[j.val] 110029 ≠ 13 := by decide
    intro j hj
    exact ht ⟨j,by simpa using hj⟩

private theorem example_right_hit : FirstHitWord 53 457393 [2,4,2,2,11] := by
  refine ⟨by decide, by decide, by simp, ?_, ?_⟩
  · exact .cons (y:=343045) (by norm_num)
      (.cons (y:=64321) (by norm_num)
      (.cons (y:=48241) (by norm_num)
      (.cons (y:=36181) (by norm_num)
      (.cons (y:=53) (by norm_num) (.nil 53)))))
  · have ht : ∀ j : Fin 21, shortcutStep^[j.val] 457393 ≠ 53 := by decide
    intro j hj
    exact ht ⟨j,by simpa using hj⟩

def certifiedPrefix : Prefix 110029 457393 where
  core := [.bridge [3,3] [2,4]]
  shared := [2]
  left := [3,3]
  right := [2,4]
  leftTail := [11,2]
  rightTail := [2,11]
  fits := by
    simpa using (EqualSlopeSkeleton.Fits.cons
      (Block.Fits.bridge [3,3] [2,4] (by decide) (by decide)) .nil)
  leftHit := example_left_hit
  rightHit := example_right_hit

theorem certified_values :
    certifiedPrefix.output = -36636 ∧
    certifiedPrefix.point 0 = -9378828 ∧ certifiedPrefix.point 1 = 12 ∧
    certifiedPrefix.point 2 = 0 ∧ certifiedPrefix.point 3 = 0 := by decide

theorem certified_padded_closure :
    ∑ i ∈ range 4, certifiedPrefix.point i = (2:ℤ)^8*(-36636) := by
  have ht : duration certifiedPrefix.blocks = 8 := by decide
  simpa only [ht, certified_values.1] using certifiedPrefix.closes (d:=3) (by decide)

def certifiedFamily : Family 1 3 110029 457393 where
  schedule := {bridge := fun _ => 6, shared := fun _ => 2, trailing := 13}
  packet := fun _ => certifiedPrefix
  clock_eq := by intro q; fin_cases q; decide
  run_eq := by intro q; fin_cases q; decide
  bridge_clock := by intro q; fin_cases q; decide
  bridge_count := by intro q; fin_cases q; decide

end CollatzConjecture.HV06ActualPackets
