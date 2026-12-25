import Collatz.Ledger.ShortcutOddCountMoment
import Mathlib.Data.Nat.ModEq

namespace CollatzConjecture.WholeParentRarePrefix
open Finset
def rare (n : ℕ) := (range (2^(680*n))).filter fun x => 429*n < shortcutOddCount (680*n) x

/-- At most a 2^(-34n) fraction of residue classes has more than 429n odd steps. -/
theorem rare_bound (n : ℕ) : (2^34)^n*(rare n).card ≤ 2^(680*n) := by
  let a : ℝ := 17/10
  have ha : 1 ≤ a := by norm_num [a]
  have moment : (∑ x ∈ range (2^(680*n)), a^shortcutOddCount (680*n) x)=(1+a)^(680*n) := by
    simpa using sum_shortcutOddCount_pow_dyadic a (680*n) 1
  have bound : ((rare n).card : ℝ)*a^(429*n) ≤ (1+a)^(680*n) := by
    rw [←moment]
    calc
      _ = ∑ x ∈ rare n, a^(429*n) := by simp
      _ ≤ ∑ x ∈ rare n, a^shortcutOddCount (680*n) x :=
        sum_le_sum fun x hx => pow_le_pow_right₀ ha (mem_filter.mp hx).2.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  have base : (2^34)*(1+a)^680 ≤ (2:ℝ)^680*a^429 := by
    have q : ((2:ℚ)^34)*(1+17/10)^680 ≤ 2^680*(17/10)^429 := by decide +kernel
    dsimp [a]
    have h:= (Rat.cast_le (K:=ℝ)).mpr q
    push_cast at h
    exact h
  have pow := pow_le_pow_left₀ (by positivity : 0 ≤ (2^34)*(1+a)^680) base n
  rw [mul_pow,mul_pow,←pow_mul (1+a) 680 n,←pow_mul (2:ℝ) 680 n,←pow_mul a 429 n] at pow
  have scaled:=mul_le_mul_of_nonneg_left bound (by positivity : (0:ℝ) ≤ (2^34)^n)
  have combine : ((2^34)^n*(rare n).card : ℝ)*a^(429*n) ≤ (2:ℝ)^(680*n)*a^(429*n) := by
    rw [mul_assoc]
    exact scaled.trans pow
  have positive : 0 < a^(429*n) := by dsimp [a]; positivity
  exact_mod_cast (le_of_mul_le_mul_right combine positive)


/-- Positive cofactor candidates for a single arm and grade. -/
def arm (n A v : ℕ) : Prop := 429*n < shortcutOddCount (680*n) (A*v-1)
instance (n A v : ℕ) : Decidable (arm n A v) := inferInstanceAs (Decidable (_ < _))
def badArm (n A N : ℕ) := (Icc 1 N).filter (arm n A)

theorem arm_count {A : ℕ} (odd : Odd A) (n N : ℕ) :
    (badArm n A N).card ≤ (N/2^(680*n)+1)*(rare n).card := by
  let M := 2^(680*n)
  let idx (v : ℕ) := (v/M,(A*v-1)%M)
  have pos : 0 < A := by obtain ⟨a,ha⟩:=odd;omega
  have cop : Nat.Coprime M A :=
    (Nat.Coprime.pow_left _ (Nat.Coprime.symm (Nat.coprime_two_right.mpr odd)))
  have inj : Set.InjOn idx (↑(badArm n A N)) := by
    intro v hv w hw same
    have vpos := (mem_Icc.mp (mem_filter.mp hv).1).1
    have wpos := (mem_Icc.mp (mem_filter.mp hw).1).1
    have vp : 0<A*v := Nat.mul_pos pos vpos
    have wp : 0<A*w := Nat.mul_pos pos wpos
    have q : v/M=w/M := congrArg Prod.fst same
    have r : A*v-1 ≡ A*w-1 [MOD M] := congrArg Prod.snd same
    have t:=r.add_right 1
    rw [show A*v-1+1=A*v by omega,show A*w-1+1=A*w by omega] at t
    have eq : v%M=w%M := Nat.ModEq.cancel_left_of_coprime cop t
    have vdiv:=Nat.mod_add_div v M
    have wdiv:=Nat.mod_add_div w M
    rw [eq,q,wdiv] at vdiv
    exact vdiv.symm
  have bound : (badArm n A N).card ≤
    ((range (N/M+1)).product (rare n)).card := by
    apply card_le_card_of_injOn idx _ inj
    intro v hv
    have hi := (mem_Icc.mp (mem_filter.mp hv).1).2
    apply mem_product.mpr
    refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hi)),?_⟩
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),?_⟩
    simpa [idx,M,arm,shortcutOddCount_mod_pow] using (mem_filter.mp hv).2
  simpa [M] using bound

/-- Explicit majorant for all positive parents failing either prefix, with
no assumption about correlations between the two trajectories. -/
def bad (n X : ℕ) := (Icc 1 X).filter fun b =>
  429*n < shortcutOddCount (680*n) b ∨ 429*n < shortcutOddCount (680*n) (9*b-1)

theorem counts (n X : ℕ) : (2^34)^n*(bad n X).card ≤ 2*(X+1+2^(680*n)) := by
  let M:=(2:ℕ)^(680*n)
  have direct := arm_count (A:=1) (by decide) n (X+1)
  have upper := arm_count (A:=9) (by decide) n X
  let left := (Icc 1 X).filter fun b => 429*n < shortcutOddCount (680*n) b
  have inject : left.card ≤ (badArm n 1 (X+1)).card := by
    apply card_le_card_of_injOn (fun b => b+1) _ (by intro a _ b _ eq;exact Nat.add_right_cancel eq)
    intro b hb
    obtain ⟨hi,odd⟩:=mem_filter.mp hb
    obtain ⟨_,hX⟩:=mem_Icc.mp hi
    change b+1 ∈ badArm n 1 (X+1)
    apply mem_filter.mpr
    exact ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by simpa [arm] using odd⟩
  have union : bad n X ⊆ left ∪ badArm n 9 X := by
    intro b hb
    obtain ⟨hi,a|a⟩:=mem_filter.mp hb
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,a⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,a⟩)
  have one (Y : ℕ) : (2^34)^n*((Y/M+1)*(rare n).card) ≤ Y+M := by
    have rhs:=Nat.mul_le_mul_left (Y/M+1) (rare_bound n)
    have room:=Nat.div_mul_le_self Y M
    change (Y/M+1)*((2^34)^n*(rare n).card) ≤ (Y/M+1)*M at rhs
    nlinarith only [rhs,room]
  have lhs:=Nat.mul_le_mul_left ((2^34)^n) (inject.trans direct)
  have rhs:=Nat.mul_le_mul_left ((2^34)^n) upper
  have l:=(lhs.trans (one (X+1)))
  have r:=(rhs.trans (one X))
  have ub:=(card_le_card union).trans (card_union_le _ _)
  have sum:=Nat.mul_le_mul_left ((2^34)^n) ub
  change (2^34)^n*(bad n X).card ≤ 2*(X+1+M)
  nlinarith only [l,r,sum]
end CollatzConjecture.WholeParentRarePrefix
