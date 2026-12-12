import Collatz.Ledger.ShortcutOddCountMoment
import Mathlib.Data.Nat.ModEq

namespace CollatzConjecture.TowerParityPrefixCount
open Finset
def rare (n : ℕ) := (range (2^(100*n))).filter fun x => 60*n < shortcutOddCount (100*n) x

/-- The exceptional residue count is at most a quarter-power of the whole period. -/
theorem rare_bound (n : ℕ) : 4^n*(rare n).card ≤ 2^(100*n) := by
  let a : ℝ := 3/2
  have ha : 1 ≤ a := by norm_num [a]
  have moment : (∑ x ∈ range (2^(100*n)), a^shortcutOddCount (100*n) x)=(1+a)^(100*n) := by
    simpa using sum_shortcutOddCount_pow_dyadic a (100*n) 1
  have bound : ((rare n).card : ℝ)*a^(60*n) ≤ (1+a)^(100*n) := by
    rw [←moment]
    calc
      _ = ∑ x ∈ rare n, a^(60*n) := by simp
      _ ≤ ∑ x ∈ rare n, a^shortcutOddCount (100*n) x :=
        sum_le_sum fun x hx => pow_le_pow_right₀ ha (mem_filter.mp hx).2.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  have base : 4*(1+a)^100 ≤ (2:ℝ)^100*a^60 := by norm_num [a]
  have pow := pow_le_pow_left₀ (by positivity : 0 ≤ 4*(1+a)^100) base n
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul] at pow
  have scaled:=mul_le_mul_of_nonneg_left bound (by positivity : (0:ℝ) ≤ 4^n)
  have combine : (4^n*(rare n).card : ℝ)*a^(60*n) ≤ (2:ℝ)^(100*n)*a^(60*n) := by
    rw [mul_assoc]
    exact scaled.trans pow
  have positive : 0 < a^(60*n) := by dsimp [a]; positivity
  exact_mod_cast (le_of_mul_le_mul_right combine positive)


/-- Positive cofactor candidates for a single arm and grade. -/
def arm (n A v : ℕ) : Prop := 60*n < shortcutOddCount (100*n) (A*v-1)
instance (n A v : ℕ) : Decidable (arm n A v) := inferInstanceAs (Decidable (_ < _))
def badArm (n A N : ℕ) := (Icc 1 N).filter (arm n A)

theorem arm_count {A : ℕ} (odd : Odd A) (n N : ℕ) :
    (badArm n A N).card ≤ (N/2^(100*n)+1)*(rare n).card := by
  let M := 2^(100*n)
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

end CollatzConjecture.TowerParityPrefixCount
