import Collatz.Community.Ledger.InversePhaseSynchronization

/-! A scalar inverse score. Every update constructs a valid word witness.
The comparison with the original height holds at arbitrarily late clocks. -/
namespace CollatzConjecture.InverseGainScore
open Q5InversePrefix InversePhaseSynchronization
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- The two small rational-power comparisons give one bit of slack for
up to 21 odd predecessors. There is no bound on k, h, or j. -/
theorem score_price (h k j a : ℕ) (ha : a ≤ 21)
    (hg : 279*k+176*j < 279*a+176*h) :
    2^j * 6145^k ≤ 3^a * (2^h * 2048^k) := by
  have h1 : (6145:ℕ)^176 ≤ 2^279 * 2048^176 := by decide +kernel
  have h2 : (2:ℕ)^(279*a) ≤ 2 * (3^176)^a := by
    interval_cases a <;> decide +kernel
  have he : 2 * (2^j * 6145^k)^176 ≤ 2 * (3^a * (2^h * 2048^k))^176 := by
    calc
      _ = 2 * (2^(176*j) * (6145^176)^k) := by
        rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm j 176,Nat.mul_comm k 176,pow_mul 6145]
      _ ≤ 2 * (2^(176*j) * (2^279 * 2048^176)^k) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 k))
      _ = 2^((279*k+176*j)+1) * (2048^176)^k := by
        rw [mul_pow,← pow_mul,pow_succ 2 (279*k+176*j),pow_add 2 (279*k) (176*j)]
        exact (show ∀ a b c d : ℕ, a * (b * (c * d)) = (c * b * a) * d from
          fun _ _ _ _ => by ac_rfl) _ _ _ _
      _ ≤ 2^(279*a+176*h) * (2048^176)^k :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hg)
      _ = 2^(279*a) * (2^(176*h) * (2048^176)^k) := by rw [pow_add,mul_assoc]
      _ ≤ 2*(3^176)^a * (2^(176*h) * (2048^176)^k) := Nat.mul_le_mul_right _ h2
      _ = _ := by
        rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
          Nat.mul_comm a 176,Nat.mul_comm k 176,Nat.mul_comm h 176,mul_assoc]
  by_contra! hlt
  have ht := Nat.pow_lt_pow_left hlt (by decide : (176:ℕ) ≠ 0)
  omega

/-- An entry in the table certifies one admissible path, irrespective
of whether the entry is the largest possible. -/
def Witness (d x s : ℕ) : Prop :=
  ∃ (w : List Bool) (a : ℕ), a ≤ d ∧ mul3 w = 3^a ∧ Fits w x ∧
    s + 176*w.length = 279*a

theorem empty (d x : ℕ) : Witness d x 0 :=
  ⟨[],0,Nat.zero_le _,by simp [mul3],by simp [Fits,mul3,offset,Nat.ModEq,Nat.mod_one],by simp⟩

theorem transport {d x y s : ℕ} (hw : Witness d x s)
    (he : y ≡ x [MOD 3^d]) : Witness d y s := by
  obtain ⟨w,a,ha,hm,hf,hs⟩ := hw
  refine ⟨w,a,ha,hm,?_,hs⟩
  have h := he.of_dvd (pow_dvd_pow 3 ha)
  rw [← hm] at h
  exact (h.mul_left _).trans hf

theorem double {d x s : ℕ} (hw : Witness d (2*x) (s+176)) :
    Witness d x s := by
  obtain ⟨w,a,ha,hm,hf,hs⟩ := hw
  refine ⟨false::w,a,ha,hm,?_,?_⟩
  · simpa only [Fits,List.length_cons,pow_succ,offset,mul3,mul_assoc] using hf
  · rw [List.length_cons]
    omega

theorem odd {d x y s : ℕ} (he : 3*y+1=2*x) (hw : Witness d y s) :
    Witness (d+1) x (s+103) := by
  obtain ⟨w,a,ha,hm,hf,hs⟩ := hw
  refine ⟨true::w,a+1,by omega,by rw [mul3,hm,pow_succ'],?_,?_⟩
  · unfold Fits at hf ⊢
    rw [List.length_cons,pow_succ,mul_assoc,← he,offset,mul3,
      show 2^w.length*(3*y+1)=2^w.length+3*(2^w.length*y) by ring]
    exact (hf.mul_left' 3).add_left _
  · rw [List.length_cons]
    omega

/-- Apply a table entry at a phase reconstructed from just the observed
parities and the available initial trits. -/
theorem gain_merger (n D seed d h r s : ℕ) (hn : 2048 ≤ n)
    (hseed : n ≡ seed [MOD 3^d]) (hr : r ≤ D) (hk : r ≤ d+odds n h)
    (hr21 : r ≤ 21) (hp : 0 < s)
    (hw : Witness r (track n D seed h) s) (hg : 279*odds n h < 176*h+s) :
    MeetsSmaller n := by
  obtain ⟨w,a,ha,hm,hf,hs⟩ := hw
  refine tracked_merger w n D seed d h a hn hseed (by omega) (by omega)
    (by omega) hm hf ?_
  rw [hm]
  exact score_price h (odds n h) w.length a (by omega) (by omega)

#print axioms gain_merger
#print axioms odd
#print axioms double
end CollatzConjecture.InverseGainScore
