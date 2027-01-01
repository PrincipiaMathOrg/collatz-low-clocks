import Collatz.Community.Ledger.SparseGateSplice

/-! Exact tail and alternative-ray test for the fixed bridge of n-f1e014023c. -/
namespace CollatzConjecture.SparseBridgeExactTail
open Function SparseReverseBlocks SparseMixedGate
open SparseBalancedGate (X)
open TriplingSparseObstruction (oorWitness)
open TriplingOneFamilySparseRequests (RequestRay drops parent sparse_iff)
open TriplingMersenneSupport (S paperRequests)
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

def firstRay : RequestRay := ⟨615,576,154,144⟩
def Alt (v : ℕ) : Prop := ∃ r ∈ paperRequests, r ≠ firstRay ∧ ∃ t,
  0 < r.parentStride ∧ parent r t = buyer v ∧
  drops (TriplingOneFamilySparseRequests.source r t)
    (TriplingOneFamilySparseRequests.source r t).size
    (TriplingOneFamilySparseRequests.source r t) = false

def Tail (v τ y : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ (S0 v).size - τ → S0 v ≤ shortcutStep^[j] y

private theorem step (n : ℕ) :
    shortcutStep n = if n%2=0 then n/2 else (3*n+1)/2 := by
  show (if Even n then n/2 else (3*n+1)/2) = _
  simp only [Nat.even_iff]

private theorem alive (s f x : ℕ) (p : 0<x) (d : drops s f x = false) :
    ∀ a ≤ f, s ≤ shortcutStep^[a] x := by
  induction f generalizing x with
  | zero =>
    simp [drops] at d
    intro a ha
    have : a=0 := by omega
    subst a
    simp only [iterate_zero_apply]
    omega
  | succ f ih =>
    have bad : ¬ (0<x ∧ x<s) := by
      intro h
      simp [drops,h] at d
    have rest : drops s f (shortcutStep x)=false := by simpa [drops,bad] using d
    have hp : 0<shortcutStep x := by rw [step]; split <;> omega
    rintro (_|a) ha
    · simp only [iterate_zero_apply]; omega
    · rw [iterate_succ_apply]
      exact ih _ hp rest _ (by omega)

theorem split_support (v : ℕ) : S (buyer v) ↔ oorWitness (buyer v) ∨ Alt v := by
  unfold S
  rw [sparse_iff]
  constructor
  · rintro ⟨r,hr,t,hp,eq,_,safe⟩
    by_cases e : r=firstRay
    · subst r
      change 154+144*t=buyer v at eq
      have sh : 615+576*t=S0 v := by unfold S0 buyer; unfold buyer at eq; omega
      left
      refine ⟨t,eq.symm,?_,alive (615+576*t) _ (615+576*t) (by omega) safe⟩
      rw [sh]; exact (source v).1
    · exact Or.inr ⟨r,hr,e,t,hp,eq,safe⟩
  · rintro (h|⟨r,hr,_,t,hp,eq,safe⟩)
    · exact sparse_iff.mp (SparseGate881.support h)
    · exact ⟨r,hr,t,hp,eq,by unfold buyer; omega,safe⟩

variable {v k q w L m : ℕ}

theorem safePrefix (vk : v<k) (bin : 2^q*w=tower v) (hm : m=0 ∨ m=3)
    (core : ∀ j<L, 4*buyer k ≤ shortcutStep^[j] (shortcutStep^[q+6] (S0 v)))
    (hit : shortcutStep^[L] (shortcutStep^[q+6] (S0 v))=shortcutStep^[m] (X k)) :
    ∀ a, 1≤a → a≤L+(q+6) → S0 v < shortcutStep^[a] (S0 v) := by
  intro a ha hi
  by_cases early : a<4
  · unfold S0 buyer
    interval_cases a <;> simp only [iterate_succ_apply,iterate_zero_apply,step] <;>
      split_ifs <;> omega
  by_cases up : a≤q+6
  · have four : shortcutStep^[4] (S0 v)=4*tower v-1 := by
      rw [show 4=2+2 by decide,iterate_add_apply,(source v).1,(source v).2.1]
    have wp : 0<w := by
      by_contra! h
      rw [show w=0 by omega,mul_zero] at bin
      unfold tower at bin; omega
    have e : 4*tower v = 2^(q+2)*w := by rw [←bin,pow_add]; ring
    rw [show a=a-4+4 by omega,iterate_add_apply,four,e,
      TriplingSparseWitness.tower_prefix _ _ _ (show a-4≤q+2 by omega) wp]
    have lb := Nat.mul_le_mul_right (2^(q+2-(a-4))*w)
      (Nat.pow_le_pow_left (by decide : 2≤3) (a-4))
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le (show a-4≤q+2 by omega),←e] at lb
    unfold S0 buyer; unfold tower at lb; omega
  rw [show a=a-(q+6)+(q+6) by omega,iterate_add_apply]
  by_cases lt : a-(q+6)<L
  · exact lt_of_lt_of_le (by unfold S0 buyer; omega) (core _ lt)
  rw [show a-(q+6)=L by omega,hit]
  rcases hm with rfl|rfl <;> unfold X S0 buyer <;>
    simp only [iterate_succ_apply,iterate_zero_apply,step] <;> (try split_ifs) <;> omega

theorem exact_tail (vp : 0<v) (vk : v<k) (bin : 2^q*w=tower v) (hm : m=0 ∨ m=3)
    (core : ∀ j<L, 4*buyer k ≤ shortcutStep^[j] (shortcutStep^[q+6] (S0 v)))
    (hit : shortcutStep^[L] (shortcutStep^[q+6] (S0 v))=shortcutStep^[m] (X k)) :
    (oorWitness (buyer v) ↔ Tail v (L+(q+6)) (shortcutStep^[m] (X k))) ∧
    (S (buyer v) ↔ Tail v (L+(q+6)) (shortcutStep^[m] (X k)) ∨ Alt v) := by
  have e : oorWitness (buyer v) ↔ Tail v (L+(q+6)) (shortcutStep^[m] (X k)) := by
    constructor
    · rintro ⟨t,eq,_,safe⟩
      have sh : 615+576*t=S0 v := by unfold S0 buyer; unfold buyer at eq; omega
      rw [sh] at safe
      intro j hj hj'
      have h:=safe (j+(L+(q+6))) (by omega)
      rw [iterate_add_apply,iterate_add_apply shortcutStep L,hit] at h
      exact h
    · intro tail
      have sh : 615+576*(v-1)=S0 v := by unfold S0 buyer; omega
      refine ⟨v-1,by unfold buyer; omega,by rw [sh];exact (source v).1,?_⟩
      rw [sh]
      intro a ha
      by_cases early : a≤L+(q+6)
      · by_cases h : a=0
        · subst a; exact le_rfl
        exact (safePrefix vk bin hm core hit a (by omega) early).le
      rw [show a=a-(L+(q+6))+(L+(q+6)) by omega,iterate_add_apply,
        iterate_add_apply shortcutStep L,hit]
      exact tail _ (by omega) (by omega)
  exact ⟨e,by rw [split_support,e]⟩

#print axioms exact_tail
end CollatzConjecture.SparseBridgeExactTail
