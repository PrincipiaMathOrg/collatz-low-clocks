import Collatz.Ledger.HLForkMachine

/-!
# Exact opening time for a signed affine numerator

Given a common denominator M, each odd departure clears one
power of 3 forwards and one power of 2 backwards. Integrality
excludes a crossing from negative to nonnegative. Thus positivity
on any suffix suffices for the earliest guaranteed opening.
-/

namespace CollatzConjecture.HLAffineOpening

open HLScopeFilter HLPriority HLGridBound

variable {e f x m : Seq} {z c : ℕ → ℤ} {i j k r s M q C : ℕ}

structure Shadow (M : ℕ) (f : Seq) (z : ℕ → ℤ) : Prop where
  positive : 0<M
  gaps : ∀ i, 0<f i
  step : ∀ i, (2:ℤ)^f i*z (i+1)=3*z i+M

theorem Shadow.odd (a : Shadow M f z) (oq : Odd q) (d : q ∣ M)
    (initial : (q:ℤ) ∣ z 0) (i : ℕ) : (q:ℤ) ∣ z i := by
  induction i with
  | zero => exact initial
  | succ i ih =>
    have t : (q:ℤ) ∣ 2^f i*z (i+1) := by
      rw [a.step]
      exact dvd_add (dvd_mul_of_dvd_right ih _) (by exact_mod_cast d)
    exact (HLClippedClock.cop _ oq).symm.dvd_of_dvd_mul_left t

theorem Shadow.forward (a : Shadow M f z) (oq : Odd q) (d : q*3^s ∣ M)
    (initial : (q:ℤ) ∣ z 0) (l : s ≤ i) : ((q*3^s:ℕ):ℤ) ∣ z i := by
  induction s generalizing i with
  | zero => simpa using a.odd oq (by simpa using d) initial i
  | succ s ih =>
    obtain _|i := i
    · omega
    have d' : q*3^s ∣ M := dvd_trans (Nat.mul_dvd_mul_left _
      (pow_dvd_pow 3 (Nat.le_succ s))) d
    have t : ((q*3^(s+1):ℕ):ℤ) ∣ 2^f i*z (i+1) := by
      rw [a.step]
      apply dvd_add _ (by exact_mod_cast d)
      rw [pow_succ,←Nat.mul_assoc,Nat.cast_mul,mul_comm (3:ℤ)]
      exact mul_dvd_mul (ih d' (by omega)) (by simp)
    have oc : Odd (q*3^(s+1)) := oq.mul ((by decide : Odd (3:ℕ)).pow)
    exact (HLClippedClock.cop _ oc).symm.dvd_of_dvd_mul_left t

theorem Shadow.backward (a : Shadow M f z) (d : 2^r ∣ M) (i : ℕ) :
    (2:ℤ)^r ∣ z i := by
  induction r generalizing i with
  | zero => simp
  | succ r ih =>
    have u := ih ((pow_dvd_pow 2 (Nat.le_succ r)).trans d) (i+1)
    have t : (2:ℤ)^(r+1) ∣ 2^f i*z (i+1) := by
      rw [pow_succ']
      exact mul_dvd_mul (dvd_pow_self _ (a.gaps i).ne') u
    rw [a.step] at t
    have v := dvd_sub t (by exact_mod_cast d : (2:ℤ)^(r+1) ∣ (M:ℤ))
    rw [add_sub_cancel_right] at v
    exact (HLClippedClock.cop (r+1) (by decide : Odd (3:ℕ))).dvd_of_dvd_mul_left (by
      simpa using v)

#print axioms Shadow.odd
#print axioms Shadow.forward
#print axioms Shadow.backward

theorem Shadow.divides (a : Shadow M f z) (oq : Odd q) (h : M=2^r*(q*3^s))
    (initial : (q:ℤ) ∣ z 0) (l : s ≤ i) : (M:ℤ) ∣ z i := by
  have u := a.backward (r:=r) (by rw [h]; exact dvd_mul_right _ _) i
  have v := a.forward oq (s:=s) (by rw [h]; exact dvd_mul_left _ _) initial l
  have b : Odd (q*3^s) := oq.mul ((by decide : Odd (3:ℕ)).pow)
  rw [h,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact (HLClippedClock.cop r b).mul_dvd u v

def Eventually (z : ℕ → ℤ) : Prop := ∃ N, ∀ i, 0 ≤ z (N+i)

theorem Shadow.pos (a : Shadow M f z) (div : ∀ i, s ≤ i → (M:ℤ) ∣ z i)
    (ev : Eventually z) (l : s ≤ i) : 0<z i := by
  obtain ⟨N,t⟩ := ev
  have step (j : ℕ) (u : s ≤ j) (p : 0 ≤ z (j+1)) : 0<z j := by
    obtain ⟨v,g⟩ := div j u
    obtain ⟨w,h⟩ := div (j+1) (by omega)
    have mp := a.positive
    have mv : (2:ℤ)^f j*w=3*v+1 := by
      apply mul_left_cancel₀ (show (M:ℤ) ≠ 0 by omega)
      have d := a.step j
      rw [g,h] at d
      linear_combination d
    have wp : 0≤w := nonneg_of_mul_nonneg_right (h ▸ p) (by omega : (0:ℤ)<M)
    by_cases m : w=0
    · rw [m,mul_zero] at mv
      omega
    have q : 2 ≤ (2:ℤ)^f j := by
      simpa using pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (show 1 ≤ f j from a.gaps j)
    have y := mul_le_mul_of_nonneg_left (by omega : (1:ℤ)≤w) (show (0:ℤ)≤2^f j by omega)
    rw [g]
    exact mul_pos (by omega) (by omega)
  have retreat (k j : ℕ) (l : s ≤ j) (p : 0 ≤ z (j+k)) : 0 ≤ z j := by
    induction k generalizing j with
    | zero => exact p
    | succ k ih =>
      rw [show j+(k+1)=j+1+k by omega] at p
      exact (step j l (ih (j+1) (by omega) p)).le
  exact step i l (retreat N _ (by omega) (by rw [Nat.add_comm]; exact t _))

theorem Shadow.opening (a : Shadow M f z) (oq : Odd q) (h : M=2^r*(q*3^s))
    (initial : (q:ℤ) ∣ z 0) (ev : Eventually z) (l : s ≤ i) :
    ∃ y, Marks y (drop f i) ∧ ∀ j, (M:ℤ)*y j=z (i+j) := by
  have d := fun j (hj : s ≤ j) => a.divides oq h initial hj
  have v (j : ℕ) : ∃ n : ℕ, (M:ℤ)*n=z (i+j) := by
    obtain ⟨n,w⟩ := d (i+j) (by omega)
    have u : 0<n := pos_of_mul_pos_right (w ▸ a.pos d ev (by omega : s ≤ i+j))
      (by positivity : (0:ℤ) ≤ M)
    exact ⟨n.toNat,by rwa [Int.toNat_of_nonneg u.le,eq_comm]⟩
  choose y g using v
  refine ⟨y,⟨fun j => a.gaps _,?_⟩,g⟩
  intro j
  apply Int.ofNat_inj.mp
  push_cast
  apply mul_left_cancel₀ (by exact_mod_cast a.positive.ne' : (M:ℤ)≠0)
  rw [mul_left_comm,g,←Nat.add_assoc,drop,a.step,mul_add,mul_left_comm (M:ℤ) 3,g,mul_one]

#print axioms Shadow.divides
#print axioms Shadow.pos
#print axioms Shadow.opening

end CollatzConjecture.HLAffineOpening
