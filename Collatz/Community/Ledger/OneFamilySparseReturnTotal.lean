import Collatz.Community.Ledger.OneFamilySparseReturnReading

namespace CollatzConjecture.OneFamilySparseReturnTotal
open OneFamilySparseReturnAlphabet (headers alphabet good)
open OneFamilySparseReturnReading (cert original_of_reading)
open HeightOneSparseJacobiOriginal (Accepts)
open TriplingOneFamilySparseRequests (Q)
open OneFamilyChainEndToEnd (V)

/-- Solve a dyadic affine address at any odd modulus with natural witnesses. -/
private theorem solve (k m a r : ℕ) (odd : m%2 = 1) :
    ∃ t v : ℕ, a+2^k*t = r+m*v := by
  induction k with
  | zero =>
    have hm : 1 ≤ m := by omega
    have ha := Nat.mul_le_mul_right a hm
    simp only [Nat.one_mul] at ha
    exact ⟨r+m*a-a,a,by simp only [pow_zero,Nat.one_mul]; omega⟩
  | succ k ih =>
    obtain ⟨t,v,eqn⟩ := ih
    by_cases even : t%2 = 0
    · have h : 2*(t/2)=t := by omega
      exact ⟨t/2,v,by rw [pow_succ,Nat.mul_assoc,h,eqn]⟩
    · have h : 2*((t+m)/2)=t+m := by omega
      refine ⟨(t+m)/2,v+2^k,?_⟩
      rw [pow_succ,Nat.mul_assoc,h,Nat.mul_add,←Nat.add_assoc,eqn]
      ring

private theorem pivot (k m a r : ℕ) (odd : m%2 = 1) (hr : r < m) :
    ∃ t : ℕ, t < m ∧ (a+2^k*t)%m = r := by
  obtain ⟨t,v,h⟩ := solve k m a r odd
  refine ⟨t%m,Nat.mod_lt _ (by omega),?_⟩
  calc
    (a+2^k*(t%m))%m = (a+2^k*t)%m := by
      simp [Nat.add_mod,Nat.mul_mod]
    _ = r := by rw [h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]

def modulus (w : List (ℕ × ℕ)) := 3^(91+14*w.length)

private theorem odd_mod (w : List (ℕ × ℕ)) : modulus w % 2 = 1 := by
  unfold modulus
  rw [Nat.pow_mod]
  simp

theorem every_word (w : List (ℕ × ℕ)) (hw : ∀ a ∈ w, a ∈ headers) :
    ∃ r : ℕ, r < modulus w ∧
      ∀ x s : ℕ, x % modulus w = r → modulus w ∣ s → cert w x s = true := by
  induction w with
  | nil =>
    refine ⟨5001829608102353063841358835287658026903423,by decide,?_⟩
    intro x s hx hs
    have em : modulus [] = 3^91 := by simp [modulus]
    rw [em] at hx hs
    simpa only [cert,Bool.and_eq_true,beq_iff_eq] using And.intro hx (Nat.mod_eq_zero_of_dvd hs)
  | cons row w ih =>
    have goodRow := List.all_eq_true.mp alphabet.2.2 row (hw row (by simp))
    simp only [good,Bool.and_eq_true,decide_eq_true_eq] at goodRow
    have hz : row.2 < 4782969 := goodRow.1.1.2
    obtain ⟨r,hr,prior⟩ := ih (fun a ha => hw a (List.mem_cons_of_mem _ ha))
    obtain ⟨q,hq,hp⟩ := pivot 22 (modulus w) row.1 r (odd_mod w) hr
    change (row.1+4194304*q) % modulus w = r at hp
    have wide : modulus (row::w) = 4782969*modulus w := by
      unfold modulus
      simp only [List.length_cons]
      rw [show 91+14*(w.length+1)=14+(91+14*w.length) by omega,pow_add]
      rfl
    refine ⟨row.2+4782969*q,by rw [wide]; omega,?_⟩
    intro x s hx hs
    rw [wide] at hx hs
    obtain ⟨j,rfl⟩ := hs
    let v := x/(4782969*modulus w)
    have base : x = row.2+4782969*(q+modulus w*v) := by
      have d := Nat.mod_add_div x (4782969*modulus w)
      rw [hx] at d
      calc
        x = (row.2+4782969*q)+(4782969*modulus w)*v := d.symm
        _ = _ := by ring
    have xmod : x%4782969 = row.2 := by omega
    have xdiv : x/4782969 = q+modulus w*v := by omega
    have sdiv : (4782969*modulus w*j)/4782969 = modulus w*j := by
      rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    have smod : (4782969*modulus w*j)%4782969 = 0 := by rw [Nat.mul_assoc]; simp
    simp only [cert,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    refine ⟨⟨⟨hw row (by simp),xmod⟩,smod⟩,?_⟩
    apply prior
    · rw [xdiv,show row.1+4194304*(q+modulus w*v) =
          (row.1+4194304*q)+modulus w*(4194304*v) by ring,Nat.add_mul_mod_self_left,hp]
    · rw [sdiv]
      exact ⟨4194304*j,by ring⟩

/-- Every word has a least nonnegative cofactor address supporting the original callback. -/
theorem all_cofactors (w : List (ℕ × ℕ)) (hw : ∀ a ∈ w, a ∈ headers) :
    ∃ r : ℕ, r < modulus w ∧
      ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) →
      ∀ B : ℕ, Accepts B (154+432*r) (2^4*3^((91+14*w.length)+3)) →
      TriplingAgreementBelowWith V P B → Q P B := by
  obtain ⟨a,ha,sound⟩ := every_word w hw
  obtain ⟨r,hr,matchAddress⟩ := pivot 12 (modulus w) 1459 a (odd_mod w) ha
  refine ⟨r,hr,?_⟩
  intro P inv B hit below
  apply original_of_reading inv w (r:=r) (e:=91+14*w.length) _ hit below
  apply sound
  · exact matchAddress
  · exact dvd_mul_left _ _

#print axioms every_word
#print axioms all_cofactors
end CollatzConjecture.OneFamilySparseReturnTotal
