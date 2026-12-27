import Collatz.Community.Ledger.WalletPhysicalExponential
namespace CollatzConjecture.WalletRoundedRough
local notation "T" => shortcutStep
def Rough (g : ℕ) : Prop := ∃ p, p.Prime ∧ p∣g ∧ p≠2 ∧ p≠3

theorem coeff {g : ℕ} (rough : Rough g) (i j a b : ℕ) : 2^j*3^a*g≠2^i*3^b := by
  rintro eq
  obtain ⟨p,prime,pdv,two,three⟩:=rough
  have div : p∣2^i*3^b := eq ▸ dvd_mul_of_dvd_right pdv _
  rcases prime.dvd_mul.mp div with h|h
  · exact two ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow h))
  · exact three ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_three).mp (prime.dvd_of_dvd_pow h))

private theorem bounded (x j : ℕ) : ∃ a e, a≤j ∧ 2^j*T^[j] x=3^a*x+e ∧ e≤3^j := by
  obtain ⟨e,eq,le⟩:=WalletRegularScalar.exact_overhead j x
  rw [shortcutSlope_eq_three_pow] at eq le
  let a:=shortcutOddCount j x
  have aj : a≤j:=shortcutOddCount_le ..
  have hi : 2^(j-a)*3^a≤3^j := by
    calc
      _ ≤ 3^(j-a)*3^a := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) _)
      _ = _ := by rw [←pow_add,Nat.sub_add_cancel aj]
  change e+2^j≤2^(j-a)*3^a at le
  exact ⟨a,e,aj,eq,(Nat.le_add_right e (2^j)).trans (le.trans hi)⟩

private theorem gap {A B x u v : ℕ} (neq : A≠B) (eq : A*x+u=B*x+v) : x≤u+v := by
  rcases lt_or_gt_of_ne neq with lt|gt
  · have h:=Nat.mul_le_mul_right x (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul] at h
    omega
  · have h:=Nat.mul_le_mul_right x (Nat.succ_le_of_lt gt)
    rw [Nat.succ_mul] at h
    omega

theorem lower {D g r i j H : ℕ} (rough : Rough g) (ih : i≤H) (jh : j≤H)
    (meet : T^[i] (g*D+r)=T^[j] D) : D≤(r+2)*6^H := by
  obtain ⟨a,e,ai,left,ec⟩:=bounded (g*D+r) i
  obtain ⟨b,f,bj,right,fc⟩:=bounded D j
  have el : 2^j*(3^a*(g*D+r)+e)=2^i*(3^b*D+f) := by
    rw [←left,←right,meet];ring
  have eq : (2^j*3^a*g)*D+(2^j*3^a*r+2^j*e)=(2^i*3^b)*D+2^i*f := by
    calc _ = 2^j*(3^a*(g*D+r)+e) := by ring
         _ = 2^i*(3^b*D+f) := el
         _ = _ := by ring
  have six : 2^H*3^H=6^H := by rw [←mul_pow];rfl
  have le (u v : ℕ) (uH : u≤H) (vH : v≤3^H) : 2^u*v≤6^H := by
    rw [←six];exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) uH) vH
  have o:=le j (3^a) jh (Nat.pow_le_pow_right (by decide) (ai.trans ih))
  have p:=le j e jh (ec.trans (Nat.pow_le_pow_right (by decide) ih))
  have q:=le i f ih (fc.trans (Nat.pow_le_pow_right (by decide) jh))
  have z:=gap (coeff rough i j a b) eq
  have w:=Nat.mul_le_mul_right r o
  calc D ≤ (2^j*3^a*r+2^j*e)+2^i*f := z
       _ ≤ (6^H*r+6^H)+6^H := by omega
       _ = _ := by ring
#print axioms coeff
#print axioms lower
end CollatzConjecture.WalletRoundedRough
