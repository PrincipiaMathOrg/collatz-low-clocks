import Collatz.Community.Ledger.OneFamilySparseCharacterWindow

namespace CollatzConjecture.OneFamilySparseCharacterBank
open OneFamilySparseCharacterWindow (B)

private theorem words {b z : ℕ} (hit : TriplingExactWordDecision.bank b z=true) :
    ∃ d<(b+1).log2+1, ∃ h<(b+1).log2+1, ∃ u y : ℕ,
    0<u ∧ 0<y ∧ y+1=2^h*u ∧ 3^h*u=2^d*z+1 ∧ 196609*y≤b := by
  unfold TriplingExactWordDecision.bank at hit
  obtain ⟨d,dm,hd⟩ := List.any_eq_true.mp hit
  obtain ⟨h,hm,hh⟩ := List.any_eq_true.mp hd
  let u := (2^d*z+1)/3^h
  let y := 2^h*u-1
  change decide (0<u ∧ 0<y ∧ y+1=2^h*u ∧ 3^h*u=2^d*z+1 ∧ 196609*y≤b)=true at hh
  exact ⟨d,List.mem_range.mp dm,h,List.mem_range.mp hm,u,y,of_decide_eq_true hh⟩

private theorem scan : (List.range 203).all (fun d =>
    decide ((2^d*(6*B-1)+1)%729≠0)) = true := by decide +kernel

private theorem impossible (b : ℕ) (large : 243<b)
    (period : ∀ d<(b+1).log2+1, (2^d*(6*b-1)+1)%729 ≠ 0) :
    TriplingExactWordDecision.bank b (6*b-1)=false := by
  cases test : TriplingExactWordDecision.bank b (6*b-1) with
  | false => rfl
  | true =>
    obtain ⟨d,hd,h,_,u,y,_,_,size,eq,fund⟩ := words test
    by_cases six : 6≤h
    · have div : 729∣2^d*(6*b-1)+1 :=
        (Nat.pow_dvd_pow 3 six).trans (show 3^h∣2^d*(6*b-1)+1 from ⟨u,eq.symm⟩)
      exact (period d hd (Nat.mod_eq_zero_of_dvd div)).elim
    · have cap : 3^h≤243 := Nat.pow_le_pow_right (by decide) (show h≤5 by omega)
      have one : 1≤2^d := Nat.one_le_two_pow
      have one' : 1≤2^h := Nat.one_le_two_pow
      have loc := Nat.mul_le_mul_right (6*b-1) one
      have big := Nat.mul_le_mul_right u cap
      have uy := Nat.mul_le_mul_right u one'
      simp only [one_mul] at loc uy
      omega

theorem miss : TriplingExactWordDecision.bank B (6*B-1)=false := by
  apply impossible B (by decide)
  intro d hd
  have H : (B+1).log2+1=203 := by decide
  rw [H] at hd
  exact of_decide_eq_true (List.all_eq_true.mp scan d (List.mem_range.mpr hd))

end CollatzConjecture.OneFamilySparseCharacterBank
