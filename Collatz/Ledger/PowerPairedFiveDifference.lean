import Collatz.Ledger.PowerPairedFirstExit

/-!
# Small differences at a return to the same cofactor

The mod 16320 certificate uses the two periods after the short initial
sections. For difference 17 the powers must both be squares.
-/
namespace CollatzConjecture.PowerPairedPropagation
open PowerPairedGaps (Data U Reverse Pinned)
open PowerCofactorJoins (A B left)
open PowerPairedLists (Earlier)
open PowerPairedHeight (odd_three)
open PowerShortWitness (Missing)
open PowerPairedColumn (Exit)
open PowerLeftRay (iterate)
open Row314CriticalTransfer (Inv)
open PowerPairedThird (inv early minfail)
open PowerBoundaryQuartet (halves)
open Row314TowerZero (minus_line zero_line)
open PowerSixShort (turn)
open PowerPairedSlide (half)

set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

variable {s : Data} {P : ℕ → Prop} {q t u v l w a b j i k r x y h z n e X M : ℕ}


namespace FiveDifference

private theorem reduce (x c l m : ℕ) (e : x^(c+l)%m=x^c%m) (p : c≤a) (pos : 0<l) :
    ∃ i : Fin l, x^a%m=x^(c+i.val)%m := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases h : a<c+l
    · exact ⟨⟨a-c,by omega⟩,by simp [Nat.add_sub_cancel' p]⟩
    obtain ⟨i,z⟩:=ih (a-l) (by omega) (by omega)
    refine ⟨i,?_⟩
    let u:=a-l-c
    calc
      _ = x^(c+l+u)%m := by unfold u;rw [show c+l+(a-l-c)=a by omega]
      _ = x^(c+u)%m := by rw [pow_add,pow_add x c u,Nat.mul_mod,e,←Nat.mul_mod]
      _ = _ := by rw [show c+u=a-l by unfold u;omega];exact z

private theorem residues (ha : 6≤a) (hb : 1≤b) :
    3^b≠2^a+1 ∧ 3^b≠2^a+5 ∧ 3^b≠2^a+11 ∧
    2^a≠3^b+1 ∧ 2^a≠3^b+5 := by
  have check : ∀ i : Fin 8, ∀ j : Fin 16,
      let x:=2^(6+i.val)%16320
      let y:=3^(1+j.val)%16320
      y≠(x+1)%16320 ∧ y≠(x+5)%16320 ∧ y≠(x+11)%16320 ∧
      x≠(y+1)%16320 ∧ x≠(y+5)%16320 := by decide
  obtain ⟨i,p⟩:=reduce 2 6 8 16320 (by decide) ha (by decide)
  obtain ⟨j,q⟩:=reduce 3 1 16 16320 (by decide) hb (by decide)
  have z:=check i j
  dsimp only at z
  rw [←p,←q] at z
  omega

private theorem seventeen (ha : 8≤a) (n : 1≤b) : 3^b≠2^a+17 := by
  intro e
  have m : 2^a%8=0 :=
    Nat.mod_eq_zero_of_dvd (show 2^3 ∣ 2^a from pow_dvd_pow 2 (by omega))
  have t : 3^b%3=0 :=
    Nat.mod_eq_zero_of_dvd (by simpa only [pow_one] using pow_dvd_pow 3 n)
  have a₀ : a=2*(a/2) := by
    by_contra no
    have h : 2^a%3=2 := by
      rw [show a=2*(a/2)+1 by omega,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod]
      norm_num
    omega
  have b₀ : b=2*(b/2) := by
    by_contra no
    have h : 3^b%8=3 := by
      rw [show b=2*(b/2)+1 by omega,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod]
      norm_num
    omega
  have z : (3^(b/2))^2=(2^(a/2))^2+17 := by
    rw [← pow_mul,← pow_mul,mul_comm _ 2,mul_comm (a/2) 2,←a₀,←b₀,e]
  have l : 2^(a/2) < 3^(b/2) := by
    by_contra! g
    have l:=Nat.pow_le_pow_left g 2
    omega
  have c : 16 ≤ 2^(a/2) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 4≤a/2)
  have u:=Nat.pow_le_pow_left (show 2^(a/2)+1≤3^(b/2) by omega) 2
  nlinarith

theorem lower (hb : 6≤b) (d : n=1 ∨ n=5 ∨ n=11 ∨ n=17)
    (z : 3^b*r=2^a*r+n) : False := by
  have p : 0<r := by by_contra! h;rw [show r=0 by omega,mul_zero,mul_zero] at z;omega
  have lt : 2^a<3^b := Nat.lt_of_mul_lt_mul_right (show 2^a*r<3^b*r by omega)
  have f : (3^b-2^a)*r=n := by rw [Nat.sub_mul];omega
  have dv : (3^b-2^a) ∣ n := ⟨r,f.symm⟩
  have c : 3^b-2^a=1 ∨ 3^b-2^a=5 ∨ 3^b-2^a=11 ∨ 3^b-2^a=17 := by
    rcases d with rfl|rfl|rfl|rfl
    · exact .inl (Nat.eq_one_of_dvd_one dv)
    · have := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp dv
      omega
    · have := (Nat.dvd_prime (by decide : Nat.Prime 11)).mp dv
      omega
    have := (Nat.dvd_prime (by decide : Nat.Prime 17)).mp dv
    omega
  have hi : 8≤a := by
    by_contra! h
    have h₀:=Nat.pow_le_pow_right (by decide : 0<2) (by omega : a≤7)
    have h₁:=Nat.pow_le_pow_right (by decide : 0<3) hb
    omega
  have l:=residues (by omega : 6≤a) (by omega : 1≤b)
  have no:=seventeen (b:=b) hi (by omega)
  omega

theorem upper (hb : 6≤b) (d : n=1 ∨ n=5)
    (z : 2^a*r=3^b*r+n) : False := by
  have lt : 3^b<2^a := Nat.lt_of_mul_lt_mul_right (show 3^b*r<2^a*r by omega)
  have f : (2^a-3^b)*r=n := by rw [Nat.sub_mul];omega
  have dv : (2^a-3^b) ∣ n := ⟨r,f.symm⟩
  have c : 2^a-3^b=1 ∨ 2^a-3^b=5 := by
    rcases d with rfl|rfl
    · exact .inl (Nat.eq_one_of_dvd_one dv)
    exact (Nat.dvd_prime (by decide : Nat.Prime 5)).mp dv
  have hi : 6≤a := by
    by_contra! h
    have h₀:=Nat.pow_le_pow_right (by decide : 0<2) (by omega : a≤5)
    have h₁:=Nat.pow_le_pow_right (by decide : 0<3) hb
    omega
  have l:=residues hi (by omega : 1≤b)
  omega

end FiveDifference

#print axioms FiveDifference.lower
#print axioms FiveDifference.upper
end CollatzConjecture.PowerPairedPropagation
