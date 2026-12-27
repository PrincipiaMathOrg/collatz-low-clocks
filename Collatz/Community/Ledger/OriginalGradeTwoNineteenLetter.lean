import Collatz.Community.Ledger.OriginalSignedWallGradeTwoNineteen
import Collatz.Community.Ledger.OriginalTernaryReturnWords

/-! # The 512Y − 89 descent as a letter in an original-pair return word

An output residue at p ternary digits pulls back to one input residue
at h+1+p digits. Every selected input is 19 modulo 27, independently
of the choice of admitted output. -/
namespace CollatzConjecture.OriginalGradeTwoNineteenLetter

open OriginalSignedWallGradeTwoNineteen (Address Child of_balance sector)
open OriginalTernaryReturnWords (Letter Trace)
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
open private grade_of_sector from Collatz.Community.Ledger.OriginalSignedWallGradeTwoNineteen

private abbrev A (h : ℕ) := 2^(h+9)
private abbrev Q (h : ℕ) := 3^(h+1)
private abbrev K (h : ℕ) := 5*3^h+89*2^h

private theorem single {h p c B : ℕ} (digits : 2≤p) (admitted : c%9=1)
    (fine : A h*B ≡ Q h*c+K h [MOD 3^(h+1+p)]) : Address h B := by
  have low : A h*B ≡ Q h*c+K h [MOD 3^(h+3)] := fine.of_dvd (pow_dvd_pow 3 (by omega))
  have bit : 3*c+5 ≡ 8 [MOD 27] := ((show c ≡ 1 [MOD 9] from admitted).mul_left' 3).add_right 5
  have scaled : Q h*c+K h ≡ 2^h*89+8*3^h [MOD 3^(h+3)] := by
    rw [pow_add (3:ℕ) h 3,show Q h*c+K h=3^h*(3*c+5)+2^h*89 by unfold Q K;rw [pow_succ];ring,
      show 2^h*89+8*3^h=3^h*8+2^h*89 by ring]
    exact (bit.mul_left' (3^h)).add_right _
  unfold Address
  rw [show 2^h*(512*B)=A h*B by unfold A;rw [pow_add];ring]
  exact low.trans scaled

/-- The exact input precision is h+1+p. One class works for every
requested lower size bound on the child. -/
theorem lift_class (h p c : ℕ) (deep : 13≤h) (digits : 2≤p) (admitted : c%9=1) :
    ∃ a<3^(h+1+p), a%27=19 ∧ ∀ L : ℕ, ∃ M : ℕ, ∀ B : ℕ, M<B → B ≡ a [MOD 3^(h+1+p)] →
      ∃ C : ℕ, L<C ∧ C<B ∧ C ≡ c [MOD 3^p] ∧ Child h B C := by
  have cp : (3^(h+1+p)).Coprime (A h) := (by decide : Nat.Coprime 3 2).pow _ _
  obtain ⟨a,size,test⟩:=linear_class (p:=3^(h+1+p)) (a:=A h) (b:=0) (t:=Q h*c+K h) (by positivity) cp
  have equation {B : ℕ} (rem : B ≡ a [MOD 3^(h+1+p)]) :
      A h*B ≡ Q h*c+K h [MOD 3^(h+1+p)] := by simpa only [zero_add] using (test B).mpr rem
  refine ⟨a,size,sector (by omega) (single digits admitted (equation (Nat.ModEq.refl a))),fun L=>?_⟩
  refine ⟨Q h*L+K h,fun B large rem=>?_⟩
  have big : Q h*L+K h<A h*B := large.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  have sum : A h*B-K h+K h=A h*B := Nat.sub_add_cancel (by omega)
  have fine := equation rem
  rw [pow_add (3:ℕ) (h+1) p] at fine
  have trimmed : A h*B-K h ≡ Q h*c [MOD Q h*3^p] := Nat.ModEq.add_right_cancel' (K h) (by rw [sum];exact fine)
  obtain ⟨C,z⟩:=Nat.modEq_zero_iff_dvd.mp ((trimmed.of_dvd (dvd_mul_right (Q h) (3^p))).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (Q h) c)))
  have Cphase : C ≡ c [MOD 3^p] := Nat.ModEq.mul_left_cancel' (by positivity : Q h≠0) (z ▸ trimmed)
  have C9 : C%9=1 := (Cphase.of_dvd (pow_dvd_pow 3 digits)).trans (show c ≡ 1 [MOD 9] from admitted)
  have cleared : Q h*C+K h=A h*B := by rw [←z,sum]
  have e:=of_balance deep C9 cleared
  rw [←cleared] at big
  exact ⟨C,Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right big),e.smaller,Cphase,e⟩

/-- The complementary height-h crossed letter. -/
def letter (h : ℕ) (deep : 13≤h) : Letter where
  clock := h+9
  crossed := true
  edge := Child h
  endpoints := fun e => ⟨e.lower,e.upper_arm⟩
  lift := by
    intro p c digits admitted
    obtain ⟨a,_,rem,build⟩:=lift_class h p c deep digits admitted
    exact ⟨h+1+p,a,by omega,by omega,build⟩

theorem source {h B C : ℕ} (deep : 13≤h) (edge : (letter h deep).edge B C) : B%27=19 := by
  change Child h B C at edge
  have admitted : C%9=1 := by have := edge.profile;omega
  have raw : A h*B ≡ Q h*C+K h [MOD 3^(h+1+2)] := by
    change 2^(h+9)*B ≡ 3^(h+1)*C+(5*3^h+89*2^h) [MOD 3^(h+1+2)]
    rw [←edge.balance]
  exact sector (by omega) (single (p:=2) (by decide) admitted raw)

theorem source_grade {h B C : ℕ} (deep : 13≤h) (edge : (letter h deep).edge B C) :
    OriginalSignedWallExitIteration.grade B=2 := grade_of_sector (source deep edge)

#print axioms lift_class
#print axioms letter
end CollatzConjecture.OriginalGradeTwoNineteenLetter
