import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rotation within an odd class modulo eight

Each successive squaring of a multiplier congruent to nine modulo
sixteen increases the exact two-adic valuation of its difference from
one by one. This gives a bounded exponent in each compatible residue
class and the exact period of the exponents. The public statements
specialize to the grade multiplier `3^162`.
-/

namespace CollatzConjecture.TowerGradeRotation

private theorem factor {g : ℕ} (initial : g%16=9) (d : ℕ) :
    ∃ q : ℕ, Odd q ∧ g^(2^d)=1+8*2^d*q := by
  induction d with
  | zero =>
    refine ⟨2*(g/16)+1,⟨g/16,rfl⟩,?_⟩
    simp only [pow_zero,pow_one,Nat.mul_one]
    omega
  | succ d ih =>
    obtain ⟨q,odd,eq⟩ := ih
    have other : Odd (1+4*2^d*q) := ⟨2*2^d*q,by ring⟩
    refine ⟨q*(1+4*2^d*q),odd.mul other,?_⟩
    rw [pow_succ (2:ℕ) d,pow_mul,pow_two,eq]
    ring

private theorem cycle {g : ℕ} (initial : g%16=9) (d : ℕ) :
    g^(2^d) ≡ 1 [MOD 8*2^d] := by
  obtain ⟨q,_,eq⟩ := factor initial d
  rw [eq,Nat.add_comm]
  exact Nat.ModEq.modulus_mul_add

private theorem shift {g x : ℕ} (initial : g%16=9) (odd : Odd x) (d : ℕ) :
    x*g^(2^d) ≡ x+8*2^d [MOD 16*2^d] := by
  obtain ⟨q,oq,eq⟩ := factor initial d
  obtain ⟨j,f⟩ := odd.mul oq
  have add : x*g^(2^d)=(16*2^d)*j+(x+8*2^d) := calc
    x*g^(2^d)=x+(8*2^d)*(x*q) := by rw [eq];ring
    _ = _ := by rw [f];ring
  rw [add]
  exact Nat.ModEq.modulus_mul_add

private theorem lift_digit {x r M : ℕ} (h : x ≡ r [MOD M]) :
    x ≡ r [MOD 2*M] ∨ x+M ≡ r [MOD 2*M] := by
  obtain ⟨z,hz⟩ := h.dvd
  have cases : z=2*(z/2) ∨ z=2*(z/2)+1 := by omega
  rcases cases with even|odd
  · left
    refine Nat.modEq_iff_dvd.mpr ⟨z/2,?_⟩
    push_cast
    calc (r:ℤ)-x = M*z := hz
         _ = _ := by rw [congrArg ((M:ℤ)*·) even];ring
  · right
    refine Nat.modEq_iff_dvd.mpr ⟨z/2,?_⟩
    push_cast
    calc (r:ℤ)-(x+M) = (r-x)-M := by ring
         _ = M*z-M := by rw [hz]
         _ = _ := by rw [congrArg ((M:ℤ)*·) odd];ring

private theorem next_modulus (d : ℕ) : 8*2^(d+1)=16*2^d := by
  rw [pow_succ];ring

private theorem visit {g A r : ℕ} (initial : g%16=9) (odd : Odd A) (phase : r%8=A%8) (d : ℕ) :
    ∃ t<2^d, A*g^t ≡ r [MOD 8*2^d] := by
  induction d with
  | zero =>
    exact ⟨0,by decide,by simpa only [pow_zero,Nat.mul_one] using
      (show A ≡ r [MOD 8] from phase.symm)⟩
  | succ d ih =>
    obtain ⟨t,small,hit⟩ := ih
    have options := lift_digit hit
    rw [show 2*(8*2^d)=16*2^d by ring] at options
    rw [next_modulus,pow_succ]
    rcases options with low|high
    · exact ⟨t,by omega,low⟩
    · have go : Odd g := Nat.odd_iff.mpr (by omega)
      refine ⟨t+2^d,by omega,?_⟩
      rw [pow_add,←Nat.mul_assoc]
      exact (shift initial (odd.mul go.pow) d).trans high

private theorem returns {g : ℕ} (initial : g%16=9) (d t : ℕ) :
    g^t ≡ 1 [MOD 8*2^d] ↔ 2^d ∣ t := by
  constructor
  · intro hit
    by_contra miss
    have nonzero : t≠0 := by rintro rfl;exact miss (dvd_zero _)
    obtain ⟨h,q,odd,form⟩ := Nat.exists_eq_two_pow_mul_odd nonzero
    have shallow : h<d := by
      by_contra! later
      exact miss (form ▸ (pow_dvd_pow 2 later).trans (dvd_mul_right _ _))
    obtain ⟨j,qf⟩ := odd
    have address : t=2^(h+1)*j+2^h := by rw [form,qf,pow_succ];ring
    have full := cycle initial (h+1)
    rw [next_modulus] at full
    have halfway : g^t ≡ g^(2^h) [MOD 16*2^h] := by
      rw [address,pow_add,pow_mul]
      simpa only [one_pow,one_mul] using (full.pow j).mul_right (g^(2^h))
    have small : g^t ≡ 1 [MOD 16*2^h] := hit.of_dvd (by
      rw [← next_modulus]
      exact Nat.mul_dvd_mul_left _ (pow_dvd_pow 2 shallow))
    have turn : g^(2^h) ≡ 1+8*2^h [MOD 16*2^h] := by
      simpa only [one_mul] using shift initial (by decide : Odd (1:ℕ)) h
    have collision := turn.symm.trans (halfway.symm.trans small)
    change (1+8*2^h)%(16*2^h)=1%(16*2^h) at collision
    have hp : 0<(2:ℕ)^h := by positivity
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at collision
    omega
  · rintro ⟨a,form⟩
    rw [form,pow_mul]
    simpa only [one_pow] using (cycle initial d).pow a

private theorem exponents_le {g A : ℕ} (initial : g%16=9) (odd : Odd A) (d : ℕ)
    {i j : ℕ} (ij : i≤j) :
    A*g^i ≡ A*g^j [MOD 8*2^d] ↔ i ≡ j [MOD 2^d] := by
  let x := A*g^i
  have gx : Odd x := odd.mul (Nat.odd_iff.mpr (by omega : g%2=1)).pow
  have gcd : Nat.Coprime 2 x := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro divides
    have even := Nat.mod_eq_zero_of_dvd divides
    have rem := Nat.odd_iff.mp gx
    omega)
  have cp : Nat.Coprime (8*2^d) x := by
    rw [show 8*2^d=2^(d+3) by ring]
    exact gcd.pow_left _
  have right : A*g^j=x*g^(j-i) := by
    dsimp only [x]
    rw [Nat.mul_assoc,←pow_add,Nat.add_sub_of_le ij]
  rw [Nat.modEq_iff_dvd' ij,←returns initial,right]
  constructor
  · intro h
    have e : x*1 ≡ x*g^(j-i) [MOD 8*2^d] := by simpa only [Nat.mul_one] using h
    exact (Nat.ModEq.cancel_left_of_coprime cp e).symm
  · intro h
    simpa only [Nat.mul_one] using h.symm.mul_left x

private theorem modulus {E : ℕ} (deep : 3≤E) : 8*2^(E-3)=2^E := by
  calc 8*2^(E-3)=2^(3+(E-3)) := by rw [pow_add];rfl
       _ = 2^E := by congr 1; omega

private theorem initial : (3^162:ℕ)%16=9 := by decide +kernel

/-- The first complete period visits every target in the starting
residue class modulo eight. -/
theorem bounded {A r E : ℕ} (odd : Odd A) (phase : r%8=A%8) (deep : 3≤E) :
    ∃ t<2^(E-3), A*(3^162)^t ≡ r [MOD 2^E] := by
  have v := visit initial odd phase (E-3)
  rwa [modulus deep] at v

/-- The exponent period is exactly 2^(E−3), including period one for E≤3. -/
theorem period {A : ℕ} (odd : Odd A) (E i j : ℕ) :
    A*(3^162)^i ≡ A*(3^162)^j [MOD 2^E] ↔ i ≡ j [MOD 2^(E-3)] := by
  by_cases deep : 3≤E
  · rw [←modulus deep]
    rcases le_total i j with ij|ji
    · exact exponents_le initial odd _ ij
    · exact Nat.ModEq.comm.trans ((exponents_le initial odd _ ji).trans Nat.ModEq.comm)
  · have shallow : E-3=0 := by omega
    have all (t : ℕ) : (3^162)^t ≡ 1 [MOD (8:ℕ)] := (returns initial 0 t).mpr (by simp)
    have same := (((all i).mul_left A).trans ((all j).mul_left A).symm).of_dvd
      (show 2^E ∣ (2:ℕ)^3 from pow_dvd_pow 2 (by omega))
    rw [shallow,pow_zero]
    exact ⟨fun _ => by change i%1=j%1;omega,fun _ => same⟩

/-- Arbitrarily large exponents realize the requested dyadic address. -/
theorem cofinal {A r : ℕ} (odd : Odd A) (phase : r%8=A%8) (E D : ℕ) :
    ∃ m>D, A*(3^162)^m ≡ r [MOD 2^E] := by
  obtain ⟨t,_,hit⟩ := visit initial odd phase E
  let L := (2:ℕ)^(E-3)
  have lp : 0<L := by dsimp [L];positivity
  have high := Nat.le_mul_of_pos_left (D+1) lp
  have e : L*(D+1)+t ≡ t [MOD L] := Nat.ModEq.modulus_mul_add
  exact ⟨L*(D+1)+t,by omega,
    ((period odd E _ _).mpr e).trans (hit.of_dvd (dvd_mul_left _ 8))⟩

/-- The exponents visiting a prescribed compatible target form one
complete arithmetic progression. -/
theorem exact_class {A r : ℕ} (odd : Odd A) (phase : r%8=A%8) (E : ℕ) :
    ∃ a : Fin (2^(E-3)), ∀ m,
      A*(3^162)^m ≡ r [MOD 2^E] ↔ m ≡ a.val [MOD 2^(E-3)] := by
  obtain ⟨q,_,hit⟩ := cofinal odd phase E 0
  let L := (2:ℕ)^(E-3)
  have residue : q ≡ q%L [MOD L] := (Nat.mod_modEq q L).symm
  refine ⟨⟨q%L,Nat.mod_lt _ (by dsimp [L];positivity)⟩,?_⟩
  intro m
  constructor
  · intro h
    exact ((period odd E m q).mp (h.trans hit.symm)).trans residue
  · intro h
    exact ((period odd E m q).mpr (h.trans residue.symm)).trans hit

#print axioms bounded
#print axioms period
#print axioms cofinal
#print axioms exact_class

end CollatzConjecture.TowerGradeRotation
