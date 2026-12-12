import Collatz.Community.Ledger.OriginalSignedWallSingleChild
import Collatz.Community.Ledger.MonksArithmetic

/-! # A two-cycle criterion for a single original child

At the signed fixed point −1 a lap adds one tick and one odd step.
At −17 a lap adds eleven ticks and seven odd steps. Once a proposed
child's two signed entrances are known, an integer equality determines
whether their affine coefficients can match the original two arms. -/
namespace CollatzConjecture.OriginalSignedWallMatching

open Function
local notation "T" => shortcutStep

/-- Times and actual odd counts on the proposed child arms going to −1 and −17. -/
structure Entrances where
  lowTime : ℕ
  lowOdd : ℕ
  highTime : ℕ
  highOdd : ℕ
  deriving DecidableEq

/-- How many additional laps are taken after arriving at the stated centers. -/
structure Laps where
  parentLow : ℕ
  childLow : ℕ
  parentHigh : ℕ
  childHigh : ℕ
  deriving DecidableEq

/-- Reversing the two child arms adds the factor nine to the arm at −1. -/
def side (reverse : Bool) : ℤ := if reverse then 2 else 0

def lowLaps (e : Entrances) (s : ℕ) (rev : Bool) : ℤ :=
  s+1-side rev-e.lowOdd

def binaryShift (e : Entrances) (s : ℕ) (rev : Bool) : ℤ :=
  e.lowTime-4+lowLaps e s rev

private def longTime (e : Entrances) (s : ℕ) (rev : Bool) : ℤ :=
  binaryShift e s rev-e.highTime+8

private def longOdds (e : Entrances) (s : ℕ) (rev : Bool) : ℤ :=
  s+4+side rev-e.highOdd

/-- This Bézout combination gives the signed number of eleven-step laps
whenever the coefficient test holds. -/
def highLaps (e : Entrances) (s : ℕ) (rev : Bool) : ℤ :=
  2*longTime e s rev-3*longOdds e s rev

def compatible (e : Entrances) (s : ℕ) (rev : Bool) : Prop :=
  7*longTime e s rev=11*longOdds e s rev

/-- The two binary exponents and the two ternary exponents agree after
padding. The initial parent offsets at −1 and −17 are (4,1) and (8,6);
the second odd exponent includes the original upper arm's factor nine. -/
def Matches (e : Entrances) (s : ℕ) (rev : Bool) (j : ℤ) (p : Laps) : Prop :=
  j=(e.lowTime:ℤ)+p.childLow-(4+p.parentLow) ∧
  (e.lowOdd:ℤ)+side rev+p.childLow=s+1+p.parentLow ∧
  j=(e.highTime:ℤ)+11*p.childHigh-(8+11*p.parentHigh) ∧
  (e.highOdd:ℤ)+(2-side rev)+7*p.childHigh=s+6+7*p.parentHigh

/-- For any particular four padding counts this is an exact biconditional. -/
theorem matching_iff {e : Entrances} {s : ℕ} {rev : Bool} {j : ℤ} {p : Laps} :
    Matches e s rev j p ↔ compatible e s rev ∧ j=binaryShift e s rev ∧
      (p.childLow:ℤ)-p.parentLow=lowLaps e s rev ∧
      (p.childHigh:ℤ)-p.parentHigh=highLaps e s rev := by
  unfold Matches compatible binaryShift lowLaps highLaps longTime longOdds
  unfold binaryShift lowLaps
  omega

/-- Equivalently one may use only the differences of the two even counts
and the high odd count. Divisibility by four follows from this equality. -/
theorem even_count_test (e : Entrances) (s : ℕ) (rev : Bool) :
    compatible e s rev ↔
      7*((e.lowTime:ℤ)-e.lowOdd-((e.highTime:ℤ)-e.highOdd)+1-2*side rev)=
        4*((s:ℤ)+4+side rev-e.highOdd) := by
  unfold compatible longTime longOdds binaryShift lowLaps;omega

/-- Compatibility determines the ternary denominator grade from the two
entrance words. The high-lap displacement is the even-count difference
divided by four, with the displayed correction for the chosen orientation. -/
theorem high_displacement {e : Entrances} {s : ℕ} {rev : Bool} (h : compatible e s rev) :
    4*highLaps e s rev=(e.lowTime:ℤ)-e.lowOdd-((e.highTime:ℤ)-e.highOdd)+1-2*side rev ∧
      7*highLaps e s rev=(s:ℤ)+4+side rev-e.highOdd := by
  unfold compatible at h
  unfold highLaps
  unfold longTime longOdds binaryShift lowLaps at h ⊢
  omega

theorem degree_unique {e : Entrances} {s t : ℕ} {rev : Bool}
    (one : compatible e s rev) (two : compatible e t rev) : s=t := by
  rw [even_count_test] at one two;omega

/-- The least padding, plus the freely chosen common number of additional
laps on each of the two independent center comparisons. -/
def padding (e : Entrances) (s : ℕ) (rev : Bool) (a b : ℕ) : Laps :=
  ⟨(-(lowLaps e s rev)).toNat+a, (lowLaps e s rev).toNat+a,
    (-(highLaps e s rev)).toNat+b, (highLaps e s rev).toNat+b⟩

private theorem diffs {u v : ℕ} {l : ℤ} : (v:ℤ)-u=l ↔
    ∃ k, u=(-l).toNat+k ∧ v=l.toNat+k := by
  constructor
  · intro h
    by_cases neg : l<0
    · exact ⟨v,by omega,by omega⟩
    · exact ⟨u,by omega,by omega⟩
  · rintro ⟨k,h,h'⟩
    omega

/-- The four nonnegative clock choices and the coefficient 2^j/3^s are
completely specified up to the two independent common lap counts. -/
theorem all_matches {e : Entrances} {s : ℕ} {rev : Bool} {j : ℤ} {p : Laps} :
    Matches e s rev j p ↔ compatible e s rev ∧ j=binaryShift e s rev ∧
      ∃ a b, p=padding e s rev a b := by
  rw [matching_iff]
  constructor
  · rintro ⟨ok,jj,lo,hi⟩
    obtain ⟨a,ap,ac⟩:=diffs.mp lo
    obtain ⟨b,bp,bc⟩:=diffs.mp hi
    exact ⟨ok,jj,a,b,by cases p;unfold padding;congr⟩
  · rintro ⟨ok,jj,a,b,rfl⟩
    exact ⟨ok,jj,diffs.mpr ⟨a,rfl,rfl⟩,diffs.mpr ⟨b,rfl,rfl⟩⟩

theorem feasible {e : Entrances} {s : ℕ} {rev : Bool} {j : ℤ} :
    (∃ p, Matches e s rev j p) ↔ compatible e s rev ∧ j=binaryShift e s rev := by
  constructor
  · rintro ⟨p,hit⟩;exact ⟨(all_matches.mp hit).1,(all_matches.mp hit).2.1⟩
  · rintro ⟨ok,jj⟩;exact ⟨padding e s rev 0 0,all_matches.mpr ⟨ok,jj,0,0,rfl⟩⟩

/-- Depths left on the two original arms and two proposed child arms
must suffice for every signed step actually used. -/
def Within (e : Entrances) (p : Laps) (d D : ℕ) : Prop :=
  4+p.parentLow≤d ∧ 8+11*p.parentHigh≤d ∧
    e.lowTime+p.childLow≤D ∧ e.highTime+11*p.childHigh≤D

theorem within_iff {e : Entrances} {s d D : ℕ} {rev : Bool} :
    (∃ p, Matches e s rev ((D:ℤ)-d) p ∧ Within e p d D) ↔
    compatible e s rev ∧ (D:ℤ)-d=binaryShift e s rev ∧
      Within e (padding e s rev 0 0) d D := by
  constructor
  · rintro ⟨p,mat,room⟩
    obtain ⟨ok,jj,a,b,rfl⟩:=all_matches.mp mat
    refine ⟨ok,jj,?_⟩
    unfold Within padding at room ⊢
    dsimp only at room ⊢
    omega
  · rintro ⟨ok,jj,room⟩
    exact ⟨_,all_matches.mpr ⟨ok,jj,0,0,rfl⟩,room⟩

/-- Ternary divisibility of the actual mass gives exactly the prescribed
residue of the integer child. This also handles the original profile 10
modulo 144 by taking m=144 and r=10. -/
theorem incidence_iff {Q p x r m : ℕ} (rp : r < m) (enough : p+Q*r≤x) :
    (∃ C, C%m=r ∧ Q*C+p=x) ↔ x ≡ p+Q*r [MOD Q*m] := by
  rw [Nat.ModEq.comm,Nat.modEq_iff_exists_eq_add enough]
  constructor
  · rintro ⟨C,res,eqn⟩
    have dec:=Nat.mod_add_div C m
    rw [res] at dec
    refine ⟨C/m,?_⟩
    calc x=Q*(r+m*(C/m))+p := by rw [dec,eqn]
         _ = p+Q*r+Q*m*(C/m) := by ring
  · rintro ⟨k,eqn⟩
    refine ⟨r+m*k,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt rp],?_⟩
    rw [eqn];ring

/-- On the pure-power parent progression, reduction modulo 3^6 is the only
obstruction to a further ternary congruence at any prescribed precision. -/
theorem exponent_refinement (A x n : ℕ) :
    (∀ bound : ℕ, ∃ m>bound, 2^(A+486*m) ≡ x [MOD 3^n]) ↔
      2^A ≡ x [MOD 3^(min n 6)] := by
  have fixed (m : ℕ) : 2^(A+486*m) ≡ 2^A [MOD 3^6] := by
    have b : 2^486 ≡ 1 [MOD 3^6] := by decide +kernel
    simpa only [one_pow,Nat.mul_one,←pow_mul,←pow_add] using (b.pow m).mul_left (2^A)
  constructor
  · intro h
    obtain ⟨m,_,hit⟩:=h 0
    exact ((fixed m).of_dvd (pow_dvd_pow _ (min_le_right ..))).symm.trans
      (hit.of_dvd (pow_dvd_pow _ (min_le_left ..)))
  · intro coarse bound
    by_cases short : n≤6
    · rw [min_eq_left short] at coarse
      exact ⟨bound+1,by omega,((fixed _).of_dvd (pow_dvd_pow _ short)).trans coarse⟩
    · rw [min_eq_right (by omega)] at coarse
      have unit : ¬3∣2^A := fun h=>(by decide : ¬3∣2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow h)
      have target : ¬3∣x := fun h=>unit ((coarse.dvd_iff (by decide : 3∣3^6)).mpr h)
      obtain ⟨e,far,phase⟩:=Monks.two_power_unit_multiple n (2^A) x (486*(bound+1)) unit target
      have same : 2^A*2^e ≡ 2^A*1 [MOD 3^6] := by
        rw [Nat.mul_comm (2^A),Nat.mul_one]
        exact (phase.of_dvd (pow_dvd_pow 3 (by omega : 6≤n))).trans coarse.symm
      have period : 2^e ≡ 1 [MOD 3^6] :=
        Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 2).pow 6 A) same
      let u : (ZMod (3^6))ˣ:=ZMod.unitOfCoprime 2 ((by decide : Nat.Coprime 2 3).pow_right 6)
      have power : u^e=1 := by
        apply Units.ext
        rw [←ZMod.natCast_eq_natCast_iff] at period
        simpa [u,ZMod.coe_unitOfCoprime] using period
      have order : orderOf u=486 := Monks.order_two_ternary 5
      obtain ⟨m,clock⟩ : 486∣e := order ▸ orderOf_dvd_of_pow_eq_one power
      exact ⟨m,by omega,by rw [pow_add,←clock,Nat.mul_comm];exact phase⟩

/-- The two earlier certified examples reproduce their exact offsets and
minimal clock displacements, including four parent laps in the second. -/
theorem charts :
    let x:Entrances:=⟨36,19,41,27⟩;let y:Entrances:=⟨41,22,90,58⟩
    compatible x 21 true ∧ binaryShift x 21 true=33 ∧ padding x 21 true 0 0=⟨0,1,0,0⟩ ∧
    compatible y 24 true ∧ binaryShift y 24 true=38 ∧ padding y 24 true 0 0=⟨0,1,4,0⟩ := by
  unfold compatible
  decide +kernel

open private val from Collatz.Community.Ledger.OriginalReturnClockBarrier

private theorem prime_coordinates {a b i j : ℕ} :
    (2^a*3^i=2^b*3^j) ↔ a=b ∧ i=j := by
  constructor
  · intro eqn
    have la:=val ((by decide : Odd (3:ℕ)).pow (n:=i)) (d:=a) rfl
    have lb:=val ((by decide : Odd (3:ℕ)).pow (n:=j)) (d:=b) eqn
    have ab:=la.symm.trans lb
    rw [←ab] at eqn
    have ij:=Nat.eq_of_mul_eq_mul_left (by positivity : 0<(2:ℕ)^a) eqn
    exact ⟨ab,le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1<(3:ℕ))).mp ij.le)
      ((Nat.pow_le_pow_iff_right (by decide : 1<(3:ℕ))).mp ij.ge)⟩
  · rintro ⟨rfl,rfl⟩;rfl

/-- Equality of the two literal cleared rational coefficients. The two
powers of two are the parent and child binary depths before their clocks. -/
def coefficients (e : Entrances) (s : ℕ) (rev : Bool) (d D : ℕ) (p : Laps) : Prop :=
  let a : ℕ:=if rev then 2 else 0
  let b : ℕ:=if rev then 0 else 2
  2^(D+(4+p.parentLow))*3^(e.lowOdd+a+p.childLow)=
     2^(d+(e.lowTime+p.childLow))*3^(s+1+p.parentLow) ∧
  2^(D+(8+11*p.parentHigh))*3^(e.highOdd+b+7*p.childHigh)=
     2^(d+(e.highTime+11*p.childHigh))*3^(s+6+7*p.parentHigh)

/-- Equality of numerical coefficients is equivalent to the four clock
and odd-count equations, because the primes two and three are independent. -/
theorem coefficients_iff {e : Entrances} {s d D : ℕ} {rev : Bool} {p : Laps} :
    coefficients e s rev d D p ↔ Matches e s rev ((D:ℤ)-d) p := by
  unfold coefficients Matches side
  cases rev <;> simp only [Bool.false_eq_true,ite_false,ite_true,prime_coordinates] <;> omega

#print axioms coefficients_iff
#print axioms all_matches
#print axioms within_iff
#print axioms incidence_iff
#print axioms exponent_refinement
end CollatzConjecture.OriginalSignedWallMatching
