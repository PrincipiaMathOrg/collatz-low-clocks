import Collatz.Community.Ledger.PreparedUpperExactContactCylinderNow
import Collatz.Community.Ledger.DirectCountSensitiveCarry

namespace CollatzConjecture.PreparedUpperNegativeCarryCodeNow
open Function
open PreparedPureUpperSharpNow (U)
open PureUpperMersenneEntry (b)
open PreparedMersenneClockSync (signedCarry)
open private capped_iff from Collatz.Community.Ledger.PreparedUpperExactContactCylinderNow
open private pow_mod_eight step_three from Collatz.Community.Ledger.PreparedPureUpperSharpNow
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

/-- Lower carry bound, attained by odd inputs at the earliest positions. -/
private theorem min_carry (n x : ℕ) :
    3^shortcutOddCount n x*(x+1) ≤ 2^n*shortcutStep^[n] x+2^shortcutOddCount n x := by
  induction n generalizing x with
  | zero => simp [shortcutOddCount]
  | succ n ih =>
    let y := shortcutStep x
    let o := shortcutOddCount n y
    have hi := ih y
    change 3^o*(y+1)≤2^n*shortcutStep^[n] y+2^o at hi
    rw [shortcutOddCount_succ_mod,iterate_succ_apply]
    change 3^(o+x%2)*(x+1)≤2^(n+1)*shortcutStep^[n] y+2^(o+x%2)
    by_cases he : x%2=0
    · have hxy : 2*y=x := two_mul_shortcutStep_of_mod_two_eq_zero he
      have hpow : (2:ℕ)^o≤3^o := Nat.pow_le_pow_left (by decide) _
      simp only [he,add_zero,pow_succ (2:ℕ) n]
      nlinarith only [hi,hpow,congrArg (fun k : ℕ => 3^o*k) hxy]
    · have h1 : x%2=1 := by omega
      have hxy : 2*y=3*x+1 := two_mul_shortcutStep_of_mod_two_eq_one h1
      rw [h1,pow_succ (3:ℕ) o,pow_succ (2:ℕ) n,pow_succ (2:ℕ) o]
      nlinarith only [hi,congrArg (fun k : ℕ => 3^o*k) hxy]

private theorem two_pow_bound (o : ℕ) : (2:ℕ)^(o+1)≤3^o+1 := by
  induction o with
  | zero => decide
  | succ o ih =>
    rw [pow_succ (2:ℕ) (o+1),pow_succ (3:ℕ) o]
    have hp : 0<(3:ℕ)^o := by positivity
    omega

/-- Every Mersenne input starts even, so its signed debt
(leading term minus scaled endpoint) is at most one. -/
theorem mersenne_debt (h K : ℕ) (hh : 1≤h) : signedCarry h 1 K≤1 := by
  cases K with
  | zero =>
    have hp : 1≤(3:ℕ)^h := by
      have hpos : 0<(3:ℕ)^h := by positivity
      omega
    have hsub : ((3^h-1:ℕ):ℤ)=(3:ℤ)^h-1 := by rw [Nat.cast_sub hp] <;> push_cast <;> rfl
    simp only [signedCarry,shortcutOddCount,add_zero,pow_zero,iterate_zero,id_eq,one_mul,hsub]
    omega
  | succ K =>
    let x := (3:ℕ)^h-1
    let y := shortcutStep x
    let o := shortcutOddCount K y
    have hp : 1≤(3:ℕ)^h := by
      have hpos : 0<(3:ℕ)^h := by positivity
      omega
    have hx : x+1=3^h := by dsimp [x];omega
    have he : x%2=0 := by
      have ho : (3:ℕ)^h%2=1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd (3:ℕ)))
      dsimp [x]
      omega
    have hxy : 2*y=x := two_mul_shortcutStep_of_mod_two_eq_zero he
    have hi := min_carry K y
    change 3^o*(y+1)≤2^K*shortcutStep^[K] y+2^o at hi
    have hb := two_pow_bound o
    rw [pow_succ] at hb
    have hnat : (3:ℕ)^(h+o)≤2^(K+1)*shortcutStep^[K] y+1 := by
      rw [pow_add (3:ℕ) h o,pow_succ (2:ℕ) K]
      nlinarith only [hi,hb,congrArg (fun k : ℕ => 3^o*k) hx,congrArg (fun k : ℕ => 3^o*k) hxy]
    have hint : (3:ℤ)^(h+o)≤2^(K+1)*(shortcutStep^[K] y:ℤ)+1 := by exact_mod_cast hnat
    unfold signedCarry
    change (3:ℤ)^(h+shortcutOddCount (K+1) x)-
      (2:ℤ)^(K+1)*(shortcutStep^[K+1] x:ℤ)≤1
    rw [shortcutOddCount_succ_mod,he,add_zero,iterate_succ_apply]
    change (3:ℤ)^(h+o)-(2:ℤ)^(K+1)*(shortcutStep^[K] y:ℤ)≤1
    linarith only [hint]

/-- Any positive signed debt greater than one excludes the entire
prepared Mersenne upper menu, not just the prescribed exponent. -/
theorem negative_carry_no_menu (t K h I J : ℕ) (ht : K≤t) (hh : 1≤h)
    (hI : I≤K) (hJ : J≤K) (hd : 1<signedCarry (b t) 17 K) :
    shortcutStep^[I] (U t)≠shortcutStep^[J] (3^h-1) := by
  intro hit
  have hc := (capped_iff t h K ht).mp ⟨I,J,hI,hJ,hit⟩
  have hs := (PreparedMersenneClockSync.pure_upper t h K K (by omega) hc).2.2.1
  change signedCarry (b t) 17 K=signedCarry h 1 K at hs
  rw [hs] at hd
  exact (not_lt_of_ge (mersenne_debt h K hh)) hd

/-- Each of the four 3-bit blocks having at least two odd inputs
preserves an affine debt margin of ten units. -/
private theorem block_margin (x : ℕ) (ho : 2 ≤ shortcutOddCount 3 x) :
    8*(shortcutStep^[3] x+10)≤3^shortcutOddCount 3 x*(x+10) := by
  have hle := shortcutOddCount_le 3 x
  have hc := DirectCountSensitiveCarry.carry 3 x
  have hcases : shortcutOddCount 3 x=2 ∨ shortcutOddCount 3 x=3 := by omega
  rcases hcases with h|h
  · rw [h] at hc ⊢
    norm_num at hc ⊢
    omega
  · rw [h] at hc ⊢
    norm_num at hc ⊢
    omega

private theorem upper_three_count (t : ℕ) : shortcutOddCount 3 (U t)=1 := by
  have hb : b t%2=1 := by unfold b;omega
  have hp : (3:ℕ)^(b t)%8=3 := pow_mod_eight (b t) hb
  have hlo : 19≤(3:ℕ)^(b t) := by
    have h := Nat.pow_le_pow_right (by decide : 1≤(3:ℕ)) (show 3≤b t by unfold b;omega)
    omega
  let k := ((3:ℕ)^(b t)-19)/8
  have hu : U t=8*k+2 := by unfold U;dsimp [k];omega
  rw [hu]
  have e1 : shortcutStep (8*k+2)=4*k+1 := by rw [shortcutStep_eq_ite_mod];split_ifs <;> omega
  have e2 : shortcutStep (4*k+1)=6*k+2 := by rw [shortcutStep_eq_ite_mod];split_ifs <;> omega
  have e3 : shortcutStep (6*k+2)=3*k+1 := by rw [shortcutStep_eq_ite_mod];split_ifs <;> omega
  change shortcutOddCount (2+1) (8*k+2)=1
  rw [shortcutOddCount_succ_mod,e1]
  change shortcutOddCount (1+1) (4*k+1)+(8*k+2)%2=1
  rw [shortcutOddCount_succ_mod,e2]
  change shortcutOddCount (0+1) (6*k+2)+(4*k+1)%2+(8*k+2)%2=1
  rw [shortcutOddCount_succ_mod,e3]
  simp only [shortcutOddCount] <;> omega

/-- Two odd warm ticks after the fixed EOE preparation imply
the ten-unit scaled debt margin at clock five. -/
private theorem warm_margin (t : ℕ) (hodd : shortcutOddCount 2 (shortcutStep^[3] (U t))=2) :
    2^5*(shortcutStep^[5] (U t)+10)≤3^(b t+shortcutOddCount 5 (U t)) := by
  let f := shortcutStep^[3] (U t)
  have hpre := (PreparedPureUpperSharpNow.upper_prefix t).2
  change (8:ℤ)*(f:ℤ)=3^(b t+1)-49 at hpre
  change shortcutOddCount 2 f=2 at hodd
  have h0 : f%2=1 := by
    have h := shortcutOddCount_le 1 (shortcutStep f)
    change shortcutOddCount (1+1) f=2 at hodd
    rw [shortcutOddCount_succ_mod] at hodd
    omega
  have h1 : shortcutStep f%2=1 := by
    have h := hodd
    change shortcutOddCount (1+1) f=2 at h
    rw [shortcutOddCount_succ_mod,h0] at h
    change shortcutOddCount (0+1) (shortcutStep f)+1=2 at h
    rw [shortcutOddCount_succ_mod] at h
    change shortcutOddCount 0 (shortcutStep (shortcutStep f)) + shortcutStep f % 2 + 1 = 2 at h
    simp only [shortcutOddCount,zero_add] at h
    omega
  have hstep0 := two_mul_shortcutStep_of_mod_two_eq_one h0
  have hstep1 := two_mul_shortcutStep_of_mod_two_eq_one h1
  have h2 : (4:ℕ)*shortcutStep^[2] f=9*f+5 := by
    change 4*shortcutStep (shortcutStep f)=9*f+5
    omega
  have h5 : shortcutOddCount 5 (U t)=3 := by
    rw [show 5=3+2 by decide,shortcutOddCount_iterate_add,upper_three_count]
    exact congrArg (1+·) hodd
  rw [h5,show 5=2+3 by decide,iterate_add_apply]
  change (32:ℕ)*(shortcutStep^[2] f+10)≤3^(b t+3)
  have h2z : (4:ℤ)*(shortcutStep^[2] f:ℤ)=9*(f:ℤ)+5 := by exact_mod_cast h2
  have hp : (3:ℤ)^(b t+3)=9*3^(b t+1) := by
    rw [show b t+3=(b t+1)+2 by omega,pow_add]
    ring
  have h : (32:ℤ)*((shortcutStep^[2] f:ℤ)+10)≤3^(b t+3) := by
    rw [hp]
    linarith
  exact_mod_cast h

/-- Explicit positive-entropy adverse code from n-37028eeceb:
EOE then two odds, followed by arbitrary three-tick blocks with >=2 odds. -/
theorem block_code_margin (t n : ℕ)
    (hw : shortcutOddCount 2 (shortcutStep^[3] (U t))=2)
    (hb : ∀ i<n, 2 ≤ shortcutOddCount 3 (shortcutStep^[5+3*i] (U t))) :
    2^(5+3*n)*(shortcutStep^[5+3*n] (U t)+10)≤
      3^(b t+shortcutOddCount (5+3*n) (U t)) := by
  induction n with
  | zero => simpa using warm_margin t hw
  | succ n ih =>
    let K := 5+3*n
    let x := shortcutStep^[K] (U t)
    let o := shortcutOddCount 3 x
    have hi := ih (fun i hi => hb i (by omega))
    change 2^K*(x+10)≤3^(b t+shortcutOddCount K (U t)) at hi
    have hj := block_margin x (hb n (by omega))
    change 8*(shortcutStep^[3] x+10)≤3^o*(x+10) at hj
    rw [show 5+3*(n+1)=K+3 by dsimp [K];omega,shortcutOddCount_iterate_add]
    have hiter : shortcutStep^[K+3] (U t)=shortcutStep^[3] x := by
      rw [show K+3=3+K by omega,iterate_add_apply]
    rw [hiter,pow_add (2:ℕ) K 3,show b t+ (shortcutOddCount K (U t)+shortcutOddCount 3 x)=
      (b t+shortcutOddCount K (U t))+o by dsimp [o];omega,pow_add (3:ℕ)]
    calc
      _ = 2^K*(8*(shortcutStep^[3] x+10)) := by norm_num <;> ring
      _ ≤ 2^K*(3^o*(x+10)) := Nat.mul_le_mul_left _ hj
      _ = (2^K*(x+10))*3^o := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hi

theorem block_code_no_menu (t n h I J : ℕ) (ht : 5+3*n≤t) (hh : 1≤h)
    (hI : I≤5+3*n) (hJ : J≤5+3*n)
    (hw : shortcutOddCount 2 (shortcutStep^[3] (U t))=2)
    (hb : ∀ i<n, 2 ≤ shortcutOddCount 3 (shortcutStep^[5+3*i] (U t))) :
    shortcutStep^[I] (U t)≠shortcutStep^[J] (3^h-1) := by
  let K := 5+3*n
  have hm := block_code_margin t n hw hb
  have hmz : (2:ℤ)^K*((shortcutStep^[K] (U t):ℤ)+10)≤
      3^(b t+shortcutOddCount K (U t)) := by exact_mod_cast hm
  have hp : (1:ℤ)≤2^K := by
    have hpos : (0:ℤ)<2^K := by positivity
    omega
  have hd : 1<signedCarry (b t) 17 K := by
    unfold signedCarry
    change 1<3^(b t+shortcutOddCount K (U t))-
      (2:ℤ)^K*(shortcutStep^[K] (U t):ℤ)
    nlinarith only [hmz,hp]
  exact negative_carry_no_menu t K h I J ht hh hI hJ hd

#print axioms mersenne_debt
#print axioms negative_carry_no_menu
#print axioms block_code_margin
#print axioms block_code_no_menu
end CollatzConjecture.PreparedUpperNegativeCarryCodeNow
