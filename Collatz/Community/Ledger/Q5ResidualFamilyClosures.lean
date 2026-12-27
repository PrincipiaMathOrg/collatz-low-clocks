import Collatz.Community.Ledger.BalancedAlternatingDonors

/-!
# A two-run closure in the protected q = 5 modulo 18 sector

The transport consumes the actual all-odd-prefix and alternating-transport
APIs. The positive client and its protected lift quantify every natural
cofactor and meet the orbit of the original source from a smaller integer.
No finite trajectory certificate, convergence premise, or computational
base is used. The existing source-model remainder motivated this client;
membership in that entire remainder is not claimed by this module.
Classical inverse-word mathematics and original project authors retain
credit. No literature novelty claim.
-/

namespace CollatzConjecture.Q5TwoRunClosure
open Function ProtectedRunReturnAlgebra BalancedAlternatingDonors
set_option autoImplicit false
set_option maxHeartbeats 4000000

private theorem double_step (x : ℕ) : shortcutStep (2*x)=x := by
  have ht := two_mul_step (2*x)
  have he : Even (2*x) := by rw [Nat.even_iff]; omega
  rw [ite_eq_left he] at ht
  omega

/-- The sibling suffix E O E E meets the next point of the original source. -/
theorem sibling_next (n : ℕ) (hn : ¬Even n) :
    shortcutStep^[4] (8*n+2)=shortcutStep n := by
  have he₁ : Even (8*n+2) := by rw [Nat.even_iff]; omega
  have ho₂ : ¬Even (4*n+1) := by rw [Nat.even_iff]; omega
  have he₃ : Even (6*n+2) := by rw [Nat.even_iff]; omega
  have ht₁ : shortcutStep (8*n+2)=4*n+1 := by
    have ht := two_mul_step (8*n+2)
    rw [ite_eq_left he₁] at ht
    omega
  have ht₂ : shortcutStep (4*n+1)=6*n+2 := by
    have ht := two_mul_step (4*n+1)
    rw [ite_eq_right ho₂] at ht
    omega
  have ht₃ : shortcutStep (6*n+2)=3*n+1 := by
    have ht := two_mul_step (6*n+2)
    rw [ite_eq_left he₃] at ht
    omega
  have hnext : 3*n+1=2*shortcutStep n := by
    have ht := two_mul_step n
    rw [ite_eq_right hn] at ht
    omega
  have ht₄ : shortcutStep (3*n+1)=shortcutStep n := by
    rw [hnext]
    exact double_step (shortcutStep n)
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep (8*n+2))))=
    shortcutStep n
  rw [ht₁,ht₂,ht₃,ht₄]

/-- The whole word O^p E (OE)^s O^a E O E^2, with scalar balances. -/
theorem two_run_transport (p a s n u w z : ℕ)
    (hp : 0<p) (hz : 0<z) (hw : 0<w) (hn : ¬Even n)
    (hnw : 3^a*w=8*n+3)
    (hwu : 2^a*w=2+3^(s+1)*u)
    (hzu : 3^(p-1)*z=1+2*4^s*u) :
    shortcutStep^[p+2*s+a+5] (2^p*z-1)=shortcutStep n := by
  have hpow : (3:ℕ)^p=3*3^(p-1) := by
    calc
      _ = 3^((p-1)+1) := by congr 1; omega
      _ = _ := by rw [pow_succ]; ring
  have hbal : 3^p*z-1=2*(1+3*4^s*u) := by
    rw [hpow]
    have he : 3*3^(p-1)*z=2*(1+3*4^s*u)+1 := by
      nlinarith only [hzu]
    omega
  have hfirst := all_odd_prefix p z hz
  have hhalf :
      shortcutStep^[p+1] (2^p*z-1)=1+3*4^s*u := by
    rw [iterate_succ_apply',hfirst,hbal,double_step]
  have hy :
      shortcutStep^[2*s+(p+1)] (2^p*z-1)=2^a*w-1 := by
    rw [iterate_add_apply,hhalf,alternating_transport]
    omega
  have hrun : shortcutStep^[a] (2^a*w-1)=8*n+2 := by
    rw [all_odd_prefix a w hw,hnw]
    omega
  have htail : shortcutStep^[a+4] (2^a*w-1)=shortcutStep n := by
    rw [show a+4=4+a by omega,iterate_add_apply,hrun]
    exact sibling_next n hn
  rw [show p+2*s+a+5=(a+4)+(2*s+(p+1)) by omega,
    iterate_add_apply,hy,htail]

/-- A shortcut merger transfers to the project's actual ordinary dynamics. -/
theorem meetsSmaller_of_next_shortcut (n m k : ℕ)
    (hm : 0 < m) (hsmall : m < n)
    (hmerge : shortcutStep^[k] m=shortcutStep n) : MeetsSmaller n := by
  obtain ⟨i,hi⟩ := exists_collatzIterate_eq_shortcutIterate 1 n
  obtain ⟨j,hj⟩ := exists_collatzIterate_eq_shortcutIterate k m
  refine ⟨m,i,j,hm,hsmall,?_⟩
  change collatzStep^[i] n=shortcutStep n at hi
  exact hi.trans (hmerge.symm.trans hj.symm)

/-- An entire positive family using one alternating pair between odd runs. -/
theorem alternating_a2_s1 (t : ℕ) :
    0<19135+32768*t ∧ 19135+32768*t<22989+39366*t ∧
      shortcutStep^[15] (19135+32768*t)=shortcutStep (22989+39366*t) := by
  refine ⟨by omega,by omega,?_⟩
  have h := two_run_transport 6 2 1 (22989+39366*t)
    (9082+15552*t) (20435+34992*t) (299+512*t)
    (by omega) (by omega) (by omega)
    (by rw [Nat.even_iff]; omega)
    (by norm_num; ring) (by norm_num; ring) (by norm_num; ring)
  have hs : (2:ℕ)^6*(299+512*t)-1=19135+32768*t := by norm_num; omega
  simpa only [hs] using h

theorem alternating_a2_s1_meetsSmaller (t : ℕ) :
    MeetsSmaller (22989+39366*t) := by
  obtain ⟨hm,hs,ht⟩ := alternating_a2_s1 t
  exact meetsSmaller_of_next_shortcut (22989+39366*t) (19135+32768*t) 15
    hm hs ht

def protectedSource (q : ℕ) : ℕ := 2^49*q+3*2^46-1

/-- The exact protected-source lift, for every natural cofactor. -/
theorem protected_coordinate (k : ℕ) :
    protectedSource (13109+39366*k)=
      22989+39366*(2^49*k+187469441793235) := by
  have he : (2:ℕ)^49*(13109+39366*k)+3*2^46=
      22989+39366*(2^49*k+187469441793235)+1 := by norm_num; ring
  unfold protectedSource
  omega

theorem protected_family (k : ℕ) :
    ∃ m : ℕ, 0 < m ∧ m < protectedSource (13109+39366*k) ∧
      shortcutStep^[15] m=shortcutStep (protectedSource (13109+39366*k)) := by
  rw [protected_coordinate]
  exact ⟨19135+32768*(2^49*k+187469441793235),
    alternating_a2_s1 (2^49*k+187469441793235)⟩

/-- Actual original-height induction step for the whole protected progression. -/
theorem protected_meetsSmaller (k : ℕ) :
    MeetsSmaller (protectedSource (13109+39366*k)) := by
  rw [protected_coordinate]
  exact alternating_a2_s1_meetsSmaller (2^49*k+187469441793235)

theorem protected_sector (k : ℕ) : (13109+39366*k)%18=5 := by omega

#print axioms two_run_transport
#print axioms meetsSmaller_of_next_shortcut
#print axioms alternating_a2_s1
#print axioms alternating_a2_s1_meetsSmaller
#print axioms protected_coordinate
#print axioms protected_family
#print axioms protected_meetsSmaller
end CollatzConjecture.Q5TwoRunClosure


/-!
# A complementary protected-source progression

The whole natural-cofactor family is transported by the symbolic word
`O^6 E O E^3 O^5 E O E^2`. The two long odd blocks use the canonical
`all_odd_prefix` theorem; every remaining step is derived from its parity
and the canonical `two_mul_step` identity. No finite trajectory or residue
certificate, convergence premise, or supplied computational base is used.
Classical inverse-word mathematics and the original project authors retain
credit. This file makes no novelty or whole-sector closure claim.
-/

namespace CollatzConjecture.Q5ThreeRunClosure
open Function ProtectedRunReturnAlgebra BalancedAlternatingDonors
set_option autoImplicit false
set_option maxHeartbeats 4000000

private theorem double_step (x : ℕ) : shortcutStep (2*x)=x := by
  have ht := two_mul_step (2*x)
  have he : Even (2*x) := by rw [Nat.even_iff]; omega
  rw [ite_eq_left he] at ht
  omega

/-- The last E O E E block meets the next point of the original source. -/
theorem sibling_next (n : ℕ) (hn : ¬Even n) :
    shortcutStep^[4] (8*n+2)=shortcutStep n := by
  have he₁ : Even (8*n+2) := by rw [Nat.even_iff]; omega
  have ho₂ : ¬Even (4*n+1) := by rw [Nat.even_iff]; omega
  have he₃ : Even (6*n+2) := by rw [Nat.even_iff]; omega
  have ht₁ : shortcutStep (8*n+2)=4*n+1 := by
    have ht := two_mul_step (8*n+2)
    rw [ite_eq_left he₁] at ht
    omega
  have ht₂ : shortcutStep (4*n+1)=6*n+2 := by
    have ht := two_mul_step (4*n+1)
    rw [ite_eq_right ho₂] at ht
    omega
  have ht₃ : shortcutStep (6*n+2)=3*n+1 := by
    have ht := two_mul_step (6*n+2)
    rw [ite_eq_left he₃] at ht
    omega
  have hnext : 3*n+1=2*shortcutStep n := by
    have ht := two_mul_step n
    rw [ite_eq_right hn] at ht
    omega
  have ht₄ : shortcutStep (3*n+1)=shortcutStep n := by
    rw [hnext]
    exact double_step (shortcutStep n)
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep (8*n+2))))=
    shortcutStep n
  rw [ht₁,ht₂,ht₃,ht₄]

/-- The complementary middle block uses the separate divisible-by-three
center x, with 3x+1=4y. Its entire word is E O E E E. -/
theorem complementary_middle (x y : ℕ) (hxy : 3*x+1=4*y) :
    shortcutStep^[5] (8*x+2)=y := by
  have he : Even (8*x+2) := by rw [Nat.even_iff]; omega
  have ho : ¬Even (4*x+1) := by rw [Nat.even_iff]; omega
  have ht₁ : shortcutStep (8*x+2)=4*x+1 := by
    have ht := two_mul_step (8*x+2)
    rw [ite_eq_left he] at ht
    omega
  have ht₂ : shortcutStep (4*x+1)=6*x+2 := by
    have ht := two_mul_step (4*x+1)
    rw [ite_eq_right ho] at ht
    omega
  have htwo : shortcutStep^[2] (8*x+2)=6*x+2 := by
    change shortcutStep (shortcutStep (8*x+2))=6*x+2
    rw [ht₁,ht₂]
  have hcross : 6*x+2=8*y := by omega
  have hthree : shortcutStep^[3] (8*y)=y := by
    have h8 : 8*y=2*(2*(2*y)) := by ring
    change shortcutStep (shortcutStep (shortcutStep (8*y)))=y
    rw [h8,double_step,double_step,double_step]
  rw [show (5:ℕ)=3+2 by omega,iterate_add_apply,htwo,hcross,hthree]

/-- Symbolic transport of O^p E O E^3 O^k E O E^2.
All scalar balances are exact natural-number identities. -/
theorem complementary_transport (p k n u x z : ℕ)
    (hu : 0<u) (hz : 0<z) (hn : ¬Even n)
    (hsource : 3^k*u=8*n+3)
    (hlink : 3*x+1=4*(2^k*u-1))
    (hcenter : 3^p*z=8*x+3) :
    shortcutStep^[p+k+9] (2^p*z-1)=shortcutStep n := by
  have hfirst : shortcutStep^[p] (2^p*z-1)=8*x+2 := by
    rw [all_odd_prefix p z hz,hcenter]
    omega
  have hfront : shortcutStep^[p+5] (2^p*z-1)=2^k*u-1 := by
    rw [show p+5=5+p by omega,iterate_add_apply,hfirst]
    exact complementary_middle x (2^k*u-1) hlink
  have hrun : shortcutStep^[k] (2^k*u-1)=8*n+2 := by
    rw [all_odd_prefix k u hu,hsource]
    omega
  have htail : shortcutStep^[k+4] (2^k*u-1)=shortcutStep n := by
    rw [show k+4=4+k by omega,iterate_add_apply,hrun]
    exact sibling_next n hn
  rw [show p+k+9=(k+4)+(p+5) by omega,iterate_add_apply,hfront,htail]

def source (r : ℕ) : ℕ :=
  137144389908872298495+598349372392350941184*r

def visitor (r : ℕ) : ℕ :=
  135298476964597838015+590295810358705651712*r

def protectedQ (r : ℕ) : ℕ := 243617+1062882*r

def protectedSource (q : ℕ) : ℕ := 2^49*q+3*2^46-1

/-- The family is an exact protected-source progression, not a bounded set. -/
theorem protected_coordinate (r : ℕ) :
    protectedSource (protectedQ r)=source r := by
  have he : (2:ℕ)^49*protectedQ r+3*2^46=source r+1 := by
    unfold protectedQ source
    norm_num
    ring
  unfold protectedSource
  omega

theorem protected_sector (r : ℕ) : protectedQ r % 18=5 := by
  unfold protectedQ
  omega

/-- The positivity and strict decrease are compared with the original source. -/
theorem visitor_bounds (r : ℕ) : 0<visitor r ∧ visitor r<source r := by
  unfold visitor source
  constructor <;> omega

/-- The entire three-block progression has the symbolic merger at clock 20. -/
theorem visitor_merger (r : ℕ) :
    shortcutStep^[20] (visitor r)=shortcutStep (source r) := by
  have h := complementary_transport 6 5 (source r)
    (4515041643090446041+19698744770118549504*r)
    (192641776771859031081+840479776858391445504*r)
    (2114038702571841219+9223372036854775808*r)
    (by omega) (by omega)
    (by unfold source; rw [Nat.even_iff]; omega)
    (by unfold source; norm_num; ring)
    (by norm_num; omega)
    (by norm_num; ring)
  have hb : (2:ℕ)^6*(2114038702571841219+9223372036854775808*r)-1=
      visitor r := by
    unfold visitor
    norm_num
    omega
  simpa only [hb] using h

/-- The closed progression, quantified over every natural cofactor. -/
theorem family (r : ℕ) :
    0<135298476964597838015+590295810358705651712*r ∧
    135298476964597838015+590295810358705651712*r <
      137144389908872298495+598349372392350941184*r ∧
    shortcutStep^[20] (135298476964597838015+590295810358705651712*r)=
      shortcutStep (137144389908872298495+598349372392350941184*r) := by
  change 0<visitor r ∧ visitor r<source r ∧
    shortcutStep^[20] (visitor r)=shortcutStep (source r)
  exact ⟨(visitor_bounds r).1,(visitor_bounds r).2,visitor_merger r⟩

/-- Shortcut transport is converted on both arms to actual ordinary iterates. -/
theorem meetsSmaller_of_next_shortcut (n b k : ℕ)
    (hb : 0<b) (hsmall : b<n)
    (hmerge : shortcutStep^[k] b=shortcutStep n) : MeetsSmaller n := by
  obtain ⟨i,hi⟩ := exists_collatzIterate_eq_shortcutIterate 1 n
  obtain ⟨j,hj⟩ := exists_collatzIterate_eq_shortcutIterate k b
  refine ⟨b,i,j,hb,hsmall,?_⟩
  change collatzStep^[i] n=shortcutStep n at hi
  exact hi.trans (hmerge.symm.trans hj.symm)

/-- Every source in the whole progression has a strictly smaller ordinary
orbit meeting it. This uses the project's actual MeetsSmaller predicate. -/
theorem source_meetsSmaller (r : ℕ) : MeetsSmaller (source r) := by
  exact meetsSmaller_of_next_shortcut (source r) (visitor r) 20
    (visitor_bounds r).1 (visitor_bounds r).2 (visitor_merger r)

/-- The actual smaller-orbit conclusion in protected q coordinates. -/
theorem protected_meetsSmaller (r : ℕ) :
    MeetsSmaller (protectedSource (243617+1062882*r)) := by
  change MeetsSmaller (protectedSource (protectedQ r))
  rw [protected_coordinate]
  exact source_meetsSmaller r

#print axioms complementary_middle
#print axioms complementary_transport
#print axioms visitor_merger
#print axioms family
#print axioms source_meetsSmaller
#print axioms protected_meetsSmaller
end CollatzConjecture.Q5ThreeRunClosure
