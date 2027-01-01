import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.Row314TenTritUnitDescent

open Function

/-- A strictly smaller positive ternary unit in the same ordinary orbit component. -/
def SmallerUnit (n : ℕ) : Prop :=
  ∃ w : ℕ, 0 < w ∧ w < n ∧ w % 3 ≠ 0 ∧
    ∃ i j : ℕ, shortcutStep^[i] n = shortcutStep^[j] w

private theorem even_step (r : ℕ) : shortcutStep (2*r) = r := by
  rw [shortcutStep, ite_eq_left (show Even (2*r) from ⟨r, by omega⟩)]
  omega

private theorem one_odd (r : ℕ) (pos : 0 < r) : shortcutStep (2*r-1) = 3*r-1 := by
  have h : ¬Even (2*r-1) := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_right h]
  omega

private theorem odd_run (k n : ℕ) (hn : 0 < n) :
    shortcutStep^[k] (2^k*n-1) = 3^k*n-1 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have positive : 0<2^k*n := Nat.mul_pos (Nat.pow_pos (by decide)) hn
    rw [iterate_succ_apply, pow_succ, show 2^k*2*n=2*(2^k*n) by ring,
      one_odd _ positive, show 3*(2^k*n)=2^k*(3*n) by ring,
      ih _ (by omega), pow_succ]
    rw [Nat.mul_assoc]

private theorem factor (n : ℕ) (hn : 0 < n) : ∃ k u : ℕ, n=2^k*u ∧ u%2=1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases odd : n%2=1
    · exact ⟨0,n,by simp,odd⟩
    obtain ⟨k,u,eq,hu⟩ := ih (n/2) (by omega) (by omega)
    refine ⟨k+1,u,?_,hu⟩
    calc n = 2*(n/2) := by omega
         _ = 2^(k+1)*u := by rw [eq,pow_succ]; ring

private theorem block {h a z p : ℕ}
    (cert : shortcutStep^[h] a = z ∧ shortcutSlope h a = p) (s j : ℕ) :
    shortcutStep^[h] (a+(2^h*s)*j) = z+(p*s)*j := by
  rw [Nat.mul_assoc,shortcutIterate_add_pow,cert.1,cert.2,Nat.mul_assoc]

private theorem phase_one (v : ℕ) :
    shortcutStep^[4] (3+16*v) = shortcutStep^[2] (2+12*v) := by
  have x : shortcutStep^[4] (3+16*v)=2+9*v :=
    block (h:=4) (p:=9) (by decide +kernel) 1 v
  have y : shortcutStep^[2] (2+12*v)=2+9*v :=
    block (h:=2) (p:=3) (by decide +kernel) 3 v
  exact x.trans y.symm

private theorem phase_three (v : ℕ) :
    shortcutStep^[4] (11+16*v) = shortcutStep^[4] (35+48*v) := by
  have x : shortcutStep^[4] (11+16*v)=20+27*v :=
    block (h:=4) (p:=27) (by decide +kernel) 1 v
  have y : shortcutStep^[4] (35+48*v)=20+27*v :=
    block (h:=4) (p:=9) (by decide +kernel) 3 v
  exact x.trans y.symm

/-- Either a unit descent is already available or the twin 3n+2 meets n synchronously. -/
theorem descent_or_twin (n : ℕ) (large : 1<n) (unit : n%3≠0) :
    SmallerUnit n ∨ ∃ h : ℕ, shortcutStep^[h] n = shortcutStep^[h] (3*n+2) := by
  by_cases even : n%2=0
  · left
    refine ⟨n/2,by omega,by omega,by omega,1,0,?_⟩
    simpa only [iterate_one,iterate_zero_apply] using
      (show shortcutStep n=n/2 by
        conv_lhs => rw [show n=2*(n/2) by omega, even_step])
  by_cases small : n%4=1
  · left
    let v := n/4
    have form : n=1+4*v := by dsimp [v]; omega
    have hit : shortcutStep^[2] (1+4*v)=1+3*v :=
      block (h:=2) (p:=3) (by decide +kernel) 1 v
    exact ⟨1+3*v,by omega,by omega,by omega,2,0,form ▸ hit⟩
  let a := n/4+1
  have pa : 0<a := by dsimp [a]; omega
  have na : n=4*a-1 := by dsimp [a]; omega
  obtain ⟨k,u,eq,hu⟩ := factor a pa
  have pu : 0<u := by omega
  let z := 3^k*u
  have zz : z%2=1 := by simp [z,Nat.mul_mod,Nat.pow_mod,hu]
  have pref (d : ℕ) (dp : 0<d) :
      shortcutStep^[k] (d*a-1)=d*z-1 := by
    rw [eq,show d*(2^k*u)=2^k*(d*u) by ring, odd_run _ _ (Nat.mul_pos dp pu)]
    dsimp [z]; rw [show 3^k*(d*u)=d*(3^k*u) by ring]
  by_cases one : z%4=1
  · left
    refine ⟨3*a-1,by omega,by omega,by omega,4+k,2+k,?_⟩
    rw [na,iterate_add_apply,iterate_add_apply,pref 4 (by decide),pref 3 (by decide)]
    simpa only [show 4*z-1=3+16*(z/4) by omega,show 3*z-1=2+12*(z/4) by omega] using
      phase_one (z/4)
  · right
    have upper : 3*n+2=12*a-1 := by omega
    refine ⟨4+k,?_⟩
    rw [upper,na,iterate_add_apply,iterate_add_apply,pref 4 (by decide),pref 12 (by decide)]
    rw [show 4*z-1=11+16*(z/4) by omega,show 12*z-1=35+48*(z/4) by omega]
    exact phase_three (z/4)

private theorem use_donor (n w : ℕ) (large : 1<n) (unit : n%3≠0)
    (positive : 0<w) (smaller : w<n) (wu : w%3≠0)
    (hit : shortcutStep^[14] w=3*n+2) : SmallerUnit n := by
  rcases descent_or_twin n large unit with done | ⟨h,twin⟩
  · exact done
  · refine ⟨w,positive,smaller,wu,h,h+14,?_⟩
    rw [iterate_add_apply,hit]; exact twin

theorem word922 (j : ℕ) :
    shortcutStep^[14] (767+49152*j) = 3*(922+59049*j)+2 := by
  calc _ = 2768+177147*j := block (h:=14) (p:=59049) (by decide +kernel) 3 j
       _ = _ := by omega

theorem word40288 (j : ℕ) :
    shortcutStep^[14] (33535+49152*j) = 3*(40288+59049*j)+2 := by
  calc _ = 120866+177147*j := block (h:=14) (p:=59049) (by decide +kernel) 3 j
       _ = _ := by omega

theorem descent922 (j : ℕ) : SmallerUnit (922+59049*j) :=
  use_donor _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (word922 j)

theorem descent40288 (j : ℕ) : SmallerUnit (40288+59049*j) :=
  use_donor _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (word40288 j)

theorem ten_trits (n : ℕ) (res : n%59049=922 ∨ n%59049=40288) : SmallerUnit n := by
  rcases res with ha|ha
  · convert descent922 (n/59049) using 1
    omega
  · convert descent40288 (n/59049) using 1
    omega

/-- On the physical 37-step buyer chart this unit reaches the proposed minimum itself. -/
theorem direct38 (j : ℕ) :
    shortcutStep^[38] (4466143898395+7421703487488*j) = 4588840787917+3^27*j := by
  have h0 : shortcutStep^[13] (4466143898395+7421703487488*j) = 32192545294972+53496602689536*j :=
    block (h:=13) (p:=59049) (by decide +kernel) 905969664 j
  have h1 : shortcutStep^[13] (32192545294972+53496602689536*j) = 25783116416057+42845606719488*j :=
    block (h:=13) (p:=6561) (by decide +kernel) 6530347008 j
  have h2 : shortcutStep^[12] (25783116416057+42845606719488*j) = 4588840787917+7625597484987*j :=
    block (h:=12) (p:=729) (by decide +kernel) 10460353203 j
  rw [show (38:ℕ)=12+(13+13) by decide,iterate_add_apply,
    iterate_add_apply shortcutStep 13 13, h0,h1,h2]
  rfl

theorem physical_descent (j : ℕ) : SmallerUnit (4588840787917+3^27*j) := by
  refine ⟨4466143898395+7421703487488*j,by omega,?_,by omega,0,38,?_⟩
  · norm_num1
    omega
  · exact (direct38 j).symm

theorem not_component_minimum (n : ℕ)
    (res : n%59049=922 ∨ n%59049=40288) :
    ¬ (∀ w : ℕ, 0<w → w%3≠0 →
         (∃ i j : ℕ, shortcutStep^[i] n=shortcutStep^[j] w) → n≤w) := by
  obtain ⟨w,hp,small,unit,meet⟩ := ten_trits n res
  intro minimal
  exact (Nat.not_le_of_lt small) (minimal w hp unit meet)

#print axioms descent_or_twin
#print axioms ten_trits
#print axioms not_component_minimum
#print axioms direct38
#print axioms physical_descent
end CollatzConjecture.Row314TenTritUnitDescent
