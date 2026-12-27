import Collatz.Community.Ledger.Ray40OrbitCheck

/- A necessary condition on the first edge out of a normalized buyer
   in a finite dyadic equality forest.  All clocks below are shortcut
   clocks, measured from the odd-slope labels. -/
namespace CollatzConjecture.Thin43FirstContact
open Function
open Ray40OrbitCheck (Cert translate glue)
set_option maxHeartbeats 5000000
set_option maxRecDepth 26000

/-- Choose the bits that keep the distinguished label even for D steps. -/
theorem evenBranch (a p D : ℕ) :
    ∃ r < 2^D, 2^D ∣ a + 3^p*r := by
  have odd : (3 : ℕ)^p % 2 = 1 := by
    induction p with
    | zero => decide
    | succ p ih => rw [pow_succ,Nat.mul_mod,ih] <;> decide
  induction D with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ D ih =>
    obtain ⟨r,hr,t,ht⟩ := ih
    rw [pow_succ]
    by_cases e : Even t
    · obtain ⟨v,hv⟩ := e
      refine ⟨r,by omega,v,?_⟩
      rw [ht,hv]
      ring
    · have ne : t%2 ≠ 0 := fun h => e (Nat.even_iff.mpr h)
      have ev : Even (t + 3^p) := by
        rw [Nat.even_iff,Nat.add_mod,odd]
        omega
      obtain ⟨v,hv⟩ := ev
      refine ⟨r + 2^D,by omega,v,?_⟩
      calc
        _ = (a + 3^p*r) + 2^D*3^p := by ring
        _ = 2^D*(t + 3^p) := by rw [ht,Nat.mul_add]
        _ = _ := by rw [hv]; ring

theorem evenPath (i x : ℕ) (hx : 2^i ∣ x) :
    2^i * shortcutStep^[i] x = x ∧ shortcutSlope i x = 1 := by
  induction i generalizing x with
  | zero => simp [shortcutSlope]
  | succ i ih =>
    obtain ⟨v,hv⟩ := hx
    rw [pow_succ',Nat.mul_assoc] at hv
    have ev : Even x := by rw [Nat.even_iff]; omega
    have step : shortcutStep x = 2^i*v := by
      rw [shortcutStep,ite_eq_left ev]
      omega
    obtain ⟨val,sl⟩ := ih (shortcutStep x) ⟨v,step⟩
    constructor
    · rw [iterate_succ_apply,pow_succ',Nat.mul_assoc,val,step]
      exact hv.symm
    · rw [shortcutSlope]
      simp only [ite_eq_left ev,sl,one_mul,mul_one]

private theorem lower (i x : ℕ) : x ≤ 2^i * shortcutStep^[i] x := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    have step : x ≤ 2 * shortcutStep x := by
      rw [shortcutStep]
      by_cases h : Even x
      · have := Nat.even_iff.mp h
        rw [ite_eq_left h]
        omega
      · rw [ite_eq_right h]
        omega
    rw [iterate_succ_apply,pow_succ',Nat.mul_assoc]
    exact step.trans (Nat.mul_le_mul_left 2 (ih _))

/-- A single branch works simultaneously against all higher exponents.
    On every lift u>a there is strict separation even pointwise, so
    equality of affine functions on any of its prefixes is impossible. -/
theorem separated (a p D : ℕ) :
    ∃ r < 2^D, 2^D ∣ a + 3^p*r ∧
      (∀ u : ℕ, shortcutStep^[D] (a + 3^p*(r + 2^D*u)) =
        shortcutStep^[D] (a + 3^p*r) + 3^p*u) ∧
      ∀ i ≤ D, ∀ u : ℕ, a < u → ∀ b q : ℕ, p < q →
        shortcutStep^[i] (a + 3^p*(r + 2^D*u)) <
        shortcutStep^[i] (b + 3^q*(r + 2^D*u)) := by
  obtain ⟨r,hr,div⟩ := evenBranch a p D
  refine ⟨r,hr,div,?_,?_⟩
  · intro u
    have sl := (evenPath D _ div).2
    rw [show a + 3^p*(r + 2^D*u) = a + 3^p*r + 2^D*(3^p*u) by ring,
      shortcutIterate_add_pow,sl,one_mul]
  · intro i hi u hu b q hq
    have hx : 2^i ∣ a + 3^p*(r + 2^D*u) := by
      apply dvd_trans (Nat.pow_dvd_pow 2 hi)
      rw [show a + 3^p*(r + 2^D*u) = a + 3^p*r + 2^D*(3^p*u) by ring]
      exact dvd_add div (dvd_mul_right _ _)
    have larger : 3^p + 1 ≤ 3^q := by
      have le := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ))
        (show p+1 ≤ q from hq)
      rw [pow_succ] at le
      have pos : 0 < (3 : ℕ)^p := by positivity
      omega
    have order : a + 3^p*(r + 2^D*u) < b + 3^q*(r + 2^D*u) := by
      have mul := Nat.mul_le_mul_right (r + 2^D*u) larger
      rw [Nat.add_mul,one_mul] at mul
      have ge := Nat.le_mul_of_pos_left u (by positivity : 0 < (2 : ℕ)^D)
      omega
    by_contra! bad
    have cmp := Nat.mul_le_mul_left (2^i) bad
    rw [(evenPath i _ hx).1] at cmp
    exact not_lt_of_ge ((lower i _).trans cmp) order

/-- This implication even allows pointwise choices from an infinite
    pool, provided all first contacts have the same finite depth cap. -/
theorem necessary {a p D : ℕ} {pool : ℕ → ℕ → Prop}
    (cover : ∀ z : ℕ, ∃ b q i : ℕ, pool b q ∧ i ≤ D ∧
      shortcutStep^[i] (a + 3^p*z) = shortcutStep^[i] (b + 3^q*z)) :
    ∃ b q : ℕ, pool b q ∧ q ≤ p := by
  obtain ⟨r,_,_,_,sep⟩ := separated a p D
  obtain ⟨b,q,i,ok,hi,eq⟩ := cover (r + 2^D*(a+1))
  refine ⟨b,q,ok,?_⟩
  by_contra! bad
  exact (sep i hi (a+1) (by omega) b q bad).ne eq

private theorem low : Cert 51 2940128977307986 9 368762471342 2541865828329 := by
  have t0 : Cert 14 2940128977307986 9 10596415770328337 531441 := ⟨by decide +kernel⟩
  have t1 : Cert 14 10596415770328337 531441 157161195812365 129140163 := ⟨by decide +kernel⟩
  have t2 : Cert 14 157161195812365 129140163 2330943028712 31381059609 := ⟨by decide +kernel⟩
  have t3 : Cert 9 2330943028712 31381059609 368762471342 2541865828329 := ⟨by decide +kernel⟩
  exact glue t0 (glue t1 (glue t2 t3))

private theorem high : Cert 51 26461160795771873 81 89609280535403 617673396283947 := by
  have t0 : Cert 14 26461160795771873 81 10596415770328325 531441 := ⟨by decide +kernel⟩
  have t1 : Cert 14 10596415770328325 531441 157161195812366 129140163 := ⟨by decide +kernel⟩
  have t2 : Cert 14 157161195812366 129140163 188806385325617 2541865828329 := ⟨by decide +kernel⟩
  have t3 : Cert 9 188806385325617 2541865828329 89609280535403 617673396283947 := ⟨by decide +kernel⟩
  exact glue t0 (glue t1 (glue t2 t3))

/-- These identities do not use Source or a price assumption. -/
def buyer (t : ℕ) := 2940128977307986+20266198323167232*t

theorem chart (t : ℕ) :
    buyer t = Row314CommonRank.parent (8*(1276097646401+2^43*t)) ∧
    shortcutStep^[51] (buyer t) = 368762471342+3^26*t ∧
    shortcutStep^[51] (9*buyer t-1) = 89609280535403+3^31*t := by
  refine ⟨by unfold buyer Row314CommonRank.parent; omega,?_,?_⟩
  · rw [show buyer t=2940128977307986+2^51*(9*t) by unfold buyer; omega]
    exact translate low t
  · rw [show 9*buyer t-1=26461160795771873+2^51*(81*t) by unfold buyer; omega]
    exact translate high t

/-- For each fixed refinement depth there are cofinally many parameters
    for which even the first normalized contact is unavailable. The
    tested collection includes the second buyer arm and every normalized
    endpoint in [36,44], regardless of its intercept. -/
theorem upper_window (D N : ℕ) :
    ∃ t : ℕ, N ≤ t ∧ ∀ i ≤ D,
      shortcutStep^[i] (shortcutStep^[51] (buyer t)) <
        shortcutStep^[i] (shortcutStep^[51] (9*buyer t-1)) ∧
      ∀ b q : ℕ, 36 ≤ q → q ≤ 44 →
        shortcutStep^[i] (shortcutStep^[51] (buyer t)) <
        shortcutStep^[i] (b+3^q*t) := by
  obtain ⟨r,_,_,_,sep⟩ := separated 368762471342 26 D
  let u := 368762471343+N
  let t := r+2^D*u
  have big : u ≤ 2^D*u := Nat.le_mul_of_pos_left _ (by positivity)
  have hN : N ≤ u := by unfold u; omega
  refine ⟨t,(hN.trans big).trans (Nat.le_add_left _ _),?_⟩
  intro i bound
  rw [(chart t).2.1,(chart t).2.2]
  have cmp := sep i bound u (by unfold u; omega)
  exact ⟨cmp 89609280535403 31 (by decide),fun b q h _ => cmp b q (by omega)⟩

#print axioms chart
#print axioms upper_window
#print axioms evenBranch
#print axioms separated
#print axioms necessary
end CollatzConjecture.Thin43FirstContact
