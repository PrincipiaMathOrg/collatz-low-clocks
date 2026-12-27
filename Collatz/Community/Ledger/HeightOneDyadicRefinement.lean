import Collatz.Community.Ledger.Row314CrossedWordProgressions

namespace CollatzConjecture.HeightOneDyadicRefinement
open private meet from Collatz.Community.Ledger.Row314CrossedWordProgressions

private theorem odd_slope (s c : ℕ) : shortcutSlope s c % 2 = 1 := by
  induction s generalizing c with
  | zero => rfl
  | succ s ih =>
    rw [shortcutSlope]
    split <;> simp [Nat.mul_mod,ih]

private theorem bounded (s c : ℕ) : shortcutStep^[s] c ≤ 2^s*c := by
  induction s generalizing c with
  | zero => simp
  | succ s ih =>
    have step_le : shortcutStep c≤2*c := by unfold shortcutStep; split <;> omega
    rw [Function.iterate_succ_apply,pow_succ,Nat.mul_assoc]
    exact (ih _).trans (Nat.mul_le_mul_left _ step_le)

private theorem positive (n z : ℕ) (p : 0<z) : 0<shortcutStep^[n] z := by
  induction n generalizing z with
  | zero => exact p
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    unfold shortcutStep
    split <;> rename_i hp <;> simp only [Nat.even_iff] at hp <;> omega

private theorem halve (n y : ℕ) : shortcutStep^[n] (2^n*y)=y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply,pow_succ]
    have half (a : ℕ) : shortcutStep (2*a)=a := by simp [shortcutStep]
    simpa only [show 2^n*2*y=2*(2^n*y) by ring,half] using ih

private theorem choose_zero (a d n : ℕ) (odd : d%2=1) :
    ∃ r<2^n, ∀ j, 2^n ∣ a+d*(r+2^n*j) := by
  obtain ⟨h,z,hz⟩ := meet a 0 d n odd
  have eqn : a+d*h=2^n*z := by simpa using hz
  have at0 : (a+d*(h%2^n))%2^n=0 := calc
    _ = (a+d*h)%2^n := by simp [Nat.add_mod,Nat.mul_mod]
    _ = _ := by rw [eqn]; simp
  obtain ⟨v,hv⟩ := Nat.dvd_of_mod_eq_zero at0
  refine ⟨h%2^n,Nat.mod_lt _ (by positivity),?_⟩
  intro j
  refine ⟨v+d*j,?_⟩
  calc
    _ = (a+d*(h%2^n))+2^n*(d*j) := by ring
    _ = _ := by rw [hv]; ring

/-- Extend any given binary prefix to price one port on the whole resulting class. -/
theorem one_port (c d s k : ℕ) (odd : d%2=1) :
    ∃ r<2^(s+k), ∀ u, let z := c+2^s*d*(r+2^(s+k)*u)
      2^k*shortcutStep^[s+(s+k)] z ≤ z := by
  let m := shortcutSlope s c*d
  have modm : m%2=1 := by simp [m,Nat.mul_mod,odd_slope,odd]
  obtain ⟨r,hr,dvd⟩ := choose_zero (shortcutStep^[s] c) m (s+k) modm
  refine ⟨r,hr,?_⟩
  intro u
  let j := r+2^(s+k)*u
  let z := c+2^s*d*j
  change 2^k*shortcutStep^[s+(s+k)] z ≤ z
  obtain ⟨y,hy⟩ := dvd u
  have after : shortcutStep^[s] z=2^(s+k)*y := calc
    _ = shortcutStep^[s] c+shortcutSlope s c*(d*j) := by
      dsimp [z]; rw [Nat.mul_assoc,shortcutIterate_add_pow]
    _ = _ := by simpa only [m,j,Nat.mul_assoc] using hy
  have cap := bounded s z
  rw [after,pow_add,Nat.mul_assoc] at cap
  have entire : shortcutStep^[s+(s+k)] z=y := by
    rw [Nat.add_comm s (s+k),Function.iterate_add_apply,after,halve]
  rw [entire]
  exact Nat.le_of_mul_le_mul_left cap (by positivity)

structure Bought (k B : ℕ) : Prop where
  lower : ∃ n, 0<shortcutStep^[n] B ∧ 2^k*shortcutStep^[n] B≤B
  upper : ∃ n, 0<shortcutStep^[n] (9*B-1) ∧ 2^k*shortcutStep^[n] (9*B-1)≤B

/-- Purchases with the two original forward clocks retained. -/
structure BoughtAt (k lowerClock upperClock B : ℕ) : Prop where
  lower : 0<shortcutStep^[lowerClock] B ∧ 2^k*shortcutStep^[lowerClock] B≤B
  upper : 0<shortcutStep^[upperClock] (9*B-1) ∧ 2^k*shortcutStep^[upperClock] (9*B-1)≤B

/-- In every original arithmetic progression there is an explicit-depth binary refinement
    where both ordinary paths reach positive inputs inside the specified wallet. -/
theorem both_ports_at (c d s k : ℕ) (pc : 0<c) (odd : d%2=1) :
    ∃ r<2^((s+k)+(s+(s+k)+(k+4))), ∀ u,
      BoughtAt k (s+(s+k)) ((s+(s+k))+(s+(s+k)+(k+4))) (c+2^s*d*(r+2^((s+k)+(s+(s+k)+(k+4)))*u)) := by
  let h := s+k
  let e := s+h
  let f := e+(k+4)
  obtain ⟨a,ha,lower⟩ := one_port c d s k odd
  let b := c + 2^s*d*a
  have pb : 0<b := by dsimp [b]; omega
  have upperodd : (9*d)%2=1 := by simp [Nat.mul_mod,odd]
  obtain ⟨v,hv,upper⟩ := one_port (9*b-1) (9*d) e (k+4) upperodd
  change ∃ r<2^(h+f), ∀ u, BoughtAt k (s+h) (e+f) (c+2^s*d*(r+2^(h+f)*u))
  refine ⟨a+2^h*v,?_,?_⟩
  · calc
      _ < 2^h+2^h*v := Nat.add_lt_add_right ha _
      _ = 2^h*(v+1) := by ring
      _ ≤ 2^h*2^f := Nat.mul_le_mul_left _ hv
      _ = 2^(h+f) := (pow_add 2 h f).symm
  intro u
  let j := v+2^f*u
  let B := c+2^s*d*((a+2^h*v)+2^(h+f)*u)
  change BoughtAt k (s+h) (e+f) B
  have first : B=c+2^s*d*(a+2^h*j) := by dsimp [B,j]; rw [pow_add]; ring
  have grouped : B=b+2^e*d*j := by rw [first]; dsimp [b,e]; rw [pow_add]; ring
  have second : 9*B-1=(9*b-1)+2^e*(9*d)*j := by
    rw [grouped,Nat.mul_add]
    have eqn : 9*(2^e*d*j)=2^e*(9*d)*j := by ring
    omega
  have pos : 0<B := by rw [grouped]; omega
  have lo := lower j
  change 2^k*shortcutStep^[s+h] (c+2^s*d*(a+2^h*j))≤_ at lo
  rw [← first] at lo
  have hi := upper u
  change 2^(k+4)*shortcutStep^[e+f] ((9*b-1)+2^e*(9*d)*j) ≤ _ at hi
  rw [← second,pow_add 2 k 4] at hi
  refine ⟨⟨positive _ _ pos,lo⟩,⟨positive _ _ (by omega),?_⟩⟩
  have rearrange (z : ℕ) : 2^k*2^4*z=16*(2^k*z) := by ring
  rw [rearrange] at hi
  omega

/-- In every original arithmetic progression there is an explicit-depth binary refinement
    where both ordinary paths reach positive inputs inside the specified wallet. -/
theorem both_ports (c d s k : ℕ) (pc : 0<c) (odd : d%2=1) :
    ∃ r<2^((s+k)+(s+(s+k)+(k+4))), ∀ u,
      Bought k (c+2^s*d*(r+2^((s+k)+(s+(s+k)+(k+4)))*u)) := by
  obtain ⟨r,hr,hit⟩ := both_ports_at c d s k pc odd
  exact ⟨r,hr,fun u => ⟨⟨_,(hit u).lower⟩,⟨_,(hit u).upper⟩⟩⟩

#print axioms one_port
#print axioms both_ports_at
#print axioms both_ports
end CollatzConjecture.HeightOneDyadicRefinement
