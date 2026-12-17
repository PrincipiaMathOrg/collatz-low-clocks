import Collatz.Community.Ledger.FirstForkClock

/- Compare the exact ten-step family with all lengths of the one-run
   inverse test at the same target. -/
namespace CollatzConjecture.FirstForkClock
set_option autoImplicit false
set_option maxHeartbeats 900000

/-- A path O^a E^b from a smaller natural start m=2^a v-1
    must satisfy these equations. -/
def Single (n x : ℕ) : Prop :=
  ∃ a b v : ℕ, 3^a*v=2^b*x+1 ∧ 2^a*v ≤ n

private theorem ord81 : orderOf (2 : ZMod 81) = 54 := by
  apply orderOf_eq_of_pow_and_pow_div_prime
  · decide
  intro p hp hd
  rw [show 54=2*3^3 by norm_num,hp.dvd_mul] at hd
  have h : p=2 ∨ p=3 := by
    rcases hd with h|h
    · exact Or.inl ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)
    · exact Or.inr ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp
        (hp.dvd_of_dvd_pow h) |>.resolve_left hp.ne_one)
  rcases h with rfl|rfl <;> decide

private theorem pinpoint {b t : ℕ} (hb : b < 54)
    (hd : 81 ∣ 2^b*(410+2187*t)+1) : b=4 := by
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h
  rw [show (2187 : ZMod 81)=0 by decide,zero_mul,add_zero,show (410 : ZMod 81)=5 by decide] at h
  have e : (2:ZMod 81)^b=16 := by
    calc
      _ = (2:ZMod 81)^b*(5*65) := by rw [show (5:ZMod 81)*65=1 by decide,mul_one]
      _ = (-1:ZMod 81)*65 := by rw [←mul_assoc,eq_neg_of_add_eq_zero_left h]
      _ = _ := by decide
  have d : orderOf (2:ZMod 81) ∣ b+50 := by
    rw [orderOf_dvd_iff_pow_eq_one,pow_add,e]
    decide
  rw [ord81] at d
  omega

private theorem cost {n x a b v : ℕ} (hn : 0 < n) (hx : 3*n ≤ 2*x)
    (he : 3^a*v=2^b*x+1) (hm : 2^a*v ≤ n) :
    (3:ℚ)*2^b < 2*(3/2)^a := by
  have hn' : (0:ℚ) < n := by exact_mod_cast hn
  have hx' : 3*(n:ℚ) ≤ 2*x := by exact_mod_cast hx
  have he' : (3:ℚ)^a*v=2^b*x+1 := by exact_mod_cast he
  have hm' : (2:ℚ)^a*v ≤ n := by exact_mod_cast hm
  apply lt_of_mul_lt_mul_right _ hn'.le
  have hc : (3:ℚ)^a*v ≤ (3/2)^a*n := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hm' (by positivity : (0:ℚ) ≤ (3/2)^a))
    rw [←mul_assoc,←mul_pow,show (3:ℚ)/2*2=3 by norm_num]
  have hb : (0:ℚ)<2^b := by positivity
  linarith only [hc,he',mul_le_mul_of_nonneg_left hx' hb.le,hb]

private theorem bound_b {n x a b v : ℕ} (hn : 0 < n) (hx : 3*n ≤ 2*x)
    (hu : n < 2^71) (he : 3^a*v=2^b*x+1) (hm : 2^a*v ≤ n) : b < 54 := by
  have hv : 0 < v := by
    by_contra! h
    rw [show v=0 by omega,mul_zero] at he
    omega
  have ha : a < 71 := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    ((Nat.le_mul_of_pos_right _ hv).trans_lt (hm.trans_lt hu))
  have hc := cost hn hx he hm
  by_contra! h
  have h1 := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) h
  have h2 := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 3/2) ha.le
  linarith only [hc,h1,h2]

/-- Exactly one of the three ternary refinements admits a cheaper single
    odd run followed by halvings, with unrestricted run lengths. -/
theorem single_iff {t : ℕ} (hu : 273+1458*t < 2^71) :
    Single (273+1458*t) (410+2187*t) ↔ 3 ∣ t := by
  constructor
  · rintro ⟨a,b,v,he,hm⟩
    have hc := cost (by omega) (by omega) he hm
    have hb := bound_b (by omega) (by omega) hu he hm
    have ha4 : 4 ≤ a := by
      by_contra! h
      have h1 := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 3/2) (show a≤3 by omega)
      have hb2 : b < 2 := by
        by_contra! h2
        have h3 := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) h2
        linarith only [hc,h1,h3]
      rcases Nat.eq_zero_or_pos b with rfl|hb1
      · have ha2 : 2 ≤ a := by
          by_contra! hg
          have := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 3/2) (show a≤1 by omega)
          norm_num at hc
          linarith only [this,hc]
        have h9 : 9 ∣ 410+2187*t+1 := by
          simpa using (show 3^2 ∣ 2^0*(410+2187*t)+1 from
            dvd_trans (pow_dvd_pow 3 ha2) ⟨v,he.symm⟩)
        omega
      · rw [show b=1 by omega] at he hc
        have ha1 : 1 ≤ a := by
          by_contra! hg
          rw [show a=0 by omega] at hc
          norm_num at hc
        have h3 : 3 ∣ 2*(410+2187*t)+1 := by
          simpa using (show 3^1 ∣ 2^1*(410+2187*t)+1 from
            dvd_trans (pow_dvd_pow 3 ha1) ⟨v,he.symm⟩)
        omega
    have hd : 3^4 ∣ 2^b*(410+2187*t)+1 := dvd_trans (pow_dvd_pow 3 ha4) ⟨v,he.symm⟩
    have h4 := pinpoint hb hd
    subst b
    have ha8 : 8 ≤ a := by
      by_contra! h
      have h1 := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 3/2) (show a≤7 by omega)
      linarith only [hc,h1]
    have h8 : 3^8 ∣ 2^4*(410+2187*t)+1 := dvd_trans (pow_dvd_pow 3 ha8) ⟨v,he.symm⟩
    norm_num at h8
    omega
  · rintro ⟨u,rfl⟩
    exact ⟨8,4,1+16*u,by ring,by norm_num; omega⟩

/-- Four consecutive odd departures ending at x, starting at any p≥n.
    Below 2^71 every smaller one-run visitor to x already comes through p.
    This does not require a bound on x, p, or the visitor clock. -/
theorem four_odd {p x n a b v : ℕ} (hn : 0 < n) (hu : n < 2^71) (hp : n ≤ p)
    (hx : 16*(x+1)=81*(p+1))
    (he : 3^a*v=2^b*x+1) (hm : 2^a*v ≤ n) :
    b=0 ∧ ∃ c : ℕ, a=c+4 ∧ 3^c*(16*v)=p+1 ∧ 2^c*(16*v) ≤ n := by
  have hb := bound_b hn (by omega) hu he hm
  have ha : 4 ≤ a := by
    by_contra! h
    have h1 := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 3/2) (show a≤3 by omega)
    have hp2 : (1:ℚ) ≤ 2^b := one_le_pow₀ (by norm_num)
    have he' : (3:ℚ)^a*v=2^b*x+1 := by exact_mod_cast he
    have hm' : (2:ℚ)^a*v ≤ n := by exact_mod_cast hm
    have hx' : 5*(n:ℚ) ≤ x := by exact_mod_cast (show 5*n ≤ x by omega)
    have hc : (3:ℚ)^a*v ≤ (3/2)^a*n := by
      apply le_trans _ (mul_le_mul_of_nonneg_left hm' (by positivity : (0:ℚ) ≤ (3/2)^a))
      rw [←mul_assoc,←mul_pow,show (3:ℚ)/2*2=3 by norm_num]
    nlinarith only [hc,he',hx',mul_le_mul_of_nonneg_right hp2 (Nat.cast_nonneg (α:=ℚ) x),
      mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℚ) n),Nat.cast_nonneg (α:=ℚ) n]
  have hd : 81 ∣ 2^b*x+1 := dvd_trans (pow_dvd_pow 3 ha) ⟨v,he.symm⟩
  have hx1 : 81 ∣ x+1 := (show Nat.Coprime 81 16 by decide).dvd_of_dvd_mul_left ⟨p+1,hx⟩
  have hb1 : 2^b ≡ 1 [MOD 81] := by
    have h := (Nat.modEq_zero_iff_dvd.mpr hx1).mul_left (2^b)
    rw [mul_zero,mul_add,mul_one] at h
    exact (Nat.ModEq.refl _).add_left_cancel (h.trans (Nat.modEq_zero_iff_dvd.mpr hd).symm)
  have hz : orderOf (2:ZMod 81) ∣ b := by
    rw [orderOf_dvd_iff_pow_eq_one]
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hb1
  rw [ord81] at hz
  have he0 : b=0 := by omega
  subst b
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le ha
  rw [add_comm] at hc
  subst a
  rw [pow_add,show (3:ℕ)^4=81 by norm_num,pow_zero,one_mul] at he
  rw [pow_add,show (2:ℕ)^4=16 by norm_num,mul_assoc] at hm
  refine ⟨rfl,c,rfl,?_,hm⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 81 by decide)
  rw [← hx,← he]
  ring

#print axioms four_odd
#print axioms single_iff
end CollatzConjecture.FirstForkClock
