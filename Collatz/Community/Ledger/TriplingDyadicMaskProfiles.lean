import Collatz.Community.Ledger.TriplingAffinePriceBank

namespace CollatzConjecture.TriplingDyadicMaskProfiles
open Function TriplingAffineRoute TriplingAffinePriceBank
open private label decode lowerRow lower_data from Collatz.Community.Ledger.TriplingDyadicRankHighClocks

theorem of152budget {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (oracle : Prices maskRule V)
    {B : ℕ} (pos : 0<B) (big : 152*B≤V B)
    (below : TriplingAgreementBelowWith V P B) : P B ↔ P (9*B-1) := by
  have low := initial_interval hp oracle below pos (show 38*B<V B by omega)
  have high := initial_interval hp oracle below (show 0<4*B-1 by omega)
    (show 38*(4*B-1)<V B by omega)
  have odd1 : ¬Even (4*B-1) := by rw [Nat.not_even_iff_odd,Nat.odd_iff];omega
  have odd2 : ¬Even (6*B-1) := by rw [Nat.not_even_iff_odd,Nat.odd_iff];omega
  have s1 : shortcutStep (4*B-1)=6*B-1 := by rw [shortcutStep,ite_eq_right odd1];omega
  have s2 : shortcutStep (6*B-1)=9*B-1 := by rw [shortcutStep,ite_eq_right odd2];omega
  have a := hp (4*B-1)
  have b := hp (6*B-1)
  rw [s1] at a
  rw [s2] at b
  exact low.trans (high.symm.trans (a.trans b))

theorem mask_agreement {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {B : ℕ} (pos : 0<B) (selected : mask B)
    (below : TriplingAgreementBelowWith (rank base) P B) : P B ↔ P (9*B-1) :=
  of152budget hp (prices hb) pos (by simp [rank,selected]) below

/-- Every physical clock at depth at least eight, in depth seven's third phase,
and in depth zero's second phase. -/
theorem profile_agreement {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {d D g u v : ℕ} (hg : 2≤g) (shape : 3^D*u=1+2^g*v)
    (profile : 8≤d ∨ (d=7 ∧ D=10) ∨ (d=0 ∧ D=2))
    (below : TriplingAgreementBelowWith (rank base) P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have pos : 0<u := by by_contra! h;simp [Nat.eq_zero_of_le_zero h] at shape;omega
  apply mask_agreement hp hb (by positivity) _ below
  rcases profile with hi|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · apply Or.inl
    exact Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow 2 hi).trans (dvd_mul_right _ _))
  all_goals rw [show g=2+(g-2) by omega,pow_add,show (2:ℕ)^2=4 by decide,Nat.mul_assoc] at shape
  · apply Or.inr (Or.inl ?_)
    change 128*u%512=128
    change 59049*u=1+4*(2^(g-2)*v) at shape
    omega
  · apply Or.inr (Or.inr ?_)
    simp only [pow_zero,one_mul]
    change 9*u=1+4*(2^(g-2)*v) at shape
    omega

open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval

private theorem quarter_depth_seven {P : ℕ → Prop} {V : ℕ → ℕ} {u g v : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (clock : 10 ≤ g)
    (form : 3^9*u = 1+2^g*v) (room : 4*(2^7*u) ≤ V (2^7*u))
    (pay : ∀ n, 0<n → 38*n < V (2^7*u) → (P n ↔ P 1)) :
    P (2^7*u) ↔ P (9*(2^7*u)-1) := by
  have hu : 0<u := by
    by_contra! z
    simp [show u=0 by omega] at form
    omega
  have hv : 0<v := by
    by_contra! z
    simp [show v=0 by omega] at form
  have room' : 512*u ≤ V (2^7*u) := by norm_num at room ⊢; omega
  have lo := pay u hu (by omega)
  have hi : P v ↔ P 1 := by
    by_cases ten : g=10
    · subst g
      norm_num at form
      let t := v/3
      have vform : v=3*t+2 := by dsimp [t]; omega
      have next : shortcutStep (2*t+1)=v := by
        have odd : ¬Even (2*t+1) := by rw [Nat.not_even_iff_odd,Nat.odd_iff]; omega
        rw [shortcutStep,ite_eq_right odd]
        omega
      have pd := pay (2*t+1) (by omega) (by omega)
      exact ((hp (2*t+1)).trans (by rw [next])).symm.trans pd
    · have mult : 2048*v ≤ 2^g*v := Nat.mul_le_mul_right v
        (Nat.pow_le_pow_right (by decide : 0<2) (show 11≤g by omega))
      have form' : 19683*u=1+2^g*v := form
      exact pay v hv (by omega)
  exact (labels hp (shortcutFork_halvings 7 u)).trans
    (lo.trans (hi.symm.trans (triplingUpperHalving_upperLabel hp hu (by omega : 2≤g)
      (by decide : 9=7+2 ∨ 9=7+3) form).symm))


/-- The complementary phase at depth seven closes for every clock from ten onward. -/
theorem depth_seven_phase_two {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {g u v : ℕ} (hg : 10≤g) (shape : 3^9*u=1+2^g*v)
    (below : TriplingAgreementBelowWith (rank base) P (2^7*u)) :
    P (2^7*u) ↔ P (9*(2^7*u)-1) := by
  let B := 2^7*u
  have residue : B%512=384 := by
    rw [show g=2+(g-2) by omega,pow_add,Nat.mul_assoc] at shape
    change 19683*u=1+4*(2^(g-2)*v) at shape
    change 128*u%512=384
    omega
  have room : 4*B≤rank base B := by
    rw [rank]
    split
    · exact (Nat.mul_le_mul_right B (by decide : 4≤152)).trans (le_max_right ..)
    · rw [ite_eq_left (Or.inr residue)]
      exact le_max_right ..
  exact quarter_depth_seven hp hg shape room (fun _ pos fee => initial_interval hp (prices hb) below pos fee)
private theorem shallow_regular {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (oracle : Prices maskRule V)
    {d D g u v : ℕ} (hg : 22≤g) (hd : d≤8) (hod : Odd v)
    (adm : (2^d*u)%9=1) (nontriv : d≠0 ∨ D=3)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v)
    (rank : 2^d*u≤V (2^d*u)) (below : TriplingAgreementBelowWith V P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  let j : Fin 2 := ⟨D-(d+2),by omega⟩
  have dj : d+2+j.val=D := by dsimp [j];omega
  let w := lowerRow d (2+j.val)
  have f := lower_data ⟨d,by omega⟩ j (by dsimp only;omega)
  dsimp only at f
  rw [dj] at f
  obtain ⟨small,p9,p2,_,price⟩ := f
  have ready := high_words ⟨d,by omega⟩ j (by dsimp only;omega)
  dsimp only at ready
  have bin : Nat.ModEq (2^22) (3^D*u) (3^D*w.1) := by
    change (3^D*u)%2^22=(3^D*w.1)%2^22
    rw [shape,show g=22+(g-22) by omega,pow_add,Nat.mul_assoc,Nat.add_mul_mod_self_left,p2]
    decide
  have ter : Nat.ModEq 9 (2^d*u) (2^d*w.1) := adm.trans p9.symm
  have both := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime (2^22) 9)).mp
    ⟨bin.cancel_left_of_coprime (((by decide : Nat.Coprime 2 3).pow_left _).pow_right _),
      ter.cancel_left_of_coprime ((by decide : Nat.Coprime 9 2).pow_right _)⟩
  change u%(2^22*9)=w.1%(2^22*9) at both
  have residue : u%(2^22*9)=w.1 := both.trans (Nat.mod_eq_of_lt small)
  let k := u/(2^22*9)
  have eqn : u=w.1+(2^22*9)*k := (Nat.mod_add_div u _).symm.trans
    (congrArg (fun z => z+(2^22*9)*k) residue)
  have hu : 0<u := by by_contra! z;simp [show u=0 by omega] at shape;omega
  have lo : P u ↔ P 1 := by
    have budget : 2^d*(w.1+(2^22*9)*k)≤V (2^d*u) := by rw [←eqn];exact rank
    obtain ⟨y,hy,py,path⟩ := exit_sound hp oracle ready k budget below
    rw [←eqn] at path py
    exact path.trans (initial_interval hp oracle below hy (by omega))
  have scaled : 3^D*(2^d*u)=2^d+2^(d+g)*v := by
    rw [pow_add,show 3^D*(2^d*u)=2^d*(3^D*u) by ring,shape];ring
  have pp := Nat.mul_le_mul_right v
    (price.trans (Nat.pow_le_pow_right (by decide) (show d+22≤d+g by omega)))
  have high : 869*v<2^d*u := by
    apply (Nat.mul_lt_mul_left (by positivity : 0<(3:ℕ)^D)).mp
    rw [scaled,show 3^D*(869*v)=(869*3^D)*v by ring]
    have positive : 0<(2:ℕ)^d := by positivity
    omega
  have up := initial_interval hp oracle below hod.pos (show 38*v<V (2^d*u) by omega)
  have start := label hp d (2^d*u)
  rw [shortcutFork_halvings] at start
  exact start.trans (lo.trans (up.symm.trans
    (triplingUpperHalving_upperLabel hp hu (by omega) phase shape).symm))

/-- The original high-clock bank remains valid at the rank used by the
depth-seven and depth-eight exits. -/
theorem high_clocks {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {d D g u v : ℕ} (hg : 22≤g) (hod : Odd v) (adm : (2^d*u)%9=1)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v)
    (below : TriplingAgreementBelowWith (rank base) P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  by_cases hi : 8≤d
  · exact profile_agreement hp hb (by omega) shape (Or.inl hi) below
  by_cases reg : d≠0 ∨ D=3
  · apply shallow_regular hp (prices hb) hg (by omega) hod adm reg phase shape _ below
    exact (extendedTriplingWeight_ge _).trans ((hb.1 _).trans (bounds hb _).1)
  exact profile_agreement hp hb (by omega) shape (Or.inr (Or.inr (by omega))) below

#print axioms of152budget
#print axioms mask_agreement
#print axioms profile_agreement
#print axioms depth_seven_phase_two
#print axioms high_clocks
end CollatzConjecture.TriplingDyadicMaskProfiles
