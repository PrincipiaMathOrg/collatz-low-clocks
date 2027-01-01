import Collatz.Community.Ledger.OriginalPairSparseInheritance

/-! # Cofinal joint sparse realization in each prescribed gap-two meeting class

After seven ordinary steps the shared source reaches n+2. Specifying
n+3=2^h w and w modulo 256 fixes exactly h+15 dyadic source bits. The
h odd steps after the seven-step start pay for the remaining eight bits.
The full-horizon progression theorem then supplies cofinal genuine parents
at each fixed h. -/

namespace CollatzConjecture.OriginalSparseGapMeetingRealization

open Function FullHorizonOccupancy OriginalPairSparseInheritance
open TriplingMersenneSupport (S)
open private two_order from Collatz.Community.Ledger.OriginalPairSparseInheritance

def gapBase (u : ℕ) := 662256308861+753145430616*u

theorem seventh (u : ℕ) : shortcutStep^[7] (Y u)=gapBase u+2 := by
  have run := shortcutIterate_add_pow 7 348842829359 (3099363912*u)
  have origin : 348842829359+2^7*(3099363912*u)=Y u := by unfold Y;omega
  have fixed : shortcutStep^[7] 348842829359=662256308863 ∧
      shortcutSlope 7 348842829359=243 := by decide +kernel
  rw [origin,fixed.1,fixed.2] at run
  unfold gapBase
  omega

private theorem seven_prefix (u i : ℕ) (hi : i≤7) : 2^i ≤ shortcutSlope i (Y u) := by
  have seed : Y u ≡ 348842829359 [MOD 2^7] := by
    change (348842829359+396718580736*u)%128=348842829359%128;omega
  have tab : ∀ i : Fin 8, 2^i.val ≤ shortcutSlope i.val 348842829359 := by decide +kernel
  rw [slope_eq_of_modEq (seed.of_dvd (pow_dvd_pow 2 hi))]
  exact tab ⟨i,by omega⟩

private theorem odd_slope {k x : ℕ} (odds : AllOddShortcutPrefix k x) :
    shortcutSlope k x=3^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have base := ih (fun j hj => odds j (by omega))
    have last := odds k (by omega)
    have one : shortcutSlope 1 (shortcutStep^[k] x)=3 := by simp [shortcutSlope,last]
    rw [shortcutSlope_add,base,one,pow_succ]

private theorem eight_halvings {h : ℕ} (long : 14≤h) : 2^(h+8)≤3^h := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le long
  rw [pow_add (2:ℕ) (14+a) 8,pow_add (2:ℕ) 14 a,pow_add (3:ℕ) 14 a]
  calc (2^14*2^a)*2^8 = (2^14*2^8)*2^a := by ring
       _ ≤ 3^14*3^a := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) a)

/-- Every forced prefix of the full source progression is noncontracting. -/
theorem forced_prefix {h r w : ℕ} (long : 14≤h) (start : gapBase r+3=2^h*w) :
    ∀ i≤h+15, 2^i ≤ shortcutSlope i (Y r) := by
  let y := shortcutStep^[7] (Y r)
  have div : 2^h∣y+1 := ⟨w,by dsimp only [y];rw [seventh];exact start⟩
  have slope (j : ℕ) (jh : j≤h) : shortcutSlope j y=3^j :=
    odd_slope (allOddShortcutPrefix_of_dvd_add_one ((pow_dvd_pow 2 jh).trans div))
  intro i hi
  by_cases first : i≤7
  · exact seven_prefix _ _ first
  by_cases middle : i≤7+h
  · let j:=i-7
    have cut : i=7+j := by dsimp only [j];omega
    rw [cut,pow_add,shortcutSlope_add]
    change 2^7*2^j≤ shortcutSlope 7 (Y r)*shortcutSlope j y
    rw [slope j (by dsimp only [j];omega)]
    exact Nat.mul_le_mul (seven_prefix r 7 le_rfl) (Nat.pow_le_pow_left (by decide) j)
  · have reserve : 2^(7+(h+8)) ≤ shortcutSlope (7+h) (Y r) := by
      rw [pow_add,shortcutSlope_add]
      change 2^7*2^(h+8)≤ shortcutSlope 7 (Y r)*shortcutSlope h y
      rw [slope h le_rfl]
      exact Nat.mul_le_mul (seven_prefix r 7 le_rfl) (eight_halvings long)
    have monotone : shortcutSlope (7+h) (Y r)≤ shortcutSlope i (Y r) := by
      let j:=i-(7+h)
      rw [show i=(7+h)+j by dsimp only [j];omega,shortcutSlope_add (7+h) j]
      exact Nat.le_mul_of_pos_right _ (shortcutSlope_pos _ _)
    exact (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : i≤7+(h+8))).trans (reserve.trans monotone)

private theorem order (h : ℕ) : (396718580736*2^(h+5)).factorization 2=h+15 := by
  rw [Nat.factorization_mul (by decide) (by positivity),Finsupp.add_apply,two_order,
    Nat.factorization_pow_self (by decide : Nat.Prime 2)]
  omega

/-- Each compatible address at each fixed h≥14 has arbitrarily large lifts
with both original sparse memberships and exactly the prescribed terminal phase. -/
theorem cofinal {h r w : ℕ} (long : 14≤h) (wp : 0<w)
    (start : gapBase r+3=2^h*w) (phase : (3^(h-2)*w)%256=147) (bound : ℕ) :
    ∃ u>bound, ∃ v, 0<v ∧ gapBase u+3=2^h*v ∧ (3^(h-2)*v)%256=147 ∧
      u ≡ r [MOD 2^(h+5)] ∧ S (B u) ∧ S (C u) := by
  let q := 396718580736*2^(h+5)
  have qp : 0<q := by dsimp only [q];positivity
  have pre : ∀ i≤q.factorization 2, 2^i ≤ shortcutSlope i (Y r) := by
    dsimp only [q];rw [order];exact forced_prefix long start
  obtain ⟨k,big,growth⟩ := exists_odd_tail_length ((Y r+2*q).log2+1) bound
  obtain ⟨t,lo,_,live⟩ := witness_window (Y r) q k qp pre growth
  let u := r+2^(h+5)*t
  let v := w+256*(94143178827*t)
  have coord : Y u=Y r+q*t := by dsimp only [u,Y,q];ring
  have both := both_of_live u (coord ▸ live)
  have tlarge : k<t := Nat.lt_two_pow_self.trans_le lo
  have tu : t≤u := by
    have lim := Nat.le_mul_of_pos_left t (by positivity : 0<(2:ℕ)^(h+5))
    dsimp only [u];omega
  have mass : gapBase u+3=2^h*v := calc
    gapBase u+3 = (gapBase r+3)+753145430616*(2^(h+5)*t) := by dsimp only [u,gapBase];ring
    _ = _ := by rw [start,pow_add];dsimp only [v];ring
  have color : v ≡ w [MOD 256] := by dsimp only [v];exact Nat.add_mul_mod_self_left _ _ _
  have color' := color.mul_left (3^(h-2))
  change (3^(h-2)*v)%256=(3^(h-2)*w)%256 at color'
  have residue : u ≡ r [MOD 2^(h+5)] := by dsimp only [u];exact Nat.add_mul_mod_self_left _ _ _
  exact ⟨u,by omega,v,by dsimp only [v];omega,mass,color'.trans phase,residue,both.1,both.2⟩

#print axioms cofinal
end CollatzConjecture.OriginalSparseGapMeetingRealization
