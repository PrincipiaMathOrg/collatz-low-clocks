import Collatz.Community.Ledger.TriplingLow0PredecessorRemainderOne
import Mathlib.Data.Nat.ModEq

/-! # An input-dependent contracting tail at the original binary caller

The existing OOH ladder grows for r blocks. On the explicit instances
b+1=8^r*v and 9^(r+1)*v=11+4^s*z, with r>=1, odd positive v and s>=r+3,
OO followed by s OH blocks gives the terminal 1+3^s*z. The total ordinary
clock is 3r+2+2s, with no upper bound on either parameter. A simultaneous
power induction pays the same caller's interval; only Earlier(b) and
Earlier(3b) are requested. All old return cases, d, cap and recovery stay
unchanged. This is an additional return family, not the complete Low
callback, a share bound, or either global Collatz step. The private CRT proof
establishes arbitrarily large physical callers at every positive depth.
-/

namespace CollatzConjecture.TriplingLow0ContractingTail
open Function
open private ooh_run physical_paths from Collatz.Community.Ledger.TriplingLow0PredecessorBoundedDepth

private theorem oh_run (s z : ℕ) :
    shortcutStep^[2*s] (1+4^s*z) = 1+3^s*z := by
  induction s generalizing z with
  | zero => simp
  | succ s ih =>
      have first := shortcutIterate_add_pow 2 1 (4^s*z)
      rw [show shortcutStep^[2] 1=1 by decide,
          show shortcutSlope 2 1=3 by decide] at first
      rw [show 2*(s+1)=2*s+2 by omega,Function.iterate_add_apply,
        show 1+4^(s+1)*z=1+2^2*(4^s*z) by ring,first,
        show 1+3*(4^s*z)=1+4^s*(3*z) by ring,ih]
      ring

private theorem oo_exit (c : ℕ) (hc : 3 ≤ c) (ho : Odd c) :
    shortcutStep^[2] (4*c-5)=9*c-10 := by
  obtain ⟨w,hw⟩ := ho
  let m := w-1
  have shape : c=3+2*m := by dsimp [m]; omega
  have trace := shortcutIterate_add_pow 2 7 (2*m)
  rw [show shortcutStep^[2] 7=17 by decide,
      show shortcutSlope 2 7=9 by decide] at trace
  rw [shape,show 4*(3+2*m)-5=7+2^2*(2*m) by omega,trace]
  omega

private theorem paired_power_budget (a : ℕ) :
    4*3^(4+a)*9^(2+a)  ≤  13*4^(4+a)*8^(1+a) := by
  induction a with
  | zero => decide
  | succ a ih =>
      rw [show 4+(a+1)=(4+a)+1 by omega,
        show 2+(a+1)=(2+a)+1 by omega,
        show 1+(a+1)=(1+a)+1 by omega,pow_succ,pow_succ,pow_succ,pow_succ]
      calc
        _ = 27*(4*3^(4+a)*9^(2+a)) := by ring
        _ ≤ 27*(13*4^(4+a)*8^(1+a)) := Nat.mul_le_mul_left 27 ih
        _ ≤ 32*(13*4^(4+a)*8^(1+a)) := Nat.mul_le_mul_right _ (by decide)
        _ = _ := by ring

private theorem power_budget (r s : ℕ) (hr : 1 ≤ r) (hs : r+3 ≤ s) :
    4*3^s*9^(r+1)  ≤  13*4^s*8^r := by
  obtain ⟨a,ra⟩ : ∃ a, r=1+a := ⟨r-1,by omega⟩
  obtain ⟨d,sd⟩ : ∃ d, s=4+a+d := ⟨s-(4+a),by omega⟩
  rw [ra,sd,show 1+a+1=2+a by omega,pow_add (3:ℕ) (4+a) d,pow_add (4:ℕ) (4+a) d]
  have h := paired_power_budget a
  have q : 3^d ≤ 4^d := Nat.pow_le_pow_left (by omega : 3 ≤ 4) d
  calc
    4*(3^(4+a)*3^d)*9^(2+a) = (4*3^(4+a)*9^(2+a))*3^d := by ring
    _  ≤  (13*4^(4+a)*8^(1+a))*3^d := Nat.mul_le_mul_right _ h
    _  ≤  (13*4^(4+a)*8^(1+a))*4^d := Nat.mul_le_mul_left _ q
    _ = 13*(4^(4+a)*4^d)*8^(1+a) := by ring

private theorem terminal_budget (j r s v z : ℕ)
    (hr : 1 ≤ r) (hs : r+3 ≤ s)
    (factor : 3192+5832*j=8^r*v)
    (tail : 9^(r+1)*v=11+4^s*z) :
    8*(max (1891+3456*j) (1+3^s*z)+1)<9*(10085+18432*j) := by
  let b := 3191+5832*j
  let N := 1+3^s*z
  have hb : b+1=8^r*v := by dsimp [b]; omega
  have p := Nat.mul_le_mul_right v (power_budget r s hr hs)
  have p' : 4*3^s*(11+4^s*z) ≤ 13*4^s*(b+1) := by
    calc
      _ = (4*3^s*9^(r+1))*v := by rw [←tail]; ring
      _ ≤ (13*4^s*8^r)*v := p
      _ = _ := by rw [hb]; ring
  have folded : 4^s*(4*N) ≤ 4^s*(13*b+17) := by
    dsimp [N]
    nlinarith only [p',Nat.zero_le (3^s)]
  have bound : 4*N ≤ 13*b+17 := by
    have pos : 0<4^s := by positivity
    nlinarith only [folded,pos]
  dsimp [b,N] at bound
  omega

-- One input-dependent clock, not a fixed depth bound.
private theorem tail_run (r s v z : ℕ) (hr : 1 ≤ r) (vp : 0<v) (vo : Odd v)
    (tail : 9^(r+1)*v=11+4^s*z) :
    shortcutStep^[3*r+2+2*s] (4*8^r*v-5)=1+3^s*z := by
  have cp : 3 ≤ 9^r*v := by
    have p : 9 ≤ 9^r := by simpa using Nat.pow_le_pow_right (by omega : 0<9) hr
    nlinarith
  have co : Odd (9^r*v) := (show Odd (9:ℕ) by decide).pow.mul vo
  rw [show 3*r+2+2*s=2*s+(2+3*r) by omega,
    Function.iterate_add_apply,Function.iterate_add_apply,ooh_run r v vp,
    show 4*9^r*v-5=4*(9^r*v)-5 by congr 1; ring,
    oo_exit (9^r*v) cp co]
  have exit : 9*(9^r*v)-10=1+4^s*z := by
    rw [pow_succ] at tail
    have shape : 9*(9^r*v)=11+4^s*z := by nlinarith only [tail]
    omega
  rw [exit,oh_run]

private theorem edge_at_return {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (j r s v z : ℕ) (hr : 1 ≤ r) (hs : r+3 ≤ s) (vp : 0<v) (vo : Odd v)
    (factor : 3192+5832*j=8^r*v)
    (tail : 9^(r+1)*v=11+4^s*z)
    (earlier : SparseBinaryDiagonal.Earlier P (10085+18432*j)) :
    PhysicalBinaryWindow.Edge P (10085+18432*j) := by
  let u := 10085+18432*j
  let t := 1891+3456*j
  let b := 3191+5832*j
  let N := 1+3^s*z
  let M := max t N
  have bp : 0<b := by dsimp [b]; omega
  change SparseBinaryDiagonal.Earlier P u at earlier
  have eb := earlier b bp (by dsimp [b,u]; omega)
  have e3 := earlier (3*b) (by omega) (by dsimp [b,u]; omega)
  unfold PhysicalBinaryWindow.Edge at eb e3
  simp only [← Nat.mul_assoc] at e3
  have middle := inv (8*b-1)
  rw [show shortcutStep (8*b-1)=12*b-1 by
    rw [TowerJumpIsCollatz.ss_odd _ (by omega)]
    omega] at middle
  have upper := inv (81*t-5)
  rw [show shortcutStep (81*t-5)=24*b-1 by
    rw [TowerJumpIsCollatz.ss_even _ (by dsimp [t]; omega)]
    dsimp [b,t];omega] at upper
  have chain : P (4*b-1) ↔ P (81*t-5) :=
    eb.trans (middle.trans (e3.trans upper.symm))
  have margin : 8*(M+1)<9*u := terminal_budget j r s v z hr hs factor tail
  have bank : PhysicalBinaryWindow.Window P 9 (8*(M+1)) :=
    fun q qp cost => earlier q qp (by omega)
  have paid := PhysicalBinaryWindow.labels_through inv M bank
  have common : P t ↔ P N :=
    (paid t (by dsimp [t];omega) (Nat.le_max_left _ _)).trans
      (paid N (by dsimp [N];omega) (Nat.le_max_right _ _)).symm
  have norm : 4*b-1=4*8^r*v-5 := by
    have f : b+1=8^r*v := by dsimp [b];omega
    rw [show 4*8^r*v=4*(8^r*v) by ring,←f]
    omega
  have final_label := TrivialCycleLadder.label_iterate inv (3*r+2+2*s) (4*b-1)
  rw [norm,tail_run r s v z hr vp vo tail,←norm] at final_label
  obtain ⟨lo,hi⟩ := physical_paths j
  have lower_label := TrivialCycleLadder.label_iterate inv 5 (20170+36864*j)
  have upper_label := TrivialCycleLadder.label_iterate inv 5 (9*(20170+36864*j)-1)
  rw [lo] at lower_label
  rw [hi] at upper_label
  apply (PhysicalBinaryRank.physical_substitution inv (by dsimp [u];omega : u%72=5) earlier).mp
  change P (2*u) ↔ P (9*(2*u)-1)
  rw [show 2*u=20170+36864*j by dsimp [u];omega]
  exact lower_label.trans (common.trans (final_label.symm.trans (chain.trans upper_label.symm)))

/-- Every positive depth has arbitrarily large physical callers satisfying the
new return guard. This is a symbolic CRT proof, not a sample of depths. -/
private theorem physical_callers_unbounded (r : ℕ) (hr : 1 ≤ r) (L : ℕ) :
    ∃ j s v z : ℕ, L ≤ j ∧ s = r+3 ∧ 0 < v ∧ Odd v ∧
      3192+5832*j=8^r*v ∧ 9^(r+1)*v=11+4^s*z := by
  let s := r+3
  have hs : 4 ≤ s := by dsimp [s]; omega
  have big : 256 ≤ 4^s := by
    have := Nat.pow_le_pow_right (by decide : 0 < (4:ℕ)) hs
    simpa using this
  obtain ⟨i,_,hi⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((show Nat.Coprime 8 729 by decide).pow_left (r-1)) (by decide : 1 < 729)
  obtain ⟨k,_,hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((show Nat.Coprime 9 4 by decide).pow (r+1) s) (by omega : 1 < 4^s)
  let crt := Nat.chineseRemainder
    ((show Nat.Coprime 729 4 by decide).pow_right s) (399*i) (11*k)
  let v := crt.val + 729*4^s*(L+400)
  have va : Nat.ModEq 729 v (399*i) := by
    change v%729 = (399*i)%729
    dsimp [v]
    simpa [Nat.ModEq,Nat.add_mod,Nat.mul_mod] using crt.property.1
  have vb : Nat.ModEq (4^s) v (11*k) := by
    change v%(4^s) = (11*k)%(4^s)
    dsimp [v]
    simpa [Nat.ModEq,Nat.add_mod,Nat.mul_mod] using crt.property.2
  have ia : Nat.ModEq 729 (8^(r-1)*i) 1 := by simpa [Nat.ModEq] using hi
  have ib : Nat.ModEq (4^s) (9^(r+1)*k) 1 := by simpa [Nat.ModEq,Nat.mod_eq_of_lt (by omega : 1<4^s)] using hk
  have a : (8^(r-1)*v)%729=399 := by
    have mul := va.mul_left (8^(r-1))
    have target : Nat.ModEq 729 (8^(r-1)*(399*i)) 399 := by
      rw [show 8^(r-1)*(399*i)=399*(8^(r-1)*i) by ring]
      simpa using ia.mul_left 399
    exact mul.trans target
  have b : (9^(r+1)*v)%(4^s)=11 := by
    have mul := vb.mul_left (9^(r+1))
    have target : Nat.ModEq (4^s) (9^(r+1)*(11*k)) 11 := by
      rw [show 9^(r+1)*(11*k)=11*(9^(r+1)*k) by ring]
      simpa using ib.mul_left 11
    have h := mul.trans target
    change _ = 11%(4^s) at h
    simpa [Nat.mod_eq_of_lt (by omega : 11<4^s)] using h
  have vlarge : 729*(L+400) ≤ v := by
    calc
      _ ≤ 729*4^s*(L+400) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 729 (by omega : 1 ≤ 4^s))
      _ ≤ v := by dsimp [v]; omega
  have vp : 0 < v := by omega
  have hlarge : v ≤ 8^(r-1)*v := by
    have p : 1 ≤ 8^(r-1) := Nat.one_le_pow _ _ (by decide)
    simpa using Nat.mul_le_mul_right v p
  let j := (8^(r-1)*v)/729
  let z := (9^(r+1)*v)/(4^s)
  have hshape : 8^(r-1)*v = 399+729*j := by
    dsimp [j]
    omega
  have factor : 3192+5832*j=8^r*v := by
    have exponent : r=(r-1)+1 := by omega
    rw [exponent,pow_succ]
    calc
      _ = 8*(399+729*j) := by ring
      _ = 8*(8^(r-1)*v) := by rw [hshape]
      _ = _ := by ring
  have tail : 9^(r+1)*v=11+4^s*z := by
    dsimp [z]
    have division := Nat.mod_add_div (9^(r+1)*v) (4^s)
    rw [b] at division
    exact division.symm
  have two : 2 ∣ 4^s := by
    obtain ⟨d,hd⟩ : ∃ d, s=d+1 := ⟨s-1,by omega⟩
    rw [hd,pow_succ]
    exact ⟨2*4^d,by ring⟩
  have modtwo := (show Nat.ModEq (4^s) (9^(r+1)*v) 11 by
    change _ = 11%(4^s)
    simpa [Nat.mod_eq_of_lt (by omega : 11<4^s)] using b).of_dvd two
  have vo : Odd v := by
    apply Nat.odd_iff.mpr
    change (9^(r+1)*v)%2=11%2 at modtwo
    simpa [Nat.mul_mod,Nat.pow_mod] using modtwo
  exact ⟨j,s,v,z,by omega,rfl,vp,vo,factor,tail⟩

/-- Preserve every prior return and restore the same window on a family with
unbounded OOH and OH clock lengths. No caller or rank is changed. -/
theorem window_of_contracting_tail
    {P : ℕ → Prop}
    (hp : ∀ n : ℕ, 0 < n → (P n ↔ P (shortcutStep n)))
    (d cap : ℕ) (covered : ℕ → Prop)
    (recover : ∀ u : ℕ, 0 < u → d * u ≤ cap → covered u →
      SparseBinaryDiagonal.Earlier P u → PhysicalBinaryWindow.Edge P u)
    (test : PhysicalBinaryRank.UnitWindow P d cap
      (fun u => covered u ∨
        (∃ j : ℕ, u = 3173 + 4608 * j) ∨
        (∃ j : ℕ, u = 5477 + 9216 * j) ∨
        (∃ j : ℕ, u = 869 + 18432 * j) ∨
        (∃ j r : ℕ, u = 10085 + 18432 * j ∧ 1 ≤ r ∧
          ((r ≤ 4 ∧
            2 ^ (3 * r) ∣ 3192 + 5832 * j ∧
            ¬ 2 ^ (3 * r + 1) ∣ 3192 + 5832 * j) ∨
           (r ≤ 3 ∧
            2 ^ (3 * r + 1) ∣ 3192 + 5832 * j ∧
            ¬ 2 ^ (3 * r + 2) ∣ 3192 + 5832 * j))) ∨
        (∃ j r s v z : ℕ, u = 10085 + 18432 * j ∧
          1 ≤ r ∧ r + 3 ≤ s ∧ 0 < v ∧ Odd v ∧
          3192 + 5832 * j = 8 ^ r * v ∧
          9 ^ (r + 1) * v = 11 + 4 ^ s * z))) :
    PhysicalBinaryWindow.Window P d cap := by
  have inv (n : ℕ) : P n ↔ P (shortcutStep n) := by
    by_cases zero : n = 0
    · subst n; simp [shortcutStep]
    · exact hp n (Nat.pos_of_ne_zero zero)
  apply TriplingLow0PredecessorRemainderOne.window_of_predecessor_remainder_one hp d cap
    (fun u => covered u ∨ ∃ j r s v z : ℕ, u=10085+18432*j ∧
      1 ≤ r ∧ r+3 ≤ s ∧ 0<v ∧ Odd v ∧
      3192+5832*j=8^r*v ∧ 9^(r+1)*v=11+4^s*z)
  · intro u positive price branch earlier
    rcases branch with old | ⟨j,r,s,v,z,rfl,hr,hs,vp,vo,factor,tail⟩
    · exact recover u positive price old earlier
    · exact edge_at_return inv j r s v z hr hs vp vo factor tail earlier
  · intro a w odd unit crest price uncovered
    apply test a w odd unit crest price
    intro branch
    apply uncovered
    rcases branch with old | first | second | six | previous | dynamic
    · exact Or.inl (Or.inl old)
    · exact Or.inr (Or.inl first)
    · exact Or.inr (Or.inr (Or.inl second))
    · exact Or.inr (Or.inr (Or.inr (Or.inl six)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr previous)))
    · exact Or.inl (Or.inr dynamic)

#print axioms window_of_contracting_tail
end CollatzConjecture.TriplingLow0ContractingTail
