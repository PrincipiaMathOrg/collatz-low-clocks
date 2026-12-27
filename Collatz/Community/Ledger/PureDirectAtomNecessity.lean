import Collatz.Community.Ledger.PureDirectQuarterPackets
import Collatz.Community.Ledger.DirectPrefixPackets

namespace CollatzConjecture.PureDirectAtomNecessity
open Function DirectPrefixPackets PureDirectArbitraryShrink

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

private theorem exp_le (a m n : ℕ) (ha : 0<a) (h : m  ≤  n) : a^m ≤ a^n := by
  rw [show n=m+(n-m) by omega,pow_add]
  have hp : 1 ≤ a^(n-m) := by
    have hh : 0<a^(n-m) := by positivity
    omega
  simpa only [mul_one] using Nat.mul_le_mul_left (a^m) hp

private theorem base_le {a b : ℕ} (h : a ≤ b) (q : ℕ) : a^q ≤ b^q := by
  induction q with
  | zero => simp
  | succ q ih => rw [pow_succ,pow_succ];exact Nat.mul_le_mul ih h

/-- Both actual direct contacts force equal odd counts when the
uniform affine carry is at most half the scaled target. No assumption
about a particular pair of parity words is used. -/
theorem equal_odd_count {H C B : ℕ} (hc : 0<C) (hb : 0<B)
    (lo : shortcutStep^[H] C=B)
    (hi : shortcutStep^[H] (9*C-1)=9*B-1)
    (room : 2*(3:ℕ)^H ≤ 2^H*B) :
    shortcutOddCount H C=shortcutOddCount H (9*C-1) := by
  let A := (2:ℕ)^H
  let M := (3:ℕ)^H
  let s := (3:ℕ)^shortcutOddCount H C
  let u := (3:ℕ)^shortcutOddCount H (9*C-1)
  have l := shortcutSlope_mul_le_shortcutIterate H C
  have l' := (shortcutIterate_add_one_bounds H C).2
  have h := shortcutSlope_mul_le_shortcutIterate H (9*C-1)
  have h' := (shortcutIterate_add_one_bounds H (9*C-1)).2
  rw [lo,shortcutSlope_eq_three_pow] at l l'
  rw [hi,shortcutSlope_eq_three_pow] at h h'
  change s*C ≤ A*B at l
  change A*(B+1) ≤ s*C+M at l'
  change u*(9*C-1) ≤ A*(9*B-1) at h
  change A*((9*B-1)+1) ≤ u*(9*C-1)+M at h'
  change 2*M ≤ A*B at room
  have hab : 0<A*B := by dsimp [A];positivity
  rcases lt_trichotomy (shortcutOddCount H C) (shortcutOddCount H (9*C-1)) with hl|he|hu
  · have hsu : 3*s ≤ u := by
      have hx := exp_le 3 (shortcutOddCount H C+1) (shortcutOddCount H (9*C-1)) (by decide) (by omega)
      rw [pow_succ] at hx
      simpa only [s,u,Nat.mul_comm] using hx
    rw [Nat.mul_add,Nat.mul_one] at l'
    have hlow0 : A*B ≤ s*C+M := (Nat.le_add_right _ _).trans l'
    have hlow1 : 2*(A*B) ≤ 2*(s*C)+2*M := by
      rw [←Nat.mul_add]
      exact Nat.mul_le_mul_left 2 hlow0
    have hlow2 : 2*(A*B) ≤ 2*(s*C)+A*B := hlow1.trans (Nat.add_le_add_left room _)
    have hlow : A*B ≤ 2*(s*C) := by omega
    have hm := Nat.mul_le_mul hsu (show 8*C ≤ 9*C-1 by omega)
    have h24 : 24*(s*C) ≤ u*(9*C-1) := by
      calc
        _ = (3*s)*(8*C) := by ring
        _  ≤  _ := hm
    have h9 : u*(9*C-1) ≤ 9*(A*B) := calc
      _  ≤  A*(9*B-1) := h
      _  ≤  A*(9*B) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = _ := by ring
    omega
  · exact he
  · have hus : 3*u ≤ s := by
      have hx := exp_le 3 (shortcutOddCount H (9*C-1)+1) (shortcutOddCount H C) (by decide) (by omega)
      rw [pow_succ] at hx
      simpa only [s,u,Nat.mul_comm] using hx
    have h0 : (9*B-1)+1=9*B := by omega
    rw [h0,show A*(9*B)=9*(A*B) by ring] at h'
    have h9 : u*(9*C-1) ≤ 9*(u*C) := calc
      _  ≤  u*(9*C) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = _ := by ring
    have h3 : 3*(u*C) ≤ s*C := by
      rw [←mul_assoc]
      exact Nat.mul_le_mul_right C hus
    omega

private theorem small_room (r : ℕ) (hr : r<5) :
    2*(3:ℕ)^(1386+564*r/5)+12*2^(1386+564*r/5) ≤ 2^((1386+564*r/5)+(812+66*r)) := by
  interval_cases r <;> decide +kernel

/-- An all-grade headroom wedge reaching beyond the entire original
pure clock. Only five exact base power inequalities and a fixed
integer block comparison are needed. -/
theorem pure_balance_headroom (t H : ℕ) (hH : H ≤ 1386+564*t/5) :
    2*(3:ℕ)^H ≤ 2^H*parent t := by
  let q := t/5
  let r := t%5
  let b := 1386+564*r/5
  let m := b+564*q
  have hr : r<5 := by dsimp [r];omega
  have htr : t=5*q+r := by dsimp [q,r];omega
  have hm : H  ≤  m := by dsimp only [b,m];omega
  have hb : 2*(3:ℕ)^b+12*2^b ≤ 2^(b+(812+66*r)) := small_room r hr
  have hg : (3:ℕ)^(564*q) ≤ 2^(894*q) := by
    rw [pow_mul,pow_mul]
    exact base_le (by decide +kernel) q
  have hg' : (2:ℕ)^(564*q) ≤ 2^(894*q) := exp_le 2 _ _ (by decide) (by omega)
  have hbig : 2*(3:ℕ)^m+12*2^m ≤ 2^(m+(812+66*t)) := by
    calc
      _ = (2*3^b)*3^(564*q)+(12*2^b)*2^(564*q) := by dsimp only [m];rw [pow_add (3:ℕ),pow_add (2:ℕ)];ring
      _  ≤  (2*3^b)*2^(894*q)+(12*2^b)*2^(894*q) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hg) (Nat.mul_le_mul_left _ hg')
      _ = (2*3^b+12*2^b)*2^(894*q) := by ring
      _  ≤  2^(b+(812+66*r))*2^(894*q) := Nat.mul_le_mul_right _ hb
      _ = _ := by rw [←pow_add];congr 1;dsimp only [m];omega
  have h12 : 12 ≤ (2:ℕ)^(812+66*t) := by
    have hh := exp_le 2 4 (812+66*t) (by decide) (by omega)
    exact (by decide : 12 ≤ (2:ℕ)^4).trans hh
  have hparent : parent t+12=(2:ℕ)^(812+66*t) := by unfold parent;omega
  have hcap : 2*(3:ℕ)^m ≤ 2^m*parent t := by
    rw [pow_add (2:ℕ) m (812+66*t),←hparent,Nat.mul_add] at hbig
    omega
  have g : 2*(3:ℕ)^H*2^(m-H) ≤ 2*3^m := by
    calc
      _  ≤  2*3^H*3^(m-H) := Nat.mul_le_mul_left _ (base_le (by decide : (2:ℕ) ≤ 3) _)
      _ = _ := by rw [mul_assoc,←pow_add,show H+(m-H)=m by omega]
  have hl : 2*(3:ℕ)^H*2^(m-H) ≤ (2^H*parent t)*2^(m-H) := by
    calc
      _  ≤  2^m*parent t := g.trans hcap
      _ = 2^(H+(m-H))*parent t := by rw [show H+(m-H)=m by omega]
      _ = _ := by rw [pow_add];ring
  by_contra! hbad
  exact (not_lt_of_ge hl) (Nat.mul_lt_mul_of_pos_right hbad (by positivity))

theorem pure_equal_odd_count {t H C : ℕ} (hc : 0<C)
    (hH : H ≤ 1386+564*t/5)
    (lo : shortcutStep^[H] C=parent t)
    (hi : shortcutStep^[H] (9*C-1)=9*parent t-1) :
    shortcutOddCount H C=shortcutOddCount H (9*C-1) := by
  have hb : 0<parent t := by rw [←lo]; exact shortcutIterate_pos hc H
  exact equal_odd_count hc hb lo hi (pure_balance_headroom t H hH)

/-- A balanced strict direct donor cannot hide outside the finite
paired atom search: its least dyadic representative is an actual
Atom, with exactly the same slope and a common nonnegative lift. -/
theorem extract_atom {H C B : ℕ} (small : C<B)
    (lo : shortcutStep^[H] C=B)
    (hi : shortcutStep^[H] (9*C-1)=9*B-1)
    (bal : shortcutOddCount H C=shortcutOddCount H (9*C-1)) :
    ∃ o r x z : ℕ, Atom H o r x ∧ C=r+2^H*z ∧ B=x+3^o*z := by
  let r := C%2^H
  let z := C/2^H
  have hrlt : r<2^H := Nat.mod_lt _ (by positivity)
  have hd : C=r+2^H*z := (Nat.mod_add_div C (2^H)).symm
  have hr : 0<r := by
    by_contra! hn
    have hz : r=0 := by omega
    rw [hz,Nat.zero_add] at hd
    rw [hd,shortcutIterate_two_pow_mul] at lo
    have hp : 1 ≤ (2:ℕ)^H := by
      have h : 0<(2:ℕ)^H := by positivity
      omega
    have hle := Nat.mul_le_mul_right z hp
    rw [one_mul] at hle
    omega
  let o := shortcutOddCount H r
  let x := shortcutStep^[H] r
  have hx : 0<x := shortcutIterate_pos hr H
  have hC : 9*C-1=(9*r-1)+2^H*(9*z) := by
    have h : 9*C=9*r+2^H*(9*z) := by rw [hd];ring
    omega
  have hlc : shortcutOddCount H C=o := by rw [hd,shortcutOddCount_add_pow]
  have hhc : shortcutOddCount H (9*r-1)=o := by
    have h := shortcutOddCount_add_pow H (9*r-1) (9*z)
    rw [←hC,←bal,hlc] at h
    exact h.symm
  have hlo := shortcutIterate_add_two_pow_mul H r z
  rw [←hd,lo] at hlo
  change B=x+3^o*z at hlo
  have hhi := shortcutIterate_add_two_pow_mul H (9*r-1) (9*z)
  rw [←hC,hi,hhc] at hhi
  have he : 9*B=9*x+3^o*(9*z) := by rw [hlo];ring
  refine ⟨o,r,x,z,⟨hr,hrlt,hx,rfl,?_,rfl,hhc⟩,hd,hlo⟩
  omega

/-- Within the all-grade quarter wedge, the finite equal-count
atom-and-lift description is necessary and sufficient for an
actual paired direct quarter helper. This is a reduction, not a
claim that the needed atom exists at every grade. -/
theorem quarter_atom_iff {t H C : ℕ} (hH : H ≤ 511+208*t/5) :
    (0<C ∧ 4*C<parent t ∧ shortcutStep^[H] C=parent t ∧
      shortcutStep^[H] (9*C-1)=9*parent t-1) ↔
    ∃ o r x z : ℕ, Atom H o r x ∧ C=r+2^H*z ∧
      parent t=x+3^o*z ∧ (2:ℕ)^(H+2)<3^o := by
  constructor
  · rintro ⟨hc,hs,lo,hi⟩
    have hw : H ≤ 1386+564*t/5 := by omega
    obtain ⟨o,r,x,z,a,hC,hB⟩ := extract_atom (by omega : C<parent t) lo hi
      (pure_equal_odd_count hc hw lo hi)
    have he := (PureDirectQuarterPackets.quarter_parity_iff hH lo).1 hs
    rw [hC,shortcutOddCount_add_pow,a.clo] at he
    exact ⟨o,r,x,z,a,hC,hB,he⟩
  · rintro ⟨o,r,x,z,a,hC,hB,hs⟩
    have hc : 0<C := by have := a.rpos;omega
    have hb : 0<parent t := by have := a.xpos;omega
    have lo : shortcutStep^[H] C=parent t := by rw [hC,shortcutIterate_add_two_pow_mul,a.lo,a.clo,←hB]
    have hCe : 9*C-1=(9*r-1)+2^H*(9*z) := by
      have he : 9*C=9*r+2^H*(9*z) := by rw [hC];ring
      have := a.rpos
      omega
    have hi : shortcutStep^[H] (9*C-1)=9*parent t-1 := by
      rw [hCe,shortcutIterate_add_two_pow_mul,a.hi,a.chi]
      have he : 9*parent t=9*x+3^o*(9*z) := by rw [hB];ring
      have := a.xpos
      omega
    have he : (2:ℕ)^(H+2)<3^shortcutOddCount H C := by rwa [hC,shortcutOddCount_add_pow,a.clo]
    exact ⟨hc,DirectPreimageShrinkSlope.sufficient lo hb he,lo,hi⟩

#print axioms equal_odd_count
#print axioms pure_balance_headroom
#print axioms pure_equal_odd_count
#print axioms extract_atom
#print axioms quarter_atom_iff
end CollatzConjecture.PureDirectAtomNecessity
