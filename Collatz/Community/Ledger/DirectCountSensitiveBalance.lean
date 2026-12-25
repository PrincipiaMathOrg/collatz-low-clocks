import Collatz.Community.Ledger.DirectCountSensitiveCarry
import Collatz.Community.Ledger.PureDirectAtomNecessity

namespace CollatzConjecture.DirectCountSensitiveBalance
open Function DirectPrefixPackets PureDirectArbitraryShrink

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem base_le {a b : ℕ} (h : a ≤ b) (q : ℕ) : a^q ≤ b^q := by
  induction q with
  | zero => simp
  | succ q ih => rw [pow_succ,pow_succ]; exact Nat.mul_le_mul ih h

private theorem exp_le (a m n : ℕ) (ha : 0<a) (h : m ≤ n) : a^m ≤ a^n := by
  rw [show n=m+(n-m) by omega,pow_add]
  have hp : 1 ≤ a^(n-m) := by
    have hh : 0<a^(n-m) := by positivity
    omega
  simpa only [mul_one] using Nat.mul_le_mul_left (a^m) hp

private theorem even_power_bound (e : ℕ) (he : 0<e) :
    3*(2:ℕ)^e ≤ 2*3^e := by
  obtain ⟨j,hj⟩ : ∃ j,e=j+1 := ⟨e-1,by omega⟩
  rw [hj,pow_succ,pow_succ]
  have h := Nat.mul_le_mul_left 6 (base_le (by decide : (2:ℕ) ≤ 3) j)
  calc
    _ = 6*2^j := by ring
    _ ≤ _ := h
    _ = _ := by ring

private theorem scaled_carry_bound (H o : ℕ) (ho : o<H) :
    3*(3^o*2^(H-o)) ≤ 2*(3:ℕ)^H := by
  calc
    _ = 3^o*(3*2^(H-o)) := by ring
    _ ≤ 3^o*(2*3^(H-o)) := Nat.mul_le_mul_left _ (even_power_bound _ (by omega))
    _ = 2*(3^o*3^(H-o)) := by ring
    _ = _ := by rw [←pow_add,show o+(H-o)=H by omega]

/-- Sharper same-clock paired balance: a count-sensitive carry
eliminates unequal counts whenever 3^H < 2^H*(B+1). -/
theorem equal_odd_count {H C B : ℕ} (hc : 0<C) (hb : 0<B)
    (lo : shortcutStep^[H] C=B)
    (hi : shortcutStep^[H] (9*C-1)=9*B-1)
    (room : (3:ℕ)^H < 2^H*(B+1)) :
    shortcutOddCount H C=shortcutOddCount H (9*C-1) := by
  let o := shortcutOddCount H C
  let p := shortcutOddCount H (9*C-1)
  let A := (2:ℕ)^H
  let s := (3:ℕ)^o
  let u := (3:ℕ)^p
  let E := (2:ℕ)^(H-o)
  let F := (2:ℕ)^(H-p)
  have ho : o ≤ H := shortcutOddCount_le H C
  have hp : p ≤ H := shortcutOddCount_le H (9*C-1)
  have hspos : 0<s := by dsimp [s];positivity
  have hupos : 0<u := by dsimp [u];positivity
  have hApos : 0<A := by dsimp [A];positivity
  have l := shortcutSlope_mul_le_shortcutIterate H C
  have h := shortcutSlope_mul_le_shortcutIterate H (9*C-1)
  have lc := DirectCountSensitiveCarry.carry H C
  have hc' := DirectCountSensitiveCarry.carry H (9*C-1)
  rw [lo,shortcutSlope_eq_three_pow] at l
  rw [hi,shortcutSlope_eq_three_pow] at h
  rw [lo] at lc
  rw [hi] at hc'
  change s*C ≤ A*B at l
  change u*(9*C-1) ≤ A*(9*B-1) at h
  change A*(B+1) ≤ s*(C+E) at lc
  change A*((9*B-1)+1) ≤ u*(9*C-1+F) at hc'
  change (3:ℕ)^H < A*(B+1) at room
  change o=p
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at lc
  rcases lt_trichotomy o p with hop|he|hpo
  · have hsu : 3*s ≤ u := by
      have hx := exp_le 3 (o+1) p (by decide) (by omega)
      rw [pow_succ] at hx
      simpa only [s,u,Nat.mul_comm] using hx
    have hm := (Nat.mul_le_mul_right (9*C-1) hsu).trans h
    have hh : (3*s)*(9*C-1) ≤ 9*(A*B) := calc
      _ ≤ A*(9*B-1) := hm
      _ ≤ A*(9*B) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = _ := by ring
    have h27 : 27*(s*C) ≤ 9*(A*B)+3*s := calc
      _ = (3*s)*(9*C) := by ring
      _ = (3*s)*((9*C-1)+1) := by rw [show (9*C-1)+1=9*C by omega]
      _ = (3*s)*(9*C-1)+3*s := by ring
      _ ≤ _ := Nat.add_le_add_right hh _
    have hce : 2*C ≤ E := by
      by_contra! hbad
      have hx := Nat.mul_le_mul_left s (show E+1 ≤ 2*C by omega)
      rw [Nat.mul_add,Nat.mul_one,show s*(2*C)=2*(s*C) by ring] at hx
      omega
    have hsc := Nat.mul_le_mul_left s hce
    rw [show s*(2*C)=2*(s*C) by ring] at hsc
    have hbound : 2*(A*(B+1)) ≤ 3*(s*E) := by
      rw [Nat.mul_add,Nat.mul_one]
      omega
    have hpow : 3*(s*E) ≤ 2*(3:ℕ)^H := scaled_carry_bound H o (by omega)
    omega
  · exact he
  · have hus : 3*u ≤ s := by
      have hx := exp_le 3 (p+1) o (by decide) (by omega)
      rw [pow_succ] at hx
      simpa only [u,s,Nat.mul_comm] using hx
    have h3 : 3*(u*C) ≤ A*B := calc
      _ = (3*u)*C := by ring
      _ ≤ s*C := Nat.mul_le_mul_right C hus
      _ ≤ _ := l
    have hh : 9*(A*B) ≤ 9*(u*C)+u*F := calc
      _ = A*((9*B-1)+1) := by rw [show (9*B-1)+1=9*B by omega];ring
      _ ≤ u*(9*C-1+F) := hc'
      _ ≤ u*(9*C+F) := Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.sub_le _ _) _)
      _ = _ := by ring
    have hpow : 3*(u*F) ≤ 2*(3:ℕ)^H := scaled_carry_bound H p (by omega)
    have hAB : A ≤ A*B := by
      simpa only [mul_one] using Nat.mul_le_mul_left A (show 1 ≤ B by omega)
    rw [Nat.mul_add,Nat.mul_one] at room
    omega

private theorem small_room (r : ℕ) (hr : r<5) :
    (3:ℕ)^(1388+564*r/5)+11*2^(1388+564*r/5) < 2^((1388+564*r/5)+(812+66*r)) := by
  interval_cases r <;> decide +kernel

theorem pure_balance_headroom (t H : ℕ) (hH : H ≤ 1388+564*t/5) :
    (3:ℕ)^H < 2^H*(parent t+1) := by
  let q := t/5
  let r := t%5
  let b := 1388+564*r/5
  let m := b+564*q
  have hr : r<5 := by dsimp [r];omega
  have htr : t=5*q+r := by dsimp [q,r];omega
  have hm : H ≤ m := by dsimp only [b,m];omega
  have hb : (3:ℕ)^b+11*2^b < 2^(b+(812+66*r)) := small_room r hr
  have hg : (3:ℕ)^(564*q) ≤ 2^(894*q) := by
    rw [pow_mul,pow_mul]
    exact base_le (by decide +kernel) q
  have hg' : (2:ℕ)^(564*q) ≤ 2^(894*q) := exp_le 2 _ _ (by decide) (by omega)
  have hbig : (3:ℕ)^m+11*2^m < 2^(m+(812+66*t)) := by
    calc
      _ = 3^b*3^(564*q)+(11*2^b)*2^(564*q) := by dsimp only [m];rw [pow_add (3:ℕ),pow_add (2:ℕ)];ring
      _ ≤ 3^b*2^(894*q)+(11*2^b)*2^(894*q) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hg) (Nat.mul_le_mul_left _ hg')
      _ = (3^b+11*2^b)*2^(894*q) := by ring
      _ < 2^(b+(812+66*r))*2^(894*q) := Nat.mul_lt_mul_of_pos_right hb (by positivity)
      _ = _ := by rw [←pow_add];congr 1;dsimp only [m];omega
  have h12 : 12 ≤ (2:ℕ)^(812+66*t) := by
    have hh := exp_le 2 4 (812+66*t) (by decide) (by omega)
    exact (by decide : 12 ≤ (2:ℕ)^4).trans hh
  have hparent : (parent t+1)+11=(2:ℕ)^(812+66*t) := by unfold parent;omega
  have hcap : (3:ℕ)^m < 2^m*(parent t+1) := by
    rw [pow_add (2:ℕ) m (812+66*t),←hparent,Nat.mul_add,show (2:ℕ)^m*11=11*2^m by ring] at hbig
    omega
  have g : (3:ℕ)^H*2^(m-H) ≤ 3^m := by
    calc
      _ ≤ 3^H*3^(m-H) := Nat.mul_le_mul_left _ (base_le (by decide : (2:ℕ) ≤ 3) _)
      _ = _ := by rw [←pow_add,show H+(m-H)=m by omega]
  have hl : (3:ℕ)^H*2^(m-H) < (2^H*(parent t+1))*2^(m-H) := by
    calc
      _ < 2^m*(parent t+1) := g.trans_lt hcap
      _ = 2^(H+(m-H))*(parent t+1) := by rw [show H+(m-H)=m by omega]
      _ = _ := by rw [pow_add];ring
  by_contra! hbad
  exact (not_lt_of_ge (Nat.mul_le_mul_right (2^(m-H)) hbad)) hl

theorem pure_equal_odd_count {t H C : ℕ} (hc : 0<C)
    (hH : H ≤ 1388+564*t/5)
    (lo : shortcutStep^[H] C=parent t)
    (hi : shortcutStep^[H] (9*C-1)=9*parent t-1) :
    shortcutOddCount H C=shortcutOddCount H (9*C-1) := by
  have hb : 0<parent t := by rw [←lo]; exact shortcutIterate_pos hc H
  exact equal_odd_count hc hb lo hi (pure_balance_headroom t H hH)

/-- Within the improved count-sensitive pure quarter wedge,
the equal-count finite Atom search is exact. -/
theorem quarter_atom_iff {t H C : ℕ} (hH : 89*(H+2) ≤ 65*(812+66*t)-1) :
    (0<C ∧ 4*C<parent t ∧ shortcutStep^[H] C=parent t ∧
      shortcutStep^[H] (9*C-1)=9*parent t-1) ↔
    ∃ o r x z : ℕ, Atom H o r x ∧ C=r+2^H*z ∧
      parent t=x+3^o*z ∧ (2:ℕ)^(H+2)<3^o := by
  constructor
  · rintro ⟨hc,hs,lo,hi⟩
    have hw : H ≤ 1388+564*t/5 := by omega
    obtain ⟨o,r,x,z,a,hC,hB⟩ := PureDirectAtomNecessity.extract_atom (by omega : C<parent t) lo hi
      (pure_equal_odd_count hc hw lo hi)
    have he := (DirectCountSensitiveCarry.pure_parity_iff (d:=2) (by decide) hH lo).1 hs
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
#print axioms quarter_atom_iff
end CollatzConjecture.DirectCountSensitiveBalance
