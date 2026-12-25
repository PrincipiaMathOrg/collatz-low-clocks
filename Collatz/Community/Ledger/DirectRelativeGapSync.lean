import Collatz.Community.Ledger.DirectRelativeGapShrink

namespace CollatzConjecture.DirectRelativeGapSync
open Function PureDirectArbitraryShrink DirectPrefixPackets

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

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

private theorem cancel_le {a b c : ℕ} (hc : 0<c) (h : a*c ≤ b*c) : a ≤ b := by
  by_contra! hn
  exact (not_lt_of_ge h) (Nat.mul_lt_mul_of_pos_right hn hc)

private theorem cancel_lt {a b c : ℕ} (h : a*c < b*c) : a<b := by
  by_contra! hn
  exact (not_lt_of_ge (Nat.mul_le_mul_right c hn)) h

private theorem desc_room {M H B : ℕ} (hm : H ≤ M)
    (room : 4*3^M ≤ 2^M*B) : 4*3^H ≤ 2^H*B := by
  have h : (4*3^H)*2^(M-H) ≤ (2^H*B)*2^(M-H) := calc
    _ ≤ (4*3^H)*3^(M-H) := Nat.mul_le_mul_left _ (base_le (by decide) _)
    _ = 4*3^M := by rw [show 4*3^H*3^(M-H)=4*(3^H*3^(M-H)) by ring,←pow_add,show H+(M-H)=M by omega]
    _ ≤ 2^M*B := room
    _ = _ := by
      have hpow : (2:ℕ)^M=2^H*2^(M-H) := by rw [←pow_add,show H+(M-H)=M by omega]
      rw [hpow];ring
  exact cancel_le (by positivity) h

private theorem count_room {M H o B : ℕ} (ho : o ≤ H) (hm : H ≤ M)
    (room : 4*3^M ≤ 2^M*B) : 4*(3^o*2^(H-o)) ≤ 2^H*B := calc
  _ ≤ 4*(3^o*3^(H-o)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (base_le (by decide) _))
  _ = 4*3^H := by rw [←pow_add,show o+(H-o)=H by omega]
  _ ≤ _ := desc_room hm room

private theorem more_odds {H J o p : ℕ} (hj : J<H)
    (ratio : 2*(3^p*2^H) ≤ 3*(3^o*2^J)) : p<o := by
  by_contra! hpo
  have ha : 2*(2:ℕ)^J ≤ 2^H := by
    have h := exp_le 2 (J+1) H (by decide) (by omega)
    rw [pow_succ] at h
    simpa only [Nat.mul_comm] using h
  have hs := exp_le 3 o p (by decide) hpo
  have hg : 4*(3^p*2^J) ≤ 2*(3^p*2^H) := by
    have h := Nat.mul_le_mul_left (2*3^p) ha
    nlinarith only [h]
  have hg' : 3*(3^o*2^J) ≤ 3*(3^p*2^J) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hs)
  have hpos : 0<(3:ℕ)^p*2^J := by positivity
  omega

private theorem equal_counts_of_ratio {H o p : ℕ}
    (r1 : 2*(3^p*2^H) ≤ 3*(3^o*2^H))
    (r2 : 2*(3^o*2^H) ≤ 3*(3^p*2^H)) : o=p := by
  rcases lt_trichotomy o p with h|h|h
  · have h3 := exp_le 3 (o+1) p (by decide) (by omega)
    rw [pow_succ] at h3
    have hh := Nat.mul_le_mul_right (2^H) h3
    have hpos : 0<(3:ℕ)^o*2^H := by positivity
    nlinarith only [hh,r1,hpos]
  · exact h
  · have h3 := exp_le 3 (p+1) o (by decide) (by omega)
    rw [pow_succ] at h3
    have hh := Nat.mul_le_mul_right (2^H) h3
    have hpos : 0<(3:ℕ)^p*2^H := by positivity
    nlinarith only [hh,r2,hpos]

private theorem ratio_power {B L w M : ℕ} (hw : w ≤ M)
    (hB : B*2^w ≤ 2^L*3^w) : B^41 ≤ (2:ℕ)^(41*L+24*M) := by
  have hpow := base_le hB 41
  simp only [mul_pow] at hpow
  have h3 : ((3:ℕ)^w)^41 ≤ ((2:ℕ)^w)^41 * 2^(24*w) := by
    rw [←pow_mul,←pow_mul,←pow_add]
    have hh := base_le (by decide +kernel : (3:ℕ)^41 ≤ 2^65) w
    rw [←pow_mul,←pow_mul] at hh
    convert hh using 1 <;> congr 1 <;> omega
  have h2 : ((2:ℕ)^L)^41 * 2^(24*w)=2^(41*L+24*w) := by
    rw [←pow_mul,←pow_add]
    congr 1
    omega
  have he : B^41*((2:ℕ)^w)^41 ≤ 2^(41*L+24*w)*(2^w)^41 := calc
    _ ≤ (2^L)^41*(3^w)^41 := hpow
    _ ≤ (2^L)^41*((2^w)^41*2^(24*w)) := Nat.mul_le_mul_left _ h3
    _ = _ := by rw [←h2];ring
  have hb := cancel_le (by positivity : 0<((2:ℕ)^w)^41) he
  exact hb.trans (exp_le 2 _ _ (by decide) (by omega))

private theorem ordered_finish {m v r n B L D : ℕ} (hv : v ≤ m) (hr : 0<r)
    (hn : 0<n) (ratio : 2*(3:ℕ)^n ≤ 3*2^r)
    (sep : 10*2^r ≤ 9*2^L*D)
    (gap : 9*((2^m*3^v)*D)*B ≤ 10*3^(v+n)*3^v*2^(m+r-(v+n)) ∨
           9*((2^m*3^v)*D)*B ≤ 10*3^(v+n)*3^v*2^(m-v)) :
    B^41 ≤ (2:ℕ)^(41*L+24*(m+r)) := by
  have hratio : (3:ℕ)^n ≤ 2^(r+1) := by rw [pow_succ];omega
  have hnr : n ≤ r := by
    by_contra! hbad
    have hh := exp_le 3 (r+1) n (by decide) (by omega)
    have hp := base_le (by decide : (2:ℕ) ≤ 3) r
    rw [pow_succ] at hh
    rw [pow_succ] at hratio
    have hpos : 0<(2:ℕ)^r := by positivity
    omega
  let g := (2:ℕ)^m*3^v
  let w := v+n
  have he : (3:ℕ)^w*3^v*2^(m+r-w)*2^w = (3^w*2^r)*g := by
    rw [show 3^w*3^v*2^(m+r-w)*2^w=3^w*3^v*(2^(m+r-w)*2^w) by ring,←pow_add (2:ℕ) (m+r-w) w,show m+r-w+w=m+r by dsimp [w];omega,pow_add (2:ℕ) m r]
    unfold g
    ring
  have hf : (3:ℕ)^w*3^v*2^(m-v)*2^w ≤ (3^w*2^r)*g := by
    calc
      _ = 3^w*3^v*(2^(m-v)*2^w) := by ring
      _ = 3^w*3^v*2^(m+n) := by rw [←pow_add (2:ℕ) (m-v) w,show m-v+w=m+n by dsimp [w];omega]
      _ ≤ 3^w*3^v*2^(m+r) := Nat.mul_le_mul_left _ (exp_le 2 _ _ (by decide) (by omega))
      _ = _ := by unfold g;rw [pow_add];ring
  have hgap : (9*D*B*2^w)*g ≤ (10*3^w*2^r)*g := by
    rcases gap with h|h
    · change 9*(g*D)*B ≤ 10*3^w*3^v*2^(m+r-w) at h
      calc
        _ = (9*(g*D)*B)*2^w := by ring
        _ ≤ (10*3^w*3^v*2^(m+r-w))*2^w := Nat.mul_le_mul_right _ h
        _ = 10*(3^w*3^v*2^(m+r-w)*2^w) := by ring
        _ = _ := by rw [he];ring
    · change 9*(g*D)*B ≤ 10*3^w*3^v*2^(m-v) at h
      calc
        _ = (9*(g*D)*B)*2^w := by ring
        _ ≤ (10*3^w*3^v*2^(m-v))*2^w := Nat.mul_le_mul_right _ h
        _ = 10*(3^w*3^v*2^(m-v)*2^w) := by ring
        _ ≤ 10*((3^w*2^r)*g) := Nat.mul_le_mul_left _ hf
        _ = _ := by ring
  have hnorm := cancel_le (by dsimp [g];positivity) hgap
  have hD : 0<D := by
    by_contra! hd
    have hzero : D=0 := by omega
    rw [hzero,Nat.mul_zero] at sep
    have hp : 0<(2:ℕ)^r := by positivity
    omega
  have hc : (B*2^w)*(9*D) ≤ (2^L*3^w)*(9*D) := calc
    _ = 9*D*B*2^w := by ring
    _ ≤ 10*3^w*2^r := hnorm
    _ = (10*2^r)*3^w := by ring
    _ ≤ (9*2^L*D)*3^w := Nat.mul_le_mul_right _ sep
    _ = _ := by ring
  exact ratio_power (by dsimp [w];omega) (cancel_le (by positivity) hc)

/-- Relative separation only for positive clock/odd gaps up to the cap,
and only in the near-slope range. -/
def Separated (M L : ℕ) : Prop :=
  ∀ r n : ℕ, 0<r → 0<n → r≤M → n≤M →
    2*2^r ≤ 3*3^n → 2*3^n ≤ 3*2^r →
    10*2^r ≤ 9*2^L*((2^r-3^n)+(3^n-2^r))

private theorem gap_ordered {H J o p B L : ℕ} (hj : J<H)
    (hp : p ≤ J) (hodd : o≤H) (sep : Separated H L)
    (ratio1 : 2*(3^p*2^H) ≤ 3*(3^o*2^J))
    (ratio2 : 2*(3^o*2^J) ≤ 3*(3^p*2^H))
    (calcgap : ∀ g : ℕ, (3^p*2^H+g ≤ 3^o*2^J ∨ 3^o*2^J+g ≤ 3^p*2^H) →
      (9*g*B ≤ 10*3^o*3^p*2^(H-o) ∨ 9*g*B ≤ 10*3^o*3^p*2^(J-p))) :
    B^41 ≤ (2:ℕ)^(41*L+24*H) := by
  have hop := more_odds hj ratio1
  let r := H-J
  let n := o-p
  let g := (2:ℕ)^J*3^p
  let D := (2:ℕ)^r-3^n+(3^n-2^r)
  have hH : H=J+r := by dsimp [r];omega
  have ho : o=p+n := by dsimp [n];omega
  have hr : 0<r := by dsimp [r];omega
  have hn : 0<n := by dsimp [n];omega
  have huA : 3^p*2^H=g*2^r := by rw [hH,pow_add];unfold g;ring
  have hsD : 3^o*2^J=g*3^n := by rw [ho,pow_add];unfold g;ring
  have hgap : 2^r+D≤3^n ∨ 3^n+D≤2^r := by dsimp [D];omega
  have hg : g*2^r+g*D≤g*3^n ∨ g*3^n+g*D≤g*2^r := by
    rcases hgap with h|h
    · left
      simpa only [Nat.mul_add] using Nat.mul_le_mul_left g h
    · right
      simpa only [Nat.mul_add] using Nat.mul_le_mul_left g h
  rw [←huA,←hsD] at hg
  have hbound := calcgap (g*D) hg
  rw [huA,hsD] at ratio1 ratio2
  have hgpos : 0<g := by dsimp [g];positivity
  have hratio1 : 2*2^r≤3*3^n := by
    apply cancel_le hgpos
    calc
      _ = 2*(g*2^r) := by ring
      _ ≤ 3*(g*3^n) := ratio1
      _ = _ := by ring
  have hratio2 : 2*3^n≤3*2^r := by
    apply cancel_le hgpos
    calc
      _ = 2*(g*3^n) := by ring
      _ ≤ 3*(g*2^r) := ratio2
      _ = _ := by ring
  have hs : 10*2^r≤9*2^L*D := sep r n hr hn (by dsimp [r];omega) (by dsimp [n];omega) hratio1 hratio2
  have hh := ordered_finish hp hr hn hratio2 hs (by
    rw [←hH,←ho]
    exact hbound)
  rwa [←hH] at hh

/-- Two actual direct contacts in the relative separation wedge
cannot use different clocks. No shrink premise is needed. -/
theorem sync {H J B C L : ℕ} (hc : 0<C) (hb : 0<B)
    (lo : shortcutStep^[H] C=B)
    (hi : shortcutStep^[J] (9*C-1)=9*B-1)
    (room : 4*3^(max H J) ≤ 2^(max H J)*B)
    (sep : Separated (max H J) L)
    (head : (2:ℕ)^(41*L+24*max H J)<B^41) :
    H=J ∧ shortcutOddCount H C=shortcutOddCount J (9*C-1) := by
  let o := shortcutOddCount H C
  let p := shortcutOddCount J (9*C-1)
  have ho : o ≤ H := shortcutOddCount_le H C
  have hp : p ≤ J := shortcutOddCount_le J (9*C-1)
  have l := shortcutSlope_mul_le_shortcutIterate H C
  have u := shortcutSlope_mul_le_shortcutIterate J (9*C-1)
  have lc := DirectCountSensitiveCarry.carry H C
  have uc := DirectCountSensitiveCarry.carry J (9*C-1)
  rw [lo,shortcutSlope_eq_three_pow] at l
  rw [hi,shortcutSlope_eq_three_pow] at u
  rw [lo] at lc
  rw [hi] at uc
  change 3^o*C ≤ 2^H*B at l
  change 3^p*(9*C-1) ≤ 2^J*(9*B-1) at u
  change 2^H*(B+1) ≤ 3^o*(C+2^(H-o)) at lc
  change 2^J*((9*B-1)+1) ≤ 3^p*(9*C-1+2^(J-p)) at uc
  have lr := count_room ho (Nat.le_max_left H J) room
  have ur := count_room hp (Nat.le_max_right H J) room
  have ep : 1 ≤ (2:ℕ)^(H-o) := by
    have h : 0<(2:ℕ)^(H-o) := by positivity
    omega
  have gapfn := fun (g : ℕ) (gap : 3^p*2^H+g ≤ 3^o*2^J ∨ 3^o*2^J+g ≤ 3^p*2^H) =>
    DirectIndependentClockCore.carry_gap hc hb l u lc uc lr ur gap ep
  have ratios := gapfn 0 (by omega)
  change 2*(3^p*2^H) ≤ 3*(3^o*2^J) ∧ 2*(3^o*2^J) ≤ 3*(3^p*2^H) ∧ _ at ratios
  rcases lt_trichotomy H J with h|h|h
  · have hg := gap_ordered h ho hp (by simpa only [max_eq_right h.le] using sep) ratios.2.1 ratios.1 (by
      intro g hg
      rcases (gapfn g (hg.elim Or.inr Or.inl)).2.2 with h|h
      · right
        simpa only [show 10*3^p*3^o=10*3^o*3^p by ring] using h
      · left
        simpa only [show 10*3^p*3^o=10*3^o*3^p by ring] using h)
    rw [max_eq_right h.le] at head
    exact False.elim ((not_lt_of_ge hg) head)
  · refine ⟨h,?_⟩
    change o=p
    rw [←h] at ratios
    exact equal_counts_of_ratio ratios.1 ratios.2.1
  · have hg := gap_ordered h hp ho (by simpa only [max_eq_left h.le] using sep) ratios.1 ratios.2.1 (fun g hg => (gapfn g hg).2.2)
    rw [max_eq_left h.le] at head
    exact False.elim ((not_lt_of_ge hg) head)

private theorem pure_pow_head (t : ℕ) : (2:ℕ)^(41*(812+66*t)-1)<(parent t)^41 := by
  let a := 812+66*t
  let X := (2:ℕ)^a
  let B := parent t
  have hX : 3072 ≤ X := by
    have hp := exp_le 2 12 a (by decide) (by dsimp [a];omega)
    exact (by decide : 3072 ≤ (2:ℕ)^12).trans hp
  have hB : B+12=X := by dsimp only [B,parent,X,a] at *;omega
  have hm : 255*X ≤ 256*B := by omega
  have hp := base_le hm 41
  rw [mul_pow,mul_pow] at hp
  have hstrict : (2:ℕ)^327*X^41 < 255^41*X^41 :=
    Nat.mul_lt_mul_of_pos_right (by decide +kernel) (by dsimp [X];positivity)
  have hcancel : (2:ℕ)^327*X^41 < 2^327*(2*B^41) := calc
    _ < _ := hstrict
    _ ≤ 256^41*B^41 := hp
    _ = _ := by
      rw [show (256:ℕ)^41=(2:ℕ)^328 by decide +kernel,
        show (2:ℕ)^328=2^327*2 by rw [show 328=327+1 by decide,pow_succ]]
      ring
  have hdouble : X^41<2*B^41 := by
    by_contra! hn
    exact (not_lt_of_ge (Nat.mul_le_mul_left ((2:ℕ)^327) hn)) hcancel
  have hpow : X^41=2*(2:ℕ)^(41*a-1) := by
    dsimp only [X]
    rw [←pow_mul,show a*41=41*a-1+1 by dsimp [a];omega,pow_succ]
    ring
  rw [hpow] at hdouble
  change (2:ℕ)^(41*a-1)<B^41
  omega

/-- Relative synchronization for the pure grade, conditional only on explicit
integer separation of the indicated powers. -/
theorem pure_sync {t H J C L : ℕ} (hc : 0<C)
    (hm : max H J ≤ 1384+564*t/5)
    (sep : Separated (max H J) L)
    (h : 41*L+24*max H J ≤ 41*(812+66*t)-1)
    (lo : shortcutStep^[H] C=parent t)
    (hi : shortcutStep^[J] (9*C-1)=9*parent t-1) :
    H=J ∧ shortcutOddCount H C=shortcutOddCount J (9*C-1) := by
  let M := max H J
  have hB : 4 ≤ parent t := by
    have hsmall := exp_le 2 4 (812+66*t) (by decide) (by omega)
    unfold parent
    norm_num at hsmall ⊢
    omega
  have hr := DirectCountSensitiveBalance.pure_balance_headroom t (M+4) (by dsimp [M];omega)
  rw [pow_add (3:ℕ),pow_add (2:ℕ)] at hr
  have hr' : 81*3^M < 16*(2^M*(parent t+1)) := by
    norm_num at hr
    nlinarith only [hr]
  have hs : 64*(parent t+1) ≤ 81*parent t := by omega
  have hk := Nat.mul_le_mul_left (2^M) hs
  have room : 4*3^M ≤ 2^M*parent t := by nlinarith only [hr',hk]
  have head : (2:ℕ)^(41*L+24*M)<(parent t)^41 :=
    (exp_le 2 _ _ (by decide) h).trans_lt (pure_pow_head t)
  exact sync hc (by omega) lo hi room sep head

/-- Within the explicit separation wedge, independent raw contacts with
a strict power-of-two shrink have an exact finite atom-and-lift criterion.
This is conditional on separation, not existence of an atom. -/
theorem pure_atom_iff {t H J C d L : ℕ}
    (hm : max H J ≤ 1384+564*t/5)
    (sep : Separated (max H J) L)
    (h : 41*L+24*max H J ≤ 41*(812+66*t)-1)
    (ss : ∀ o : ℕ, o≤H → 3^o≤2^(H+d) →
      (2:ℕ)^(H+d)≤2^L*(2^(H+d)-3^o)) :
    (0<C ∧ 2^d*C<parent t ∧ shortcutStep^[H] C=parent t ∧
      shortcutStep^[J] (9*C-1)=9*parent t-1) ↔
    H=J ∧ ∃ o r x z : ℕ, Atom H o r x ∧ C=r+2^H*z ∧
      parent t=x+3^o*z ∧ (2:ℕ)^(H+d)<3^o := by
  constructor
  · rintro ⟨hc,hs,lo,hi⟩
    obtain ⟨hHJ,hbal⟩ := pure_sync hc hm sep h lo hi
    subst J
    have hdpos : 0<(2:ℕ)^d := by positivity
    have hCB : C<parent t := by
      have hle := Nat.mul_le_mul_right C (show 1 ≤ (2:ℕ)^d by omega)
      rw [Nat.one_mul] at hle
      exact hle.trans_lt hs
    obtain ⟨o,r,x,z,a,hC,hB⟩ := PureDirectAtomNecessity.extract_atom hCB lo hi hbal
    have hh : (2:ℕ)^(41*L+24*H)<(parent t)^41 := by
      rw [max_self] at h
      exact (exp_le 2 _ _ (by decide) h).trans_lt (pure_pow_head t)
    have he := (DirectRelativeGapShrink.shrink_iff lo (by omega) hh
      (ss (shortcutOddCount H C) (shortcutOddCount_le H C))).1 hs
    rw [hC,shortcutOddCount_add_pow,a.clo] at he
    exact ⟨rfl,o,r,x,z,a,hC,hB,he⟩
  · rintro ⟨heq,o,r,x,z,a,hC,hB,hs⟩
    subst J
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
    have he : (2:ℕ)^(H+d)<3^shortcutOddCount H C := by rwa [hC,shortcutOddCount_add_pow,a.clo]
    exact ⟨hc,DirectPreimageShrinkSlope.sufficient lo hb he,lo,hi⟩

#print axioms sync
#print axioms pure_sync
#print axioms pure_atom_iff
end CollatzConjecture.DirectRelativeGapSync
