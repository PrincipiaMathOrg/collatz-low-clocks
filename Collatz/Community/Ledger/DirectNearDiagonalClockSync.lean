import Collatz.Community.Ledger.DirectIndependentClockSync

namespace CollatzConjecture.DirectNearDiagonalClockSync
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

private theorem scaled_gap {g r n : ℕ} (hr : 0<r) :
    g*2^r+g ≤ g*3^n ∨ g*3^n+g ≤ g*2^r := by
  have hne : (2:ℕ)^r≠3^n := by
    obtain ⟨j,hj⟩ : ∃ j,r=j+1 := ⟨r-1,by omega⟩
    have he : Even ((2:ℕ)^r) := by rw [hj,pow_succ];exact ⟨2^j,by ring⟩
    have ho : Odd ((3:ℕ)^n) := (by decide : Odd (3:ℕ)).pow
    intro heq
    exact (Nat.not_even_iff.mpr (Nat.odd_iff.mp ho)) (heq ▸ he)
  rcases lt_or_gt_of_ne hne with h|h
  · left
    have hh := Nat.mul_le_mul_left g (show (2:ℕ)^r+1 ≤ 3^n by omega)
    simpa only [Nat.mul_add,Nat.mul_one] using hh
  · right
    have hh := Nat.mul_le_mul_left g (show (3:ℕ)^n+1 ≤ 2^r by omega)
    simpa only [Nat.mul_add,Nat.mul_one] using hh

private theorem ordered_gap_power_sharp {m v r n B : ℕ} (hv : v ≤ m) (hr : 0<r)
    (hn : 0<n) (ratio : 3^n ≤ 2^(r+1))
    (gap : 9*B*2^(v+n) ≤ 10*3^(v+n)*2^r) :
    B^65 ≤ (2:ℕ)^(39*v+89*r+34) := by
  let w := v+n
  have hg : (9*B*2^w)^65 ≤ (10*3^w*2^r)^65 := base_le gap 65
  simp only [mul_pow] at hg
  have h3 : ((3:ℕ)^w)^65 = (3^41)^w*3^(24*w) := by
    rw [←pow_mul,←pow_mul (3:ℕ) 41 w,←pow_add]
    congr 1
    omega
  have h3' : ((3:ℕ)^w)^65 ≤ (2^w)^65*3^(24*w) := by
    rw [h3]
    have h := base_le (by decide +kernel : (3:ℕ)^41 ≤ 2^65) w
    rw [←pow_mul (2:ℕ) 65 w,show 65*w=w*65 by omega,pow_mul (2:ℕ)] at h
    exact Nat.mul_le_mul_right _ h
  have hcancel : 9^65*B^65*(2^w)^65 ≤ (10^65*3^(24*w)*(2^r)^65)*(2^w)^65 := calc
    _ ≤ 10^65*(3^w)^65*(2^r)^65 := hg
    _ ≤ 10^65*((2^w)^65*3^(24*w))*(2^r)^65 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3')
    _ = _ := by ring
  have hB := cancel_le (by positivity : 0<((2:ℕ)^w)^65) hcancel
  have hv' : (3:ℕ)^(24*v) ≤ 2^(39*v) := by
    rw [pow_mul,pow_mul]
    exact base_le (by decide +kernel) v
  have hn' : (3:ℕ)^(24*n) ≤ 2^(24*(r+1)) := by
    rw [show 24*n=n*24 by omega,show 24*(r+1)=(r+1)*24 by omega,pow_mul,pow_mul]
    exact base_le ratio 24
  have hw' : (3:ℕ)^(24*w) ≤ 2^(39*v+24*(r+1)) := by
    rw [show 24*w=24*v+24*n by dsimp [w];omega,pow_add,pow_add]
    exact Nat.mul_le_mul hv' hn'
  have hpow : 10^65*3^(24*w)*(2^r)^65 ≤ (9:ℕ)^65*2^(39*v+89*r+34) := calc
    _ ≤ (9^65*2^10)*2^(39*v+24*(r+1))*(2^r)^65 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide +kernel) hw')
    _ = 9^65*2^(39*v+89*r+34) := by
      rw [←pow_mul (2:ℕ) r 65]
      calc
        _ = 9^65*(2^10*2^(39*v+24*(r+1))*2^(r*65)) := by ring
        _ = _ := by rw [←pow_add,←pow_add];congr 2;omega
  have hb := hB.trans hpow
  rw [show (9:ℕ)^65*B^65=B^65*9^65 by ring,show (9:ℕ)^65*2^(39*v+89*r+34)=2^(39*v+89*r+34)*9^65 by ring] at hb
  exact cancel_le (by positivity) hb

private theorem ordered_finish {m v r n B : ℕ} (hv : v ≤ m) (hr : 0<r)
    (hn : 0<n) (ratio : 2*(3:ℕ)^n ≤ 3*2^r)
    (gap : 9*(2^m*3^v)*B ≤ 10*3^(v+n)*3^v*2^(m+r-(v+n)) ∨
           9*(2^m*3^v)*B ≤ 10*3^(v+n)*3^v*2^(m-v)) :
    B^65 ≤ (2:ℕ)^(39*m+89*r+34) := by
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
  have hgap : (9*B*2^w)*g ≤ (10*3^w*2^r)*g := by
    rcases gap with h|h
    · change 9*g*B ≤ 10*3^w*3^v*2^(m+r-w) at h
      calc
        _ = (9*g*B)*2^w := by ring
        _ ≤ (10*3^w*3^v*2^(m+r-w))*2^w := Nat.mul_le_mul_right _ h
        _ = 10*(3^w*3^v*2^(m+r-w)*2^w) := by ring
        _ = _ := by rw [he];ring
    · change 9*g*B ≤ 10*3^w*3^v*2^(m-v) at h
      calc
        _ = (9*g*B)*2^w := by ring
        _ ≤ (10*3^w*3^v*2^(m-v))*2^w := Nat.mul_le_mul_right _ h
        _ = 10*(3^w*3^v*2^(m-v)*2^w) := by ring
        _ ≤ 10*((3^w*2^r)*g) := Nat.mul_le_mul_left _ hf
        _ = _ := by ring
  have hh := ordered_gap_power_sharp hv hr hn hratio (cancel_le (by dsimp [g];positivity) hgap)
  exact hh.trans (exp_le 2 _ _ (by decide) (by omega))

private theorem gap_ordered {H J o p B : ℕ} (hj : J<H) (hp : p ≤ J)
    (ratio1 : 2*(3^p*2^H) ≤ 3*(3^o*2^J))
    (ratio2 : 2*(3^o*2^J) ≤ 3*(3^p*2^H))
    (calcgap : ∀ g : ℕ, (3^p*2^H+g ≤ 3^o*2^J ∨ 3^o*2^J+g ≤ 3^p*2^H) →
      (9*g*B ≤ 10*3^o*3^p*2^(H-o) ∨ 9*g*B ≤ 10*3^o*3^p*2^(J-p))) :
    B^65 ≤ (2:ℕ)^(39*H+50*(H-J)+34) := by
  have hop := more_odds hj ratio1
  let r := H-J
  let n := o-p
  let g := (2:ℕ)^J*3^p
  have hH : H=J+r := by dsimp [r];omega
  have ho : o=p+n := by dsimp [n];omega
  have hr : 0<r := by dsimp [r];omega
  have hn : 0<n := by dsimp [n];omega
  have huA : 3^p*2^H=g*2^r := by rw [hH,pow_add];unfold g;ring
  have hsD : 3^o*2^J=g*3^n := by rw [ho,pow_add];unfold g;ring
  have hg := scaled_gap (g:=g) (n:=n) hr
  rw [←huA,←hsD] at hg
  have hbound := calcgap g hg
  rw [huA,hsD] at ratio2
  have hratio : (2*3^n)*g ≤ (3*2^r)*g := by
    calc
      _ = 2*(g*3^n) := by ring
      _ ≤ 3*(g*2^r) := ratio2
      _ = _ := by ring
  have hgpos : 0<g := by dsimp [g];positivity
  have hb := ordered_finish hp hr hn (cancel_le hgpos hratio) (by
    rw [←hH,←ho]
    exact hbound)
  have heq : 39*J+89*r+34=39*H+50*(H-J)+34 := by dsimp [r];omega
  rwa [heq] at hb

/-- Two actual direct contacts in the count-sensitive clock wedge
cannot use different clocks. No shrink premise is needed. -/
theorem sync {H J B C : ℕ} (hc : 0<C) (hb : 0<B)
    (lo : shortcutStep^[H] C=B)
    (hi : shortcutStep^[J] (9*C-1)=9*B-1)
    (room : 4*3^(max H J) ≤ 2^(max H J)*B)
    (head : (2:ℕ)^(39*max H J+50*(max H J-min H J)+34)<B^65) :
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
  · have hg := gap_ordered h ho ratios.2.1 ratios.1 (by
      intro g hg
      rcases (gapfn g (hg.elim Or.inr Or.inl)).2.2 with h|h
      · right
        simpa only [show 10*3^p*3^o=10*3^o*3^p by ring] using h
      · left
        simpa only [show 10*3^p*3^o=10*3^o*3^p by ring] using h)
    rw [max_eq_right h.le,min_eq_left h.le] at head
    exact False.elim ((not_lt_of_ge hg) head)
  · refine ⟨h,?_⟩
    change o=p
    rw [←h] at ratios
    exact equal_counts_of_ratio ratios.1 ratios.2.1
  · have hg := gap_ordered h hp ratios.1 ratios.2.1 (fun g hg => (gapfn g hg).2.2)
    rw [max_eq_left h.le,min_eq_right h.le] at head
    exact False.elim ((not_lt_of_ge hg) head)

private theorem pure_pow_head (t : ℕ) : (2:ℕ)^(65*(812+66*t)-1)<(parent t)^65 := by
  let a := 812+66*t
  let X := (2:ℕ)^a
  let B := parent t
  have hX : 3072 ≤ X := by
    have hp := exp_le 2 12 a (by decide) (by dsimp [a];omega)
    exact (by decide : 3072 ≤ (2:ℕ)^12).trans hp
  have hB : B+12=X := by dsimp only [B,parent,X,a] at *;omega
  have hm : 255*X ≤ 256*B := by omega
  have hp := base_le hm 65
  rw [mul_pow,mul_pow] at hp
  have hstrict : (2:ℕ)^519*X^65 < 255^65*X^65 :=
    Nat.mul_lt_mul_of_pos_right (by decide +kernel) (by dsimp [X];positivity)
  have hcancel : (2:ℕ)^519*X^65 < 2^519*(2*B^65) := calc
    _ < _ := hstrict
    _ ≤ 256^65*B^65 := hp
    _ = _ := by
      rw [show (256:ℕ)^65=(2:ℕ)^520 by decide +kernel,
        show (2:ℕ)^520=2^519*2 by rw [show 520=519+1 by decide,pow_succ]]
      ring
  have hdouble : X^65<2*B^65 := by
    by_contra! hn
    exact (not_lt_of_ge (Nat.mul_le_mul_left ((2:ℕ)^519) hn)) hcancel
  have hpow : X^65=2*(2:ℕ)^(65*a-1) := by
    dsimp only [X]
    rw [←pow_mul,show a*65=65*a-1+1 by dsimp [a];omega,pow_succ]
    ring
  rw [hpow] at hdouble
  change (2:ℕ)^(65*a-1)<B^65
  omega

/-- Near-diagonal synchronization for the pure grade. The count-sensitive
headroom is checked at M+4; the gap weighted exponent retains the shorter clock. -/
theorem pure_sync {t H J C : ℕ} (hc : 0<C)
    (hm : max H J ≤ 1384+564*t/5)
    (h : 39*max H J+50*(max H J-min H J)+34 ≤ 65*(812+66*t)-1)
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
  have head : (2:ℕ)^(39*M+50*(M-min H J)+34)<(parent t)^65 :=
    (exp_le 2 _ _ (by decide) h).trans_lt (pure_pow_head t)
  exact sync hc (by omega) lo hi room head

#print axioms sync
#print axioms pure_sync
end CollatzConjecture.DirectNearDiagonalClockSync
