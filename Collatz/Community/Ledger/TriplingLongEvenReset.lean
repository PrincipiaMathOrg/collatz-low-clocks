import Collatz.Community.Ledger.TriplingTiedDepthZeroOddTail
import Collatz.Ledger.TriplingClockThirtyFourEarlyShallow

namespace CollatzConjecture.TriplingLongEvenReset
open Function

private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {h x y : ℕ} (hit : shortcutStep^[h] x = y) : P x ↔ P y := by
  subst y
  induction h generalizing x with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply]; exact (hp x).trans ih

private theorem halve {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (n s : ℕ) :
    P (3*(1+2^(n+1)*s)-1) ↔ P (1+2^n*(3*s)) := by
  have eqn : 3*(1+2^(n+1)*s)-1=2*(1+2^n*(3*s)) := by
    have h : 3*(1+2^(n+1)*s)=1+2*(1+2^n*(3*s)) := by rw [pow_succ]; ring
    omega
  rw [eqn]
  exact label hp (shortcutFork_halvings 1 (1+2^n*(3*s)))

private theorem light {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) (m s : ℕ)
    (hm : 3 ≤ m) : W (19+8192*(3^m*s)) ≤ 19+8192*(3^m*s) := by
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hm
  let c := 19+8192*(3^m*s)
  have tri : c%27=19 := by
    have eqn : 3^m*s=27*(3^a*s) := by rw [ha,pow_add]; ring
    dsimp [c]; rw [eqn]; omega
  have bin : c%16=3 := by dsimp [c]; omega
  have base : extendedTriplingWeight c=c := by unfold extendedTriplingWeight; split_ifs <;> omega
  exact hw.2.2 c base (Or.inl (by omega)) (by omega)

/-- The two reset parities give explicit prices at the original rank. -/
theorem paid_of_price {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (B q k s : ℕ) (hs : Odd s) (shape : q=1+2^k*s)
    (price : (∃ d, k=2*d+1 ∧ 38*(3^d*s)<W B) ∨
      (∃ m, 3 ≤ m ∧ k=2*(m+5) ∧ 19+8192*(3^m*s)<W B))
    (below : TriplingAgreementBelowWith W P B) : P (3*q-1) ↔ P 1 := by
  subst q
  rcases price with ⟨d,rfl,fee⟩ | ⟨m,hm,rfl,fee⟩
  · have phase := triplingRationalBridgePhase hp (n:=2*d) (E:=1) (i:=d) hs (by omega)
    rw [show (2*d)%2=0 by omega] at phase
    simp only [pow_one,triplingMixedPhaseLabel,ite_true] at phase
    exact (halve hp (2*d) s).trans (phase.trans
      (TriplingInitialInterval38.initial_interval hp hw below (Nat.mul_pos (by positivity) hs.pos) fee))
  · have hf := halve hp (2*m+9) s
    rw [show 2*(m+5)=2*m+9+1 by omega]
    have phase := triplingRationalBridgePhase hp (n:=2*m+9) (E:=1) (i:=m+4) hs (by omega)
    rw [show (2*m+9)%2=1 by omega] at phase
    simp only [pow_one,triplingMixedPhaseLabel,one_ne_zero,ite_false] at phase
    have edge := triplingPositive_nineteenShortBridge hp (m:=m) (v:=s) (by omega) hs
      ((light hw m s hm).trans_lt fee) below
    have donor := TriplingInitialInterval38.initial_interval hp hw below
      (n:=3^(m+4)*s) (Nat.mul_pos (by positivity) hs.pos)
      (show 38*(3^(m+4)*s)<W B by
        rw [show 3^(m+4)*s=81*(3^m*s) by rw [pow_add]; ring]; omega)
    exact hf.trans (phase.trans (edge.symm.trans donor))

private theorem scaled (L H D f a b : ℕ)
    (base : L*3^(H+D)≤12*2^(H+2*D+f)) :
    L*3^((H+2*a)+(D+3*a+b))≤12*2^((H+2*a)+2*(D+3*a+b)+f) := by
  rw [show (H+2*a)+(D+3*a+b)=(H+D)+5*a+b by omega,
    show (H+2*a)+2*(D+3*a+b)+f=(H+2*D+f)+8*a+2*b by omega]
  simp only [pow_add,pow_mul]
  simpa only [Nat.mul_assoc,pow_add,pow_mul] using
    Nat.mul_le_mul (Nat.mul_le_mul base (Nat.pow_le_pow_left (by decide : 3^5≤2^8) a))
      (Nat.pow_le_pow_left (by decide : 3≤2^2) b)

private theorem mass (h d f : ℕ) (hh : 40≤h) (hf : f≤1) (run : 3*h≤2*d+f) :
    (if f=0 then 34 else 38)*3^(h+d)≤12*2^(h+(2*d+f)) := by
  let a := (h-40)/2
  have go (H D : ℕ) (he : h=H+2*a) (dd : D+3*a≤d)
      (base : (if f=0 then 34 else 38)*3^(H+D)≤12*2^(H+2*D+f)) :
      (if f=0 then 34 else 38)*3^(h+d)≤12*2^(h+(2*d+f)) := by
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le dd
    simpa only [he,hb,Nat.add_assoc] using scaled _ H D f a b base
  by_cases even : h%2=0
  · have he : h=40+2*a := by dsimp [a]; omega
    rcases (show f=0 ∨ f=1 by omega) with rfl|rfl
    · exact go 40 60 he (by omega) (by decide +kernel)
    · exact go 40 60 he (by omega) (by decide +kernel)
  · have he : h=41+2*a := by dsimp [a]; omega
    rcases (show f=0 ∨ f=1 by omega) with rfl|rfl
    · exact go 41 62 he (by omega) (by decide +kernel)
    · exact go 41 61 he (by omega) (by decide +kernel)

private theorem budget (h d f v s : ℕ) (hh : 40≤h) (hf : f≤1)
    (run : 3*h≤2*d+f) (shape : 3^h*v=1+2^(2*d+f)*s) :
    (if f=0 then 34 else 38)*(3^d*s)≤12*(2^h*v) := by
  have bound := Nat.mul_le_mul_right v (mass h d f hh hf run)
  rw [pow_add 3,pow_add 2] at bound
  let L := if f=0 then 34 else 38
  change L*(3^h*3^d)*v≤12*(2^h*2^(2*d+f))*v at bound
  have cut : L*3^d*(1+2^(2*d+f)*s)≤2^(2*d+f)*(12*(2^h*v)) := by
    rw [←shape]
    convert bound using 1 <;> ring
  have reach : 2^(2*d+f)*(L*(3^d*s))≤2^(2*d+f)*(12*(2^h*v)) := by
    calc
      _ = L*3^d*(2^(2*d+f)*s) := by ring
      _ ≤ L*3^d*(1+2^(2*d+f)*s) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := cut
  exact Nat.le_of_mul_le_mul_left reach (by positivity)

/-- Two additional reset steps lower the original mass budget from twelve to nine. -/
private theorem resetBudgetNine (h d f v s : ℕ) (hh : 40 ≤ h) (hf : f ≤ 1)
    (run : 3*h+2 ≤ 2*d+f) (reset : 3^h*v=1+2^(2*d+f)*s) :
    (if f=0 then 34 else 38)*(3^d*s) ≤ 9*(2^h*v) := by
  obtain ⟨e,rfl⟩ : ∃ e : ℕ, d=e+1 := ⟨d-1, by omega⟩
  have reset' : 3^h*v=1+2^(2*e+f)*(4*s) := by
    rw [reset, show 2*(e+1)+f=2*e+f+2 by omega, pow_add]
    ring
  have H := budget h e f v (4*s) hh hf (by omega) reset'
  rw [show 3^e*(4*s)=4*(3^e*s) by ring] at H
  rw [show 3^(e+1)*s=3*(3^e*s) by rw [pow_succ]; ring]
  split_ifs at H ⊢ <;> omega

/-- The two physical arms reach consecutive crests. The upper crest has
reset cofactor s as an ordinary descendant at the same original rank. -/
private theorem fork_of_price {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (B K h v k s m : ℕ) (hv : 0<v) (hh : 1≤h) (shape : K=2^h*v)
    (lower : shortcutStep^[m] B=2*K-1) (upper : shortcutStep^[m] (9*B-1)=6*K-4)
    (reset : 3^h*v=1+2^k*s) (hs : Odd s)
    (price : (∃ d, k=2*d+1 ∧ 38*(3^d*s)<W B) ∨
      (∃ e, 3 ≤ e ∧ k=2*(e+5) ∧ 19+8192*(3^e*s)<W B))
    (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9*B-1) := by
  have top := paid_of_price hp hw B (3^h*v) k s hs reset price below
  have fee : 38*s<W B := by
    rcases price with ⟨d,_,hd⟩ | ⟨e,_,_,he⟩
    · have le : s≤3^d*s := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    · have le : s≤3^e*s := Nat.le_mul_of_pos_left _ (by positivity)
      omega
  have tiny := TriplingInitialInterval38.initial_interval hp hw below hs.pos fee
  obtain ⟨g,rfl⟩ : ∃ g : ℕ, h=g+1 := ⟨h-1,by omega⟩
  have a : shortcutStep^[g+2] (2*K-1)=3*(3^(g+1)*v)-1 := by
    rw [show 2*K=2^(g+2)*v by rw [shape]; simp only [pow_succ]; ring]
    rw [adaptive_odd_shift (g+2) v hv,pow_succ (3:ℕ) (g+1)]
    congr 1
    ring
  have factor : 6*K-4=4*(2^g*(3*v)-1) := by
    rw [shape,pow_succ]
    have p : 0 < 2^g*(3*v) := Nat.mul_pos (by positivity) (by omega)
    have e : 6*(2^g*2*v)=4*(2^g*(3*v)) := by ring
    omega
  have b : shortcutStep^[g+2] (6*K-4)=2^k*s := by
    have half : shortcutStep^[2] (4*(2^g*(3*v)-1))=2^g*(3*v)-1 := shortcutFork_halvings 2 _
    rw [iterate_add_apply,factor,half,adaptive_odd_shift g (3*v) (by omega)]
    rw [show 3^g*(3*v)=3^(g+1)*v by rw [pow_succ]; ring,reset]
    omega
  exact (label hp lower).trans ((label hp a).trans (top.trans
    (((label hp upper).trans ((label hp b).trans
      ((label hp (shortcutFork_halvings k s)).trans tiny))).symm)))

private theorem physical_fork {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (j t h v k s rank : ℕ) (hj : 2≤j) (hh : 1≤h) (large : 16≤k)
    (K : 1+3^(j+1)*t=2^h*v) (reset : 3^h*v=1+2^k*s) (hs : Odd s)
    (room : 19+rank<W (3+16*4^j*t))
    (budgeted : ∀ d f, f≤1 → k=2*d+f → (if f=0 then 34 else 38)*(3^d*s)≤rank)
    (below : TriplingAgreementBelowWith W P (3+16*4^j*t)) :
    P (3+16*4^j*t) ↔ P (9*(3+16*4^j*t)-1) := by
  let B := 3+16*4^j*t
  have price : (∃ d, k=2*d+1 ∧ 38*(3^d*s)<W B) ∨
      (∃ m, 3 ≤ m ∧ k=2*(m+5) ∧ 19+8192*(3^m*s)<W B) := by
    let d:=k/2
    by_cases odd : k%2=1
    · have kk : k=2*d+1 := by dsimp [d]; omega
      have H := budgeted d 1 (by decide) kk
      simp only [one_ne_zero,ite_false] at H
      exact Or.inl ⟨d,kk,by dsimp [B]; omega⟩
    · have kk : k=2*d+0 := by dsimp [d]; omega
      have H := budgeted d 0 (by decide) kk
      simp only [ite_true] at H
      let m:=d-5
      have dd : d=m+5 := by dsimp [m]; omega
      rw [show 3^d*s=243*(3^m*s) by rw [dd,pow_add]; ring] at H
      exact Or.inr ⟨m,by dsimp [m]; omega,by omega,by dsimp [B]; omega⟩
  obtain ⟨lo,hi,_⟩ := TriplingTiedDepthZeroOddTail.orbits j (2*t) hj
  rw [show 8*4^j*(2*t)=16*4^j*t by ring,
      show 3^(j+1)*(2*t)=2*(3^(j+1)*t) by ring] at lo hi
  have lv : 1+2*(3^(j+1)*t)=2*(1+3^(j+1)*t)-1 := by omega
  have uv : 3*(1+2*(3^(j+1)*t))-1=6*(1+3^(j+1)*t)-4 := by omega
  rw [lv] at lo
  rw [uv] at hi
  have hv : 0<v := by by_contra! z; rw [show v=0 by omega,mul_zero] at K; omega
  exact fork_of_price hp hw B _ h v k s _ hv hh K lo hi reset hs price below

/-- At every width-ten depth from forty, a reset of length at least three times
that depth pays both original arms for every admitted cofactor. -/
theorem width_ten_agreement {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (t h v k s : ℕ) (ht : Odd t) (adm : (3+1024*t)%9=1) (hh : 40≤h)
    (K : 1+81*t=2^h*v) (reset : 3^h*v=1+2^k*s) (hs : Odd s) (run : 3*h≤k)
    (below : TriplingAgreementBelowWith W P (3+1024*t)) :
    P (3+1024*t) ↔ P (9*(3+1024*t)-1) := by
  apply physical_fork hp hw 3 t h v k s (12*(2^h*v)) (by decide) (by omega) (by omega)
    K reset hs _ _ below
  · apply lt_of_lt_of_le _ ((extendedTriplingWeight_ge _).trans (hw.1 _))
    change 19+12*(2^h*v)<3+1024*t
    rw [←K]
    have pos := ht.pos
    omega
  · intro d f hf he
    exact budget h d f v s hh hf (by omega) (he ▸ reset)

/-- At width eight, two additional reset steps pay both original arms. -/
theorem width_eight_agreement {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (t h v k s : ℕ) (adm : (3+256*t)%9=1) (hh : 40≤h)
    (K : 1+27*t=2^h*v) (reset : 3^h*v=1+2^k*s) (hs : Odd s) (run : 3*h+2≤k)
    (below : TriplingAgreementBelowWith W P (3+256*t)) :
    P (3+256*t) ↔ P (9*(3+256*t)-1) := by
  apply physical_fork hp hw 2 t h v k s (9*(2^h*v)) (by decide) (by omega) (by omega)
    K reset hs _ _ below
  · apply lt_of_lt_of_le _ ((extendedTriplingWeight_ge _).trans (hw.1 _))
    change 19+9*(2^h*v)<3+256*t
    rw [←K]
    omega
  · intro d f hf he
    exact resetBudgetNine h d f v s hh hf (by omega) (he ▸ reset)

end CollatzConjecture.TriplingLongEvenReset

#print axioms CollatzConjecture.TriplingLongEvenReset.paid_of_price
#print axioms CollatzConjecture.TriplingLongEvenReset.width_ten_agreement
#print axioms CollatzConjecture.TriplingLongEvenReset.width_eight_agreement

namespace CollatzConjecture.TriplingLongEvenReset
open Function

private theorem sixShiftedPrice (h v k s R : ℕ) (hh : 40 ≤ h) (run : 3*h ≤ k)
    (reset : 3^h*v=1+2^k*s) (room : 19+2^h*v < R) :
    (∃ d, k-6=2*d+1 ∧ 38*(3^d*s)<R) ∨
    (∃ m, 3 ≤ m ∧ k-6=2*(m+5) ∧ 19+8192*(3^m*s)<R) := by
  by_cases parity : k%2=1
  · let d := (k-7)/2
    have he : k=2*(d+3)+1 := by dsimp [d]; omega
    have fee := budget h (d+3) 1 v s hh (by decide) (he ▸ run) (he ▸ reset)
    simp only [one_ne_zero,ite_false] at fee
    rw [show 3^(d+3)*s=27*(3^d*s) by rw [pow_add]; ring] at fee
    exact Or.inl ⟨d,by omega,by omega⟩
  · let m := (k-16)/2
    have he : k=2*(m+8)+0 := by dsimp [m]; omega
    have fee := budget h (m+8) 0 v s hh (by decide) (he ▸ run) (he ▸ reset)
    simp only [ite_true] at fee
    rw [show 3^(m+8)*s=6561*(3^m*s) by rw [pow_add]; ring] at fee
    exact Or.inr ⟨m,by dsimp [m]; omega,by omega,by omega⟩

/-- On the long-reset width-six family the original budget pays the center of
the gap-two comparison reached by the upper arm. -/
theorem width_six_center {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (t h v k s : ℕ) (hh : 40 ≤ h) (shape : 2+18*t=2^h*v)
    (reset : 3^h*v=1+2^k*s) (hs : Odd s) (run : 3*h ≤ k)
    (below : TriplingAgreementBelowWith W P (3+64*t)) :
    let z := 27*((2+18*t)/32)-1
    (P z ↔ P 1) ∧ ((P (3+64*t) ↔ P (9*(3+64*t)-1)) ↔ (P z ↔ P (9*z+2))) := by
  let B := 3+64*t
  let X := 2+18*t
  let z := 27*(X/32)-1
  change (P z ↔ P 1) ∧ ((P B ↔ P (9*B-1)) ↔ (P z ↔ P (9*z+2)))
  have hv : 0<v := by by_contra! hz; rw [show v=0 by omega,mul_zero] at shape; omega
  have big : 2^40 ≤ 2^h*v :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hh).trans (Nat.le_mul_of_pos_right _ hv)
  have room : 19+2^h*v < W B := by
    apply lt_of_lt_of_le _ ((extendedTriplingWeight_ge B).trans (hw.1 B))
    dsimp [B]; norm_num at big; omega
  have fee := sixShiftedPrice h v k s (W B) hh run reset room
  let w := 2^(k-6)*s
  have top := paid_of_price hp hw B (1+w) (k-6) s hs rfl fee below
  have tiny : P s ↔ P 1 := by
    apply TriplingInitialInterval38.initial_interval hp hw below hs.pos
    change 38*s<W B
    rcases fee with ⟨d,_,hd⟩ | ⟨m,_,_,hm⟩
    · have := Nat.le_mul_of_pos_left s (by positivity : 0<3^d); omega
    · have := Nat.le_mul_of_pos_left s (by positivity : 0<3^m); omega
  obtain ⟨a,ha⟩ : ∃ a : ℕ, h=a+5 := ⟨h-5,by omega⟩
  have bin : X=32*(2^a*v) := by dsimp [X]; rw [shape,ha,pow_add]; ring
  have Z : z=2^a*(27*v)-1 := by dsimp [z]; rw [bin,Nat.mul_div_cancel_left _ (by decide)]; ring_nf
  have tre : 9*(3^a*(27*v))=1+64*w := by
    rw [←show 3^h*v=9*(3^a*(27*v)) by rw [ha,pow_add]; ring,reset]
    have ex : 2^k=2^(k-6)*64 := by
      conv_lhs => rw [show k=(k-6)+6 by omega,pow_add]
      rfl
    dsimp [w]; rw [ex]; ring
  let n := w/9
  have wn : w=8+9*n := by dsimp [n]; omega
  have site : 3^a*(27*v)-1=56+2^6*n := by omega
  have six : shortcutStep^[6] (3^a*(27*v)-1)=3*(1+w)-1 := by
    rw [site,shortcutIterate_add_pow,show shortcutStep^[6] 56=26 by decide,
      show shortcutSlope 6 56=27 by decide]; omega
  have center : P z ↔ P 1 := by
    rw [Z]
    exact (label hp (adaptive_odd_shift a (27*v) (by omega))).trans ((label hp six).trans top)
  have lower : shortcutStep^[5] B=X-1 := by
    rw [show B=3+2^5*(2*t) by dsimp [B]; ring,shortcutIterate_add_pow,
      show shortcutStep^[5] 3=1 by decide,show shortcutSlope 5 3=9 by decide]; dsimp [X]; omega
  have upper : shortcutStep^[5] (9*B-1)=9*X-10 := by
    rw [show 9*B-1=26+2^5*(18*t) by dsimp [B]; omega,shortcutIterate_add_pow,
      show shortcutStep^[5] 26=8 by decide,show shortcutSlope 5 26=9 by decide]; dsimp [X]; omega
  have hit : shortcutStep^[5] (9*X-10)=9*z+2 := by
    let m := 2^a*v-1
    have phys : X=32*(m+1) := by
      dsimp [m]
      rw [Nat.sub_add_cancel (show 0<2^a*v by positivity)]
      exact bin
    rw [show 9*X-10=278+2^5*(9*m) by omega,shortcutIterate_add_pow,
      show shortcutStep^[5] 278=236 by decide,show shortcutSlope 5 278=27 by decide]
    dsimp [z]; rw [phys,Nat.mul_div_cancel_left _ (by decide)]; omega
  have lowPaid : P B ↔ P 1 := by
    have l := label hp (adaptive_odd_shift h v hv)
    rw [←shape,reset] at l
    exact (label hp lower).trans (l.trans (by simpa using (label hp (shortcutFork_halvings k s)).trans tiny))
  exact ⟨center,iff_congr (lowPaid.trans center.symm) ((label hp upper).trans (label hp hit))⟩

end CollatzConjecture.TriplingLongEvenReset

#print axioms CollatzConjecture.TriplingLongEvenReset.width_six_center
