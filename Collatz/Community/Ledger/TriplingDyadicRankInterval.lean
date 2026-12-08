import Collatz.Ledger.TriplingIntervalRoute
import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Community.Ledger.TriplingCrossClockSignedFold

namespace CollatzConjecture.TriplingDyadicRankInterval
open TriplingAffineRoute TriplingDescentWords
open private checked checked_sound fits fits_sound avoids avoids_sound from Collatz.Ledger.TriplingIntervalRoute
open TriplingInitialInterval38
open private part0 from Collatz.Community.Ledger.TriplingInitialInterval38

/-- The two admitted depth-24/38, clock-13, phase-two progressions at 10 modulo 3^15. -/
def selected (n : ℕ) : Bool :=
  n%3944197523094110208 == 461902534219399168 ||
  n%64621732218373901647872 == 5732780294471415758848

def weight (base : ℕ → ℕ) (n : ℕ) : ℕ := if selected n then max (base n) (5*n) else base n

private theorem selected_dvd {n : ℕ} (h : selected n=true) : 512∣n := by
  simp only [selected,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with h|h
  · have z:=congrArg (fun a : ℕ => a%512) h
    rw [Nat.mod_mod_of_dvd _ (by decide : 512∣3944197523094110208)] at z
    exact Nat.dvd_of_mod_eq_zero z
  · have z:=congrArg (fun a : ℕ => a%512) h
    rw [Nat.mod_mod_of_dvd _ (by decide : 512∣64621732218373901647872)] at z
    exact Nat.dvd_of_mod_eq_zero z

private def check (a s F : ℕ) (w : List ℕ) : Bool :=
  checked (fun x => light x && avoids x 512 0 && fits a s F 1 x) a s w

private abbrev ok' (t : Tree) (a s : ℕ) := accepts check 38 t a s = true
private theorem b2 {x y : Tree} {a s : ℕ} (l : ok' x a (2*s)) (r : ok' y (a+s) (2*s)) :
    ok' (.two x y) a s := Bool.and_eq_true_iff.mpr ⟨l,r⟩
private theorem b3 {x y z : Tree} {a s : ℕ} (l : ok' x a (3*s))
    (m : ok' y (a+s) (3*s)) (r : ok' z (a+2*s) (3*s)) :
    ok' (.three x y z) a s := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨l,m⟩,r⟩
open private part1 part5 part7 part11 part12 part13 part14 part15 part17 part19 part20 part21 part22 part27 part28 part29 part30 part31 part32 part33 part39 part40 part41 part44 part45 part46 part47 part48 part50 part52 part53 part54 part55 part58 part59 part60 part62 part63 part66 part69 part71 part72 part73 part74 part75 part77 part79 part80 part81 part83 part87 part89 part90 part91 part93 part94 part97 part98 part99 part101 part102 part105 part107 part108 part110 part111 part112 part114 part116 part117 part118 part119 part120 from Collatz.Community.Ledger.TriplingInitialInterval38

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
set_option Elab.async false
private theorem p1 : ok' part1 2 2 := by decide +kernel
private theorem p5 : ok' part5 3 16 := by decide +kernel
private theorem p7 : ok' part7 11 48 := by decide +kernel
private theorem p11 : ok' part11 27 864 := by decide +kernel
private theorem p12 : ok' part12 315 864 := by decide +kernel
private theorem p13 : ok' part13 603 864 := by decide +kernel
private theorem p14 : ok' part14 171 288 := by decide +kernel
private theorem p15 : ok' part15 75 144 := by decide +kernel
private theorem p17 : ok' part17 123 432 := by decide +kernel
private theorem p19 : ok' part19 267 864 := by decide +kernel
private theorem p20 : ok' part20 699 864 := by decide +kernel
private theorem p21 : ok' part21 411 432 := by decide +kernel
private theorem p22 : ok' part22 43 48 := by decide +kernel
private theorem p27 : ok' part27 7 432 := by decide +kernel
private theorem p28 : ok' part28 151 432 := by decide +kernel
private theorem p29 : ok' part29 295 432 := by decide +kernel
private theorem p30 : ok' part30 55 144 := by decide +kernel
private theorem p31 : ok' part31 103 144 := by decide +kernel
private theorem p32 : ok' part32 23 48 := by decide +kernel
private theorem p33 : ok' part33 39 48 := by decide +kernel
private theorem p39 : ok' part39 15 2592 := by decide +kernel
private theorem p40 : ok' part40 879 2592 := by decide +kernel
private theorem p41 : ok' part41 1743 2592 := by decide +kernel
private theorem p44 : ok' part44 303 5184 := by decide +kernel
private theorem p45 : ok' part45 2031 5184 := by decide +kernel
private theorem p46 : ok' part46 3759 5184 := by decide +kernel
private theorem p47 : ok' part47 1167 1728 := by decide +kernel
private theorem p48 : ok' part48 591 864 := by decide +kernel
private theorem p50 : ok' part50 159 864 := by decide +kernel
private theorem p52 : ok' part52 447 2592 := by decide +kernel
private theorem p53 : ok' part53 1311 2592 := by decide +kernel
private theorem p54 : ok' part54 2175 2592 := by decide +kernel
private theorem p55 : ok' part55 735 864 := by decide +kernel
private theorem p58 : ok' part58 63 1296 := by decide +kernel
private theorem p59 : ok' part59 495 1296 := by decide +kernel
private theorem p60 : ok' part60 927 1296 := by decide +kernel
private theorem p62 : ok' part62 207 864 := by decide +kernel
private theorem p63 : ok' part63 639 864 := by decide +kernel
private theorem p66 : ok' part66 351 2592 := by decide +kernel
private theorem p69 : ok' part69 1215 10368 := by decide +kernel
private theorem p71 : ok' part71 6399 20736 := by decide +kernel
private theorem p72 : ok' part72 16767 20736 := by decide +kernel
private theorem p73 : ok' part73 3807 5184 := by decide +kernel
private theorem p74 : ok' part74 2079 2592 := by decide +kernel
private theorem p75 : ok' part75 783 864 := by decide +kernel
private theorem p77 : ok' part77 111 288 := by decide +kernel
private theorem p79 : ok' part79 255 864 := by decide +kernel
private theorem p80 : ok' part80 543 864 := by decide +kernel
private theorem p81 : ok' part81 831 864 := by decide +kernel
private theorem p83 : ok' part83 31 144 := by decide +kernel
private theorem p87 : ok' part87 79 2592 := by decide +kernel
private theorem p89 : ok' part89 1375 5184 := by decide +kernel
private theorem p90 : ok' part90 3967 5184 := by decide +kernel
private theorem p91 : ok' part91 511 1296 := by decide +kernel
private theorem p93 : ok' part93 943 2592 := by decide +kernel
private theorem p94 : ok' part94 2239 2592 := by decide +kernel
private theorem p97 : ok' part97 223 2592 := by decide +kernel
private theorem p98 : ok' part98 1519 2592 := by decide +kernel
private theorem p99 : ok' part99 655 1296 := by decide +kernel
private theorem p101 : ok' part101 1087 2592 := by decide +kernel
private theorem p102 : ok' part102 2383 2592 := by decide +kernel
private theorem p105 : ok' part105 367 2592 := by decide +kernel
private theorem p107 : ok' part107 1663 5184 := by decide +kernel
private theorem p108 : ok' part108 4255 5184 := by decide +kernel
private theorem p110 : ok' part110 799 2592 := by decide +kernel
private theorem p111 : ok' part111 2095 2592 := by decide +kernel
private theorem p112 : ok' part112 1231 1296 := by decide +kernel
private theorem p114 : ok' part114 127 432 := by decide +kernel
private theorem p116 : ok' part116 271 864 := by decide +kernel
private theorem p117 : ok' part117 703 864 := by decide +kernel
private theorem p118 : ok' part118 415 432 := by decide +kernel
private theorem p119 : ok' part119 47 48 := by decide +kernel
private theorem p120 : ok' part120 5 4 := by decide +kernel
private theorem checked_cover : ok' part0 2 1 := (b2 p1 (b2 (b2 (b2 p5 (b3 p7 (b3 (b2 (b3 p11 p12 p13) p14) p15 (b3 p17 (b2 p19 p20) p21)) p22)) (b2 (b3 (b3 (b3 p27 p28 p29) p30 p31) p32 p33) (b3 (b3 (b2 (b3 (b3 p39 p40 p41) (b2 (b3 p44 p45 p46) p47) p48) (b3 p50 (b3 p52 p53 p54) p55)) (b3 (b3 p58 p59 p60) (b2 p62 p63) (b2 (b3 p66 (b2 (b2 p69 (b2 p71 p72)) p73) p74) p75)) (b2 p77 (b3 p79 p80 p81))) (b3 p83 (b3 (b3 (b2 p87 (b2 p89 p90)) p91 (b2 p93 p94)) (b3 (b2 p97 p98) p99 (b2 p101 p102)) (b3 (b2 p105 (b2 p107 p108)) (b2 p110 p111) p112)) (b3 p114 (b2 p116 p117) p118)) p119))) p120))

/-- The only pointwise price bound needed by the amended interval certificate. -/
def GatePrices (V : ℕ → ℕ) : Prop :=
  ∀ (x : Form) (k : ℕ), light x=true → value x k % 512 ≠ 0 → V (value x k) ≤ value x k

/-- The multiplier 38 survives any rank with the stated prices off the multiples of 512. -/
theorem initial_interval {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (oracle : GatePrices V) {B n : ℕ}
    (below : TriplingAgreementBelowWith V P B) (hn : 0<n) (price : 38*n<V B) :
    P n ↔ P 1 := by
  apply initial_segment_of_integer_descent (N:=n) _ _ hn (le_refl n)
  intro z hz hzn
  obtain ⟨a,s,k,w,eqn,pass⟩ := covers_tree part0 2 1 (z-2) checked_cover
  have heq : z=a+s*k := by clear * - hz eqn; omega
  rw [heq]
  apply checked_sound hp _ pass
  intro c hc hm hr
  simp only [Bool.and_eq_true] at hr
  have cheap := oracle c k hr.1.1 (avoids_sound hr.1.2 k)
  have bound : value c k ≤ 38*(a+s*k) := by simpa using fits_sound k hr.2
  exact below _ hc hm (cheap.trans_lt (bound.trans_lt (by rw [← heq]; clear * - hzn price; omega)))

/-- Lifting a compatible baseline only on the two selected progressions preserves these prices. -/
theorem prices {base : ℕ → ℕ} (hb : TriplingRaisedWeightCompatible base) : GatePrices (weight base) := by
  intro x k lightx modx
  have nsel : selected (value x k)=false := by
    cases eqn : selected (value x k) with
    | false => rfl
    | true => exact False.elim (modx (Nat.mod_eq_zero_of_dvd (selected_dvd eqn)))
  simpa [weight,nsel] using light_sound hb lightx k

private theorem labels {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {a b i : ℕ} (f : shortcutStep^[i] a=b) : P a ↔ P b := by
  subst b
  induction i with
  | zero => rfl
  | succ n ih => exact ih.trans (by simpa only [Function.iterate_succ_apply'] using hp (shortcutStep^[n] a))

/-- A factor five in phase two, or ten in phase three, pays the signed fold at clock 13. -/
theorem high_depth {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (oracle : GatePrices V) {d D u v : ℕ}
    (hd : 9≤d) (phase : (D=d+2 ∧ 5*(2^d*u)≤V (2^d*u)) ∨
      (D=d+3 ∧ 10*(2^d*u)≤V (2^d*u))) (oddv : Odd v) (physical : 3^D*u=1+2^13*v)
    (below : TriplingAgreementBelowWith V P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have hu : 0<u := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at physical; omega
  let h:=D-5
  have de : D=h+5 := by dsimp [h];rcases phase with ⟨e,_⟩|⟨e,_⟩ <;> clear * - hd e <;> omega
  have fold := TriplingCrossClockSignedFold.signedSite hp TriplingCrossClockSignedFold.clock13
    (h:=h) hu oddv (de ▸ physical)
  have up := triplingUpperHalving_upperLabel hp hu (by decide : 2≤13)
    (phase.imp And.left And.left) physical
  have pow : 512≤2^d := (by decide : 512≤2^9).trans (Nat.pow_le_pow_right (by decide) hd)
  have lowCost : 38*u<V (2^d*u) := by
    have := Nat.mul_le_mul_right u pow
    rcases phase with ⟨_,fee⟩|⟨_,fee⟩ <;> clear * - hu this fee <;> omega
  have ds : 1≤h := by dsimp [h];rcases phase with ⟨e,_⟩|⟨e,_⟩ <;> clear * - hd e <;> omega
  have hpos : 2≤2^h := (by decide : 2≤2^1).trans (Nat.pow_le_pow_right (by decide) ds)
  have pos : 0<2^h*u-1 := by
    have hh := Nat.mul_le_mul_right u hpos
    clear * - hu hh
    omega
  have highCost : 38*(2^h*u-1)<V (2^d*u) := by
    rcases phase with ⟨e,fee⟩|⟨e,fee⟩
    · have eqn : d=h+3 := by clear * - e de; omega
      have eqp : 2^d*u=8*(2^h*u) := by rw [eqn,pow_add];ring
      rw [eqp] at fee ⊢
      clear * - fee pos
      omega
    · have eqn : d=h+2 := by clear * - e de; omega
      have eqp : 2^d*u=4*(2^h*u) := by rw [eqn,pow_add];ring
      rw [eqp] at fee ⊢
      clear * - fee pos
      omega
  exact (labels hp (shortcutFork_halvings d u)).trans ((initial_interval hp oracle below hu lowCost).trans
    ((initial_interval hp oracle below pos highCost).symm.trans (fold.trans up.symm)))
open private walk walk_label from Collatz.Ledger.TriplingIntervalRoute

def checkInterval (a s F den : ℕ) (w : List ℕ) : Bool :=
  let small (fee : ℕ) (x : Form) := decide (fee*x.1 < F*a ∧ fee*x.2 ≤ F*s)
  match walk (fun x => light x && avoids x 512 0 && small 1 x) (a,s) w with
  | none => false
  | some x => decide (0<x.1) && small den x

theorem route_sound {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ→ℕ} (oracle : GatePrices W) {B a s F den : ℕ} {w : List ℕ}
    (pass : checkInterval a s F den w=true) (k : ℕ)
    (budget : F*(a+s*k) ≤ W B) (below : TriplingAgreementBelowWith W P B) :
    ∃ y, 0<y ∧ den*y<F*(a+s*k) ∧ (P (a+s*k) ↔ P y) := by
  let small (fee : ℕ) (x : Form) := decide (fee*x.1 < F*a ∧ fee*x.2 ≤ F*s)
  have bound {fee : ℕ} {x : Form} (h : small fee x=true) : fee*value x k < F*(a+s*k) := by
    obtain ⟨base,slope⟩ := of_decide_eq_true h
    dsimp [value]; nlinarith only [base,Nat.mul_le_mul_right k slope]
  let pay (x : Form) := light x && avoids x 512 0 && small 1 x
  change (match walk pay (a,s) w with | none => false | some x => decide (0<x.1) && small den x)=true at pass
  cases path : walk pay (a,s) w with
  | none => simp [path] at pass
  | some x =>
    simp only [path,Bool.and_eq_true,decide_eq_true_eq] at pass
    refine ⟨value x k,by dsimp [value]; have := pass.1; omega,bound pass.2,?_⟩
    apply walk_label hp _ w (a,s) x path
    intro c hc hm paid
    obtain ⟨free,size⟩ := Bool.and_eq_true_iff.mp paid
    have strict : value c k < F*(a+s*k) := by simpa using bound size
    exact below _ hc hm ((oracle c k (Bool.and_eq_true_iff.mp free).1 (avoids_sound (Bool.and_eq_true_iff.mp free).2 k)).trans_lt (strict.trans_le budget))

/-- Lift the baseline rank on all multiples of 512. -/
def weight152 (base : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n%512=0 then max (base n) (152*n) else base n

theorem weight152_bounds {base : ℕ → ℕ} (hb : TriplingRaisedWeightCompatible base) (n : ℕ) :
    base n ≤ weight152 base n ∧ weight152 base n ≤ 2^20*n := by
  by_cases hm : n%512=0
  · rw [weight152,ite_eq_left hm]
    exact ⟨le_max_left _ _,max_le (hb.2.1 n) (Nat.mul_le_mul_right n (by decide))⟩
  · rw [weight152,ite_eq_right hm]
    exact ⟨le_rfl,hb.2.1 n⟩

theorem weight152_prices {base : ℕ → ℕ} (hb : TriplingRaisedWeightCompatible base) :
    GatePrices (weight152 base) := by
  intro x k lightx off
  simpa [weight152,off] using light_sound hb lightx k

/-- Agreement for every positive parent divisible by 512 under induction at the lifted rank. -/
theorem all_high {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {B : ℕ} (pos : 0<B) (dvd : 512∣B)
    (below : TriplingAgreementBelowWith (weight152 base) P B) :
    P B ↔ P (9*B-1) := by
  have oracle := weight152_prices hb
  have big : 152*B≤weight152 base B := by
    simp [weight152,Nat.mod_eq_zero_of_dvd dvd]
  have low := initial_interval hp oracle below pos (show 38*B<weight152 base B by clear * - big pos; omega)
  have high := initial_interval hp oracle below (show 0<4*B-1 by omega)
    (show 38*(4*B-1)<weight152 base B by omega)
  have odd1 : ¬Even (4*B-1) := by rw [Nat.not_even_iff_odd,Nat.odd_iff];omega
  have odd2 : ¬Even (6*B-1) := by rw [Nat.not_even_iff_odd,Nat.odd_iff];omega
  have s1 : shortcutStep (4*B-1)=6*B-1 := by rw [shortcutStep,ite_eq_right odd1];omega
  have s2 : shortcutStep (6*B-1)=9*B-1 := by rw [shortcutStep,ite_eq_right odd2];omega
  have a := hp (4*B-1)
  have b := hp (6*B-1)
  rw [s1] at a
  rw [s2] at b
  exact low.trans (high.symm.trans (a.trans b))
private theorem binary {d u v r : ℕ} (oddv : Odd v)
    (physical : 3^(d+2)*u=1+2^13*v) (valid : (3^(d+2)*r)%16384=8193) :
    u≡r [MOD 16384] := by
  obtain ⟨t,ht⟩:=oddv
  apply Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 16384 3).pow_right (d+2))
  change (3^(d+2)*u)%16384=(3^(d+2)*r)%16384
  rw [valid,physical,ht]
  clear * - t
  omega

private theorem selected_of_shape {d u v : ℕ} (row : d=24 ∨ d=38)
    (ternary : (2^d*u)%3^15=10) (oddv : Odd v) (physical : 3^(d+2)*u=1+2^13*v) :
    selected (2^d*u)=true := by
  rcases row with rfl|rfl
  · have ub := binary (r:=10329) oddv physical (by decide)
    change u%16384=10329 at ub
    have mod2 : 2^24*u≡461902534219399168 [MOD 274877906944] := by
      change (16777216*u)%274877906944=173291864064
      have e := Nat.mod_add_div u 16384
      clear * - ub e
      omega
    have mod3 : 2^24*u≡461902534219399168 [MOD 3^15] := ternary
    have h := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 274877906944 (3^15))).mp ⟨mod2,mod3⟩
    change (2^24*u)%3944197523094110208=461902534219399168 at h
    exact Bool.or_eq_true_iff.mpr (Or.inl (beq_iff_eq.mpr h))
  · have ub := binary (r:=15329) oddv physical (by decide)
    change u%16384=15329 at ub
    have mod2 : 2^38*u≡5732780294471415758848 [MOD 4503599627370496] := by
      change (274877906944*u)%4503599627370496=4213603435544576
      have e := Nat.mod_add_div u 16384
      clear * - ub e
      omega
    have mod3 : 2^38*u≡5732780294471415758848 [MOD 3^15] := ternary
    have h := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 4503599627370496 (3^15))).mp ⟨mod2,mod3⟩
    change (2^38*u)%64621732218373901647872=5732780294471415758848 at h
    exact Bool.or_eq_true_iff.mpr (Or.inr (beq_iff_eq.mpr h))

/-- The factor-five raise closes the full two charged progressions under induction at that rank. -/
theorem agreement {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {d u v : ℕ} (row : d=24 ∨ d=38) (ternary : (2^d*u)%3^15=10)
    (oddv : Odd v) (physical : 3^(d+2)*u=1+2^13*v)
    (below : TriplingAgreementBelowWith (weight base) P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  apply high_depth hp (prices hb) (by rcases row with rfl|rfl <;> decide) (Or.inl ⟨rfl,?_⟩) oddv physical below
  simp [weight,selected_of_shape row ternary oddv physical]

#print axioms initial_interval
#print axioms route_sound
#print axioms weight152_prices
#print axioms weight152_bounds
#print axioms all_high
#print axioms high_depth
#print axioms agreement
end CollatzConjecture.TriplingDyadicRankInterval
