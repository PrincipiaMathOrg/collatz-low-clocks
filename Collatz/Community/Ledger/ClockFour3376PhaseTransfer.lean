import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Ledger.GapTwoDyadicAdaptive

namespace CollatzConjecture.ClockFour3376PhaseTransfer
open Function
set_option maxHeartbeats 400000

private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h x : ℕ) :
    P x ↔ P (shortcutStep^[h] x) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem word (a h p b s t : ℕ)
    (v : shortcutStep^[h] a=b) (m : shortcutSlope h a=p) :
    shortcutStep^[h] (a+2^h*(s*t))=b+(p*s)*t := by
  rw [shortcutIterate_add_pow,v,m,Nat.mul_assoc]

private theorem reject {n m k a : ℕ} (dv : k ∣ m) (bad : n%k≠a%k) : n%m≠a := by
  intro eq
  exact bad ((Nat.mod_mod_of_dvd n dv).symm.trans (congrArg (fun x => x%k) eq))

private theorem light {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {n : ℕ} (d : n%8=4) (a : n%4782969≠1) (b : n%4782969≠4782952) : W n ≤ n := by
  have ext : extendedTriplingWeight n=n := by
    unfold extendedTriplingWeight
    rw [ite_eq_right (reject (k:=8) (by decide) (by rw [d]; decide) : n%8192≠2031),
        ite_eq_right (reject (k:=8) (by decide) (by rw [d]; decide) : n%16≠1),
        ite_eq_right a,
        ite_eq_right b,
        ite_eq_right (reject (k:=8) (by decide) (by rw [d]; decide) : n%1099511627776≠1099511627759),
        ite_eq_right (reject (k:=8) (by decide) (by rw [d]; decide) : n%1099511627776≠1099511627768),
        ite_eq_right (reject (k:=8) (by decide) (by rw [d]; decide) : n%1099511627776≠1099511627775),
        ite_eq_right (reject (k:=8) (by decide) (by rw [d]; decide) : n%1099511627776≠0),one_mul]
  exact hw.2.2 n ext (Or.inl (by omega)) (by omega)



/-- The whole g4 frontier parent has one already-funded arm. The other
reaches the upper arm at C, for which 512C=729B+80. -/
theorem g4OriginalLabelGeometry {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (j : ℕ) (below : TriplingAgreementBelowWith W P (3376+4608*j)) :
    shortcutStep^[9] (3376+4608*j)=179+243*j ∧
    shortcutStep^[9] (9*(3376+4608*j)-1)=9*(4807+6561*j)-1 ∧
    shortcutStep^[2] (79+108*j)=179+243*j ∧
    (P (3376+4608*j) ↔ P 1) ∧
    ((P (3376+4608*j) ↔ P (9*(3376+4608*j)-1)) ↔
      (P (9*(4807+6561*j)-1) ↔ P 1)) := by
  have aa : shortcutStep^[9] (3376+4608*j)=179+243*j := by
    simpa only [← Nat.mul_assoc,Nat.reducePow,Nat.reduceMul] using
      word 3376 9 27 179 9 j (by decide) (by decide)
  have bb : shortcutStep^[9] (30383+41472*j)=43262+59049*j := by
    simpa only [← Nat.mul_assoc,Nat.reducePow,Nat.reduceMul] using
      word 30383 9 729 43262 81 j (by decide) (by decide)
  have cc : shortcutStep^[2] (79+108*j)=179+243*j := by
    simpa only [← Nat.mul_assoc,Nat.reducePow,Nat.reduceMul] using
      word 79 2 9 179 27 j (by decide) (by decide)
  have rank := (extendedTriplingWeight_ge (3376+4608*j)).trans (hw.1 _)
  have fee : 38*(79+108*j)<3376+4608*j := by clear * -;omega
  have start := TriplingInitialInterval38.initial_interval hp hw below
    (by clear * -;omega : 0<79+108*j) (fee.trans_le rank)
  have la := label hp 9 (3376+4608*j)
  have lb := label hp 9 (30383+41472*j)
  have lc := label hp 2 (79+108*j)
  rw [aa] at la
  rw [bb] at lb
  rw [cc] at lc
  rw [show 9*(3376+4608*j)-1=30383+41472*j by clear * -;omega,
      show 9*(4807+6561*j)-1=43262+59049*j by clear * -;omega]
  have first := la.trans (lc.symm.trans start)
  exact ⟨aa,bb,cc,first,(iff_congr first lb).trans (Iff.intro Iff.symm Iff.symm)⟩

private theorem affineLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (x s h y r j : ℕ) (a : shortcutStep^[h] x = y)
    (b : 2^h*(s/2^h)=s) (c : shortcutSlope h x*(s/2^h)=r) :
    P (x+s*j) ↔ P (y+r*j) := by
  have w := word x h (shortcutSlope h x) y (s/2^h) j a rfl
  rw [← Nat.mul_assoc,b,c] at w
  simpa only [w] using label hp h (x+s*j)

private theorem pay {P : ℕ → Prop} {W : ℕ → ℕ} {B c n z : ℕ}
    (hp : ∀ x,P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    (below : TriplingAgreementBelowWith W P B)
    (lc : W c ≤ c) (pc : c < B) (hc : 0<c) (adm : c%9=1)
    (hn : 0<n) (pn : 38*n<B) (l : P c ↔ P n) (r : P (9*c-1) ↔ P z) :
    P z ↔ P 1 := by
  have rank := (extendedTriplingWeight_ge B).trans (hw.1 _)
  have gate := below c hc adm (lc.trans_lt (pc.trans_le rank))
  have donor := TriplingInitialInterval38.initial_interval hp hw below hn (pn.trans_le rank)
  exact r.symm.trans (gate.symm.trans (l.trans donor))

private theorem standard {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x,P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (ordinary : (1684+7776*j)%4782969≠4782952)
    (below : TriplingAgreementBelowWith W P (7984+36864*j)) : P (5683+26244*j) ↔ P 1 := by
  have lw := light hw (n:=(1684+7776*j)) (by clear * -;omega)
    (by clear * -;omega) ordinary
  apply pay hp hw below lw (by clear * -;omega) (by clear * -;omega) (by clear * -;omega)
    (n:=(158+729*j)) (by clear * -;omega) (by clear * -;omega)
  · exact affineLabel hp 1684 7776 5 158 729 j (by decide) (by decide) (by decide)
  · rw [show 9*(1684+7776*j)-1=(15155+69984*j) by clear * -;omega]
    exact (affineLabel hp 15155 69984 4 8525 39366 j (by decide) (by decide) (by decide)).trans
      (affineLabel hp 5683 26244 1 8525 39366 j (by decide) (by decide) (by decide)).symm

private theorem charged {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x,P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (294772528+725594112*j)) : P (209852707+516560652*j) ↔ P 1 := by
  have lw := light hw (n:=(155271124+382205952*j)) (by clear * -;omega)
    (by clear * -;omega) (by clear * -;omega)
  apply pay hp hw below lw (by clear * -;omega) (by clear * -;omega) (by clear * -;omega)
    (n:=(6141095+15116544*j)) (by clear * -;omega) (by clear * -;omega)
  · exact (affineLabel hp 155271124 382205952 16 15544649 38263752 j (by decide) (by decide) (by decide)).trans
      (affineLabel hp 6141095 15116544 5 15544649 38263752 j (by decide) (by decide) (by decide)).symm
  · rw [show 9*(155271124+382205952*j)-1=(1397440115+3439853568*j) by clear * -;omega]
    exact affineLabel hp 1397440115 3439853568 17 209852707 516560652 j (by decide) (by decide) (by decide)

/-- On the entire divisible-by-eight tail the earlier grade has a paid
source at the original parent. The second chart covers the full ternary
surcharge of the first gate. -/
theorem earlierSource {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    (k : ℕ) (div : 8 ∣ 4807+6561*k)
    (below : TriplingAgreementBelowWith W P (3376+4608*k)) :
    P ((4807+6561*k)/2-1) ↔ P 1 := by
  obtain ⟨a,ha⟩ := div
  by_cases heavy : (712+972*k)%4782969=4782952
  · have hk : k=63969+157464*(k/157464) := by omega
    have b : 3376+4608*k=294772528+725594112*(k/157464) := by omega
    have z : (4807+6561*k)/2-1=209852707+516560652*(k/157464) := by omega
    rw [b] at below
    rw [z]
    exact charged hp hw _ below
  · have hk : k=1+8*(k/8) := by omega
    have b : 3376+4608*k=7984+36864*(k/8) := by omega
    have z : (4807+6561*k)/2-1=5683+26244*(k/8) := by omega
    rw [b] at below
    rw [z]
    exact standard hp hw _ (by omega) below

#print axioms earlierSource

private theorem quarter {P : ℕ → Prop} (hp : ∀ x,P x ↔ P (shortcutStep x)) (n : ℕ) :
    P (4*n) ↔ P n := by
  simpa only [zero_add,one_mul] using
    affineLabel hp 0 4 2 0 1 n (by decide) (by decide) (by decide)

private theorem switch {P : ℕ → Prop} {n y z : ℕ}
    (paid : P y ↔ P 1) (upper : P n ↔ P z) :
    (P n ↔ P 1) ↔ (P y ↔ P z) :=
  (iff_congr upper paid.symm).trans (Iff.intro Iff.symm Iff.symm)

/-- The quarter calculation uses the same ordinary gap-two normalization as
the private lemma `gapFold_phase_iff` in `TriplingPositiveTailFold`. -/
private theorem normalized {P : ℕ → Prop} {Q : Prop}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (q x : ℕ) (xq : q=3*x)
    (px : P (x-1) ↔ P 1) (top : Q ↔ (P (9*q-1) ↔ P 1)) :
    (q%4=1 → let y:=q/4
      (P y ↔ P 1) ∧ (Q ↔ (P y ↔ P (9*y+2)))) ∧
    (q%4=3 → let y:=(q/3)/4
      (P y ↔ P 1) ∧ (Q ↔ (P y ↔ P (81*y+20)))) := by
  constructor
  · intro ph
    let y:=q/4
    have eq : q=4*y+1 := by dsimp [y];omega
    have f := adaptive_free_phase hp (show x%4=3 by omega)
    rw [←xq] at f
    have lq : q-1=4*y := by omega
    have rq : 9*q-1=4*(9*y+2) := by omega
    have got : P y ↔ P 1 := (quarter hp y).symm.trans (by rw [← lq];exact f.symm.trans px)
    exact ⟨got,top.trans (switch got (by rw [rq];exact quarter hp (9*y+2)))⟩
  · intro ph
    let y:=(q/3)/4
    have eq : x=4*y+1 := by dsimp [y];omega
    have lq : x-1=4*y := by omega
    have got : P y ↔ P 1 := (quarter hp y).symm.trans (by rw [←lq];exact px)
    have f := adaptive_free_phase hp (show (9*q)%4=3 by omega)
    have rq : 3*(9*q)-1=4*(81*y+20) := by omega
    rw [rq] at f
    exact ⟨got,top.trans (switch got (f.trans (quarter hp (81*y+20))))⟩

/-- At every binary depth h≥3 and for every odd cofactor t, the original
parent comparison reduces to one or two iterations of y ↦ 9y+2. The
lower endpoint in either case has its label paid at the original rank. -/
theorem g4OriginalTwoSigns {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (k h t : ℕ) (hh : 3≤h) (ht : Odd t) (shape : 4807+6561*k=2^h*t)
    (below : TriplingAgreementBelowWith W P (3376+4608*k)) :
    let B := 3376+4608*k
    let q := 3^h*t
    (P (3^(h-1)*t-1) ↔ P 1) ∧
    (q%4=1 → let y:=q/4
      (P y ↔ P 1) ∧ ((P B ↔ P (9*B-1)) ↔ (P y ↔ P (9*y+2)))) ∧
    (q%4=3 → let y:=(q/3)/4
      (P y ↔ P 1) ∧ ((P B ↔ P (9*B-1)) ↔ (P y ↔ P (81*y+20)))) := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (show h≠0 by omega)
  subst h
  dsimp only
  let x := 3^r*t
  let q := 3^(r+1)*t
  have xq : q=3*x := by dsimp [q,x];rw [pow_succ'];ring
  have cc : 4807+6561*k=2*(2^r*t) := by rw [shape,pow_succ'];ring
  have div : 8 ∣ 4807+6561*k := by
    rw [shape]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hh) _
  have paid := earlierSource hp hw k div below
  have small := label hp r (2^r*t-1)
  have ss := adaptive_odd_shift r t ht.pos
  rw [ss] at small
  rw [show (4807+6561*k)/2=2^r*t by clear * - cc;omega] at paid
  have px : P (x-1) ↔ P 1 := small.symm.trans paid
  obtain ⟨_,_,_,_,physical⟩ := g4OriginalLabelGeometry hp hw k below
  have ur := label hp (r+1) (2^(r+1)*(9*t)-1)
  have rr := adaptive_odd_shift (r+1) (9*t) (Nat.mul_pos (by decide) ht.pos)
  rw [rr] at ur
  have uu : 9*(4807+6561*k)=2^(r+1)*(9*t) := by rw [cc,pow_succ'];ring
  have vv : 3^(r+1)*(9*t)=9*q := by dsimp [q];ring
  rw [←uu,vv] at ur
  exact ⟨px,normalized hp q x xq px (physical.trans (iff_congr ur Iff.rfl))⟩

#print axioms g4OriginalTwoSigns

end CollatzConjecture.ClockFour3376PhaseTransfer
