import Collatz.Community.Ledger.Row314TwoDonorCuts
import Collatz.Community.Ledger.TwoHelperBook

namespace CollatzConjecture.Row314OrientedBook

open ThreeLowPairRank (Q)
open TwoHelperBook (B D E row)
open Row314OwnOneFullGradeTable (grade)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314TariffBottom (parent)
open private labels from Collatz.Community.Ledger.TwoHelperPath
set_option exponentiation.threshold 2048
set_option maxRecDepth 20000

/-- The three orbit contacts let any two comparisons determine the third. -/
theorem rotate {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b d e : ℕ} {a c : Bool} (path : TwoHelperPath.Path b d e a c) :
    (Q P d → Q P e → Q P b) ∧ (Q P b → Q P e → Q P d) ∧ (Q P b → Q P d → Q P e) := by
  obtain ⟨left,mid,right⟩ := path
  have x := labels inv left
  have y := labels inv mid
  have z := labels inv right
  cases a <;> cases c <;> simp [TwoHelperPath.limb,ThreeLowPairRank.Q] at x y z ⊢ <;> tauto

def Eligible (n : ℕ) : Prop := n%576=82 ∨ (n%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised n)

private theorem rows : ∀ i : Fin 46, let r := row i
    ((r.b%576=82 ∧ r.bs%576=0) ∨ (r.b%2304=2098 ∧ r.bs%2304=0)) ∧
    RebookedCrossedCuts.separated r.b r.bs 6010930 9437184 ∧
    r.d%576=82 ∧ r.ds%576=0 ∧ r.e%576=82 ∧ r.es%576=0 ∧
    r.d<r.b ∧ r.ds≤r.bs ∧ r.e<r.b ∧ r.es≤r.bs ∧
    ((r.d<r.e ∧ r.ds≤r.es) ∨ (r.e<r.d ∧ r.es≤r.ds)) := by decide +kernel

private theorem afmod {x s m a : ℕ} (hx : x%m=a) (hs : s%m=0) (t : ℕ) :
    (x+s*t)%m=a := by
  simp only [Nat.add_mod,Nat.mul_mod,hs,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]
  exact hx

theorem domain (i : Fin 46) (t : ℕ) :
    Eligible (B i t) ∧ Eligible (D i t) ∧ Eligible (E i t) ∧
    D i t < B i t ∧ E i t < B i t ∧ D i t ≠ E i t := by
  obtain ⟨b,sep,d,ds,e,es,db,dsb,eb,esb,de⟩ := rows i
  refine ⟨?_,Or.inl (afmod d ds t),Or.inl (afmod e es t),
    (TwoHelperPath.affine_lt_iff ..).2 ⟨db,dsb⟩ t,
    (TwoHelperPath.affine_lt_iff ..).2 ⟨eb,esb⟩ t,?_⟩
  · rcases b with ⟨x,s⟩ | ⟨x,s⟩
    · exact Or.inl (afmod x s t)
    have five : B i t % 2304=2098 := afmod x s t
    have special := RebookedCrossedCuts.excludes sep t
    change B i t % 9437184 ≠ 6010930 at special
    exact Or.inr ⟨five,by unfold Row314OwnThreeFourFive.Raised; omega⟩
  · rcases de with h | h
    · exact ((TwoHelperPath.affine_lt_iff ..).2 h t).ne
    exact ((TwoHelperPath.affine_lt_iff ..).2 h t).ne'

private theorem dyadic_price (U : ℕ → Prop) {n : ℕ} (ok : Eligible n) :
    ∃ a : ℕ, Row314MiddleRaise.price U n = 2^a := by
  classical
  rcases ok with one | ⟨five,ordinary⟩
  · rw [Row314MiddleRaise.non_five (by omega),Row314MiddleRaise.old,
      Row314TwoFamilyPrice.off_six grade (by omega)]
    by_cases shield : Shield n
    · rw [Row314FlexiblePrice.at_low grade one shield]
      exact ⟨30,rfl⟩
    rw [Row314FlexiblePrice.at_grade grade one shield]
    exact ⟨_,rfl⟩
  by_cases hit : Row314MiddleRaise.Promoted U n
  · rw [Row314MiddleRaise.on hit]
    exact ⟨632,by decide +kernel⟩
  rw [Row314MiddleRaise.off hit,Row314MiddleRaise.old,Row314TwoFamilyPrice.off_six grade (by omega),
    Row314FlexiblePrice.at_not_one grade (by omega),Row314StratifiedPrice.price,ite_eq_left ⟨five,ordinary⟩]
  split_ifs
  · exact ⟨0,rfl⟩
  · exact ⟨65,rfl⟩
  · exact ⟨94,rfl⟩
  · exact ⟨632,by decide +kernel⟩

theorem dyadic_weight (U : ℕ → Prop) (L : ℕ) {n : ℕ} (ok : Eligible n) :
    ∃ a : ℕ, Row314MiddleRaise.weight U L n = 2^a*n := by
  obtain ⟨a,fee⟩ := dyadic_price U ok
  refine ⟨a,?_⟩
  have live : ThreeRow224Price.Live n := by
    rcases ok with h | ⟨h,_⟩
    · exact (show n=82+576*(n/576) by omega) ▸ Original54HeightOneRank.live _
    exact (show n=2098+2304*(n/2304) by omega) ▸ Original54CrossedRank.h2live _
  have row314 : n%288=82 := by rcases ok with h | ⟨h,_⟩ <;> omega
  change ThreeRow314Price.weight L (Row314MiddleRaise.price U) _ n=_
  rw [ThreeRow314Price.at_open314 live row314,fee]

private theorem no_extra {n m : ℕ} (hn : n%4=2) (hm : m%4=2) (k : ℕ) :
    n ≠ 2^(k+1)*m := by
  have even : 2*(m/2)=m := by omega
  have four : 2^(k+1)*m = 4*(2^k*(m/2)) := by
    calc
      _ = (2^k*2)*(2*(m/2)) := by rw [even,pow_succ]
      _ = _ := by ring
  omega

private theorem cancel {n m : ℕ} (hn : n%4=2) (hm : m%4=2) :
    ∀ a b : ℕ, 2^a*n=2^b*m → n=m := by
  intro a
  induction a with
  | zero =>
    intro b eq
    cases b with
    | zero => simpa using eq
    | succ b => exact False.elim (no_extra hn hm b (by simpa using eq))
  | succ a ih =>
    intro b eq
    cases b with
    | zero => exact False.elim (no_extra hm hn a (by simpa using eq.symm))
    | succ b =>
      apply ih b
      have eq' : (2^a*n)*2=(2^b*m)*2 := by
        simpa only [pow_succ, Nat.mul_right_comm] using eq
      omega

private theorem phase {n : ℕ} (h : Eligible n) : n%4=2 ∧ 0<n ∧ n%9=1 := by
  rcases h with h | ⟨h,_⟩ <;> omega

theorem weight_injective (U : ℕ → Prop) (L : ℕ) {n m : ℕ} (hn : Eligible n) (hm : Eligible m)
    (eq : Row314MiddleRaise.weight U L n=Row314MiddleRaise.weight U L m) : n=m := by
  obtain ⟨a,x⟩ := dyadic_weight U L hn
  obtain ⟨b,y⟩ := dyadic_weight U L hm
  exact cancel (phase hn).1 (phase hm).1 a b (x.symm.trans (eq.trans y))

def Winner (W : ℕ → ℕ) (b d e n : ℕ) : Prop :=
  (n=b ∧ W d<W b ∧ W e<W b) ∨ (n=d ∧ W b<W d ∧ W e<W d) ∨
  (n=e ∧ W b<W e ∧ W d<W e)

/-- Every triple has a strictly most expensive vertex at the actual rank. -/
theorem winner_exists (U : ℕ → Prop) (L : ℕ) (i : Fin 46) (t : ℕ) :
    ∃ n, Winner (Row314MiddleRaise.weight U L) (B i t) (D i t) (E i t) n := by
  let W := Row314MiddleRaise.weight U L
  obtain ⟨b,d,e,db,eb,de⟩ := domain i t
  have x : W (D i t) ≠ W (B i t) := fun q => db.ne (weight_injective U L d b q)
  have y : W (E i t) ≠ W (B i t) := fun q => eb.ne (weight_injective U L e b q)
  have z : W (D i t) ≠ W (E i t) := fun q => de (weight_injective U L d e q)
  change ∃ n, Winner W _ _ _ n
  by_cases bd : W (B i t)<W (D i t)
  · by_cases ed : W (E i t)<W (D i t)
    · exact ⟨_,Or.inr (Or.inl ⟨rfl,bd,ed⟩)⟩
    exact ⟨_,Or.inr (Or.inr ⟨rfl,by omega,by omega⟩)⟩
  by_cases be : W (B i t)<W (E i t)
  · exact ⟨_,Or.inr (Or.inr ⟨rfl,be,by omega⟩)⟩
  exact ⟨_,Or.inl ⟨rfl,by omega,by omega⟩⟩

def Cut (W : ℕ → ℕ) (h : ℕ) : Prop :=
  ∃ i : Fin 46, ∃ t, Winner W (B i t) (D i t) (E i t) (parent h)

theorem cut_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} {h : ℕ}
    (hit : Cut W h) : Row314TariffBottom.Goal W P h := by
  obtain ⟨i,t,win⟩ := hit
  obtain ⟨b,d,e,_⟩ := domain i t
  obtain ⟨norm,dr,er⟩ := rotate inv (TwoHelperBook.contacts i t)
  change TriplingAgreementBelowWith W P (parent h) → Q P (parent h)
  rcases win with ⟨eq,dl,el⟩ | ⟨eq,bl,el⟩ | ⟨eq,bl,dl⟩ <;> rw [eq] <;> intro below
  · exact norm (below _ (phase d).2.1 (phase d).2.2 dl) (below _ (phase e).2.1 (phase e).2.2 el)
  · exact dr (below _ (phase b).2.1 (phase b).2.2 bl) (below _ (phase e).2.1 (phase e).2.2 el)
  exact er (below _ (phase b).2.1 (phase b).2.2 bl) (below _ (phase d).2.1 (phase d).2.2 dl)

#print axioms rotate
#print axioms winner_exists
#print axioms cut_pay
end CollatzConjecture.Row314OrientedBook
