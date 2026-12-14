import Collatz.Ledger.MixedResiduesMore
import Collatz.Community.Ledger.Row314ShieldFloor

/-!
# Price-independent clock merger for promoted 127-image helpers

The orbit identity (`enter`, `strip`, `leave`, `merge`, `reroute`, `lift_window`,
`progression`) is @kelvinleung's local source `Floor127ClockMerge` from
n-6e62661bd8 (think-c6f2a2b1c787), replayed here on the hosted runner under a
new name.

New here: the exact single-helper risk split between the old Middle rank
`Row314MiddleFootprints.weight L` and the Shield-conditioned Floor rank
`Row314ShieldFloor.joint L` (@desenyon, n-cc230d0d92 by @mali), and the use of
the clock merger in it.

* `weight_mono` : the old weight is pointwise at most the joint weight.
* `changed_iff` : the weights differ only at newly promoted 127-image callers.
* `single_split` : if `W c < W b` then either `V c < V b`, or
  `c = caller t` with `Foot (buyer t)` and `¬Retained t`.
* `window_pay` : if the helper is `C t` with `Window t n` for some `n`,
  then both incoming meetings give `Q P B` at every rank, with no price.
* `single_carry` / `single_pay` / `paid_split` : every old single-helper
  receipt is a single-helper receipt at `joint L`, a window receipt, or an
  `OpenRisk` receipt whose 127 helper lies outside every window.
* `depth_unique` : distinct depths never overlap.
-/

namespace CollatzConjecture.Row314Floor127WindowMerge
open Function
open ThreeLowPairRank (Q)
open Row314Floor127PromotionAudit (caller buyer Retained caller_chart)
open Row314CommonRank (Paid parent)
open Row314SmallerTransfers (Meets)

set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

private theorem iterate_value (a : ℕ × ℕ) (n x : ℕ)
    (h : 2 ^ n ∣ a.2) :
    shortcutStep^[n] (a.1+a.2*x) =
      shortcutStep^[n] a.1 + (shortcutSlope n a.1 * (a.2 / 2 ^ n)) * x := by
  obtain ⟨c, hc⟩ := h
  rw [hc, mul_assoc, shortcutIterate_add_pow, Nat.mul_div_cancel_left c (by positivity),
    mul_assoc]

/-- The 127-image helper chart: `C t = caller t = parent (127+288 t)`. -/
def C (t : ℕ) := 36658+82944*t

/-- Four-adic depth `n` exit window. -/
def Window (t n : ℕ) : Prop :=
  ∃ u, 8699+19683*t=2*4^n*u ∧ (3^n*u)%512=199

theorem caller_eq (t : ℕ) : caller t = C t := caller_chart t

theorem enter (t a : ℕ) (h : 8699+19683*t=2*a) :
    shortcutStep^[11] (C t)=1+a ∧ shortcutStep^[11] (9*C t-1)=1+9*a := by
  have e := iterate_value ⟨119602,165888⟩ 11 (t/2) (by decide)
  have f := iterate_value ⟨1076417,1492992⟩ 11 (t/2) (by decide)
  change shortcutStep^[11] (119602+165888*(t/2))=14192+19683*(t/2) at e
  change shortcutStep^[11] (1076417+1492992*(t/2))=127720+177147*(t/2) at f
  have x : C t=119602+165888*(t/2) := by unfold C; omega
  have y : 9*C t-1=1076417+1492992*(t/2) := by unfold C; omega
  constructor
  · exact (congrArg (shortcutStep^[11]) x).trans (e.trans (show 14192+19683*(t/2)=1+a by omega))
  · exact (congrArg (shortcutStep^[11]) y).trans (f.trans (show 127720+177147*(t/2)=1+9*a by omega))

theorem strip (n u : ℕ) :
    shortcutStep^[2*n] (1+4^n*u)=1+3^n*u := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,iterate_add_apply,pow_succ,
      show 1+4^n*4*u=1+4*(4^n*u) by ring]
    have step : shortcutStep^[2] (1+4*(4^n*u))=1+3*(4^n*u) :=
      iterate_value ⟨1,4⟩ 2 (4^n*u) (by decide)
    rw [step,show 1+3*(4^n*u)=1+4^n*(3*u) by ring,ih,pow_succ]
    ring

theorem leave (z : ℕ) (h : z%512=199) :
    shortcutStep^[9] (1+z) = shortcutStep^[9] (1+9*z) := by
  have e : shortcutStep^[9] (200+512*(z/512))=11+27*(z/512) :=
    iterate_value ⟨200,512⟩ 9 (z/512) (by decide)
  have f : shortcutStep^[9] (1792+4608*(z/512))=11+27*(z/512) :=
    iterate_value ⟨1792,4608⟩ 9 (z/512) (by decide)
  rw [show 1+z=200+512*(z/512) by omega,show 1+9*z=1792+4608*(z/512) by omega,e,f]

/-- The two arms of `C t` meet at the common clock `20+2n`. -/
theorem merge {t n : ℕ} (h : Window t n) :
    shortcutStep^[20+2*n] (C t) = shortcutStep^[20+2*n] (9*C t-1) := by
  obtain ⟨u,h,z⟩ := h
  have e := enter t (4^n*u) (by rw [h]; ring)
  rw [show 20+2*n=9+2*n+11 by omega,iterate_add_apply,iterate_add_apply _ _ _ (9*C t-1),
    e.1,e.2,iterate_add_apply,iterate_add_apply _ _ _ (1+9*(4^n*u)),
    show 1+9*(4^n*u)=1+4^n*(9*u) by ring,strip,strip,show 3^n*(9*u)=9*(3^n*u) by ring]
  exact leave _ z

private theorem sync {x y i j : ℕ} (e : shortcutStep^[i] x=shortcutStep^[j] y)
    {M : ℕ} (large : j ≤ M) : shortcutStep^[i+(M-j)] x=shortcutStep^[M] y := by
  rw [Nat.add_comm,iterate_add_apply,e,←iterate_add_apply,Nat.sub_add_cancel large]

/-- Four arbitrary incoming clocks are synchronized on the helper side. -/
theorem reroute {B t i j k l n : ℕ} (h : Window t n)
    (lo : shortcutStep^[i] B=shortcutStep^[j] (C t))
    (hi : shortcutStep^[k] (9*B-1)=shortcutStep^[l] (9*C t-1)) :
    let M := max (20+2*n) (max j l)
    shortcutStep^[i+(M-j)] B=shortcutStep^[k+(M-l)] (9*B-1) := by
  let M := max (20+2*n) (max j l)
  have late : 20+2*n ≤ M := le_max_left _ _
  have through := sync (merge h) late
  rw [show 20+2*n+(M-(20+2*n))=M by omega] at through
  exact (sync lo (show j ≤ M by unfold M; omega)).trans
    (through.trans (sync hi (show l ≤ M by unfold M; omega)).symm)

/-- The two arms of the caller itself meet: no comparison price is used. -/
theorem caller_meets {B t n : ℕ} (h : Window t n)
    (lo : Meets B (C t)) (hi : Meets (9*B-1) (9*C t-1)) : Meets B (9*B-1) := by
  obtain ⟨i,j,lo⟩ := lo
  obtain ⟨k,l,hi⟩ := hi
  exact ⟨_,_,reroute h lo hi⟩

private theorem label {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a)) (a m : ℕ) :
    P a ↔ P (shortcutStep^[m] a) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply']; exact ih.trans (inv _)

theorem pay {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a))
    {B t n : ℕ} (h : Window t n)
    (lo : Meets B (C t)) (hi : Meets (9*B-1) (9*C t-1)) : Q P B := by
  obtain ⟨i,k,e⟩ := caller_meets h lo hi
  show P B ↔ P (9*B-1)
  exact (label inv B i).trans (e ▸ (label inv (9*B-1) k).symm)

/-- One initial time produces the complete binary progression. -/
theorem lift_window {t n : ℕ} (h : Window t n) (v : ℕ) :
    Window (t+1024*4^n*v) n := by
  obtain ⟨u,hu,exit⟩ := h
  refine ⟨u+512*19683*v,?_,?_⟩
  · calc
      _ = 8699+19683*t+19683*(1024*4^n*v) := by ring
      _ = _ := by rw [hu]; ring
  · rw [show 3^n*(u+512*19683*v)=3^n*u+512*(3^n*19683*v) by ring,Nat.add_mul_mod_self_left,exit]

/-- The first two depths, as in n-6e62661bd8. -/
theorem window_zero (v : ℕ) : Window (401+1024*v) 0 := by
  have base : Window 401 0 := ⟨3950791, by norm_num, by norm_num⟩
  simpa using lift_window base v

theorem window_one (v : ℕ) : Window (1391+4096*v) 1 := by
  have base : Window 1391 1 := ⟨3423469, by norm_num, by norm_num⟩
  simpa using lift_window base v

private theorem window_odd {t n : ℕ} (h : Window t n) :
    ∃ u, 8699+19683*t=2*4^n*u ∧ u%2=1 := by
  obtain ⟨u,hu,exit⟩ := h
  refine ⟨u,hu,?_⟩
  by_contra even
  have e : u%2=0 := by omega
  obtain ⟨w,rfl⟩ : 2 ∣ u := Nat.dvd_of_mod_eq_zero e
  have : (3^n*(2*w))%512 % 2 = 0 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 512)]
    rw [show 3^n*(2*w)=2*(3^n*w) by ring]; simp
  rw [exit] at this
  exact absurd this (by decide)

private theorem depth_le {t n m : ℕ} (hn : Window t n) (hm : Window t m) : ¬ n < m := by
  intro lt
  obtain ⟨u,hu,uo⟩ := window_odd hn
  obtain ⟨u',hu',_⟩ := window_odd hm
  have split : 4^m = 4^n*4^(m-n) := by rw [←pow_add]; congr 1; omega
  have four : 4^(m-n) = 4*4^(m-n-1) := by
    rw [←pow_succ']; congr 1; omega
  have eq : 2*4^n*u = 2*4^n*(4^(m-n)*u') := by
    rw [←hu,hu',split]; ring
  have pos : 0 < 2*4^n := by positivity
  have cancel := Nat.eq_of_mul_eq_mul_left pos eq
  have two : u = 2*(2*4^(m-n-1)*u') := by rw [cancel, four]; ring
  omega

/-- No two depths overlap. -/
theorem depth_unique {t n m : ℕ} (hn : Window t n) (hm : Window t m) : n = m := by
  have a := depth_le hn hm
  have b := depth_le hm hn
  omega

/-- At every depth the window meets any prescribed odd-period progression
(@kelvinleung's `progression`). -/
theorem progression (n a d : ℕ) (odd : d%2=1) :
    ∃ b, ∀ v, Window (a+d*(b+1024*4^n*v)) n := by
  have h3 : Nat.Coprime (3^n) 512 := (show Nat.Coprime 3 512 by decide).pow_left _
  obtain ⟨z,_,hz⟩ := Nat.exists_mul_mod_eq_of_coprime 199 h3 (by decide)
  let m := 19683*d
  have hm : m%2=1 := by unfold m; omega
  have h2 : Nat.Coprime 2 m := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hm)
  have h4 : Nat.Coprime 4 m := show Nat.Coprime (2^2) m from h2.pow_left _
  have hp : Nat.Coprime (2*4^n) m := h2.mul_left (h4.pow_left _)
  have hp2 : Nat.Coprime 512 m := show Nat.Coprime (2^9) m from h2.pow_left _
  let r := 8699+19683*a
  obtain ⟨y,_,hy⟩ := Nat.exists_mul_mod_eq_of_coprime r hp (by omega)
  obtain ⟨u,uz,uy⟩ := Nat.chineseRemainder hp2 z y
  let w := u+512*m*r
  have wz : w ≡ z [MOD 512] := by
    unfold w Nat.ModEq
    rw [Nat.mul_assoc,Nat.add_mul_mod_self_left]; exact uz
  have wy : w ≡ y [MOD m] := by
    unfold w Nat.ModEq
    rw [show 512*m*r=m*(512*r) by ring,Nat.add_mul_mod_self_left]; exact uy
  have exit : (3^n*w)%512=199 :=
    (Nat.ModEq.mul_left (3^n) wz).trans (show 3^n*z ≡ 199 [MOD 512] from hz)
  have eq : r ≡ 2*4^n*w [MOD m] :=
    (show r ≡ 2*4^n*y [MOD m] from hy.symm).trans ((Nat.ModEq.mul_left _ wy).symm)
  have small : r ≤ 2*4^n*w := by
    have pos : 0<512*m := by omega
    exact (Nat.le_mul_of_pos_left r pos).trans
      ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by positivity)))
  obtain ⟨b,hb⟩ := (Nat.modEq_iff_dvd' small).mp eq
  have base : Window (a+d*b) n := by
    refine ⟨w,?_,exit⟩
    rw [show 8699+19683*(a+d*b)=r+m*b by unfold r m;ring,←hb,Nat.add_sub_of_le small]
  exact ⟨b,fun v => by
    rw [show a+d*(b+1024*4^n*v)=a+d*b+1024*4^n*(d*v) by ring]
    exact lift_window base _⟩

/-! ## The single-helper risk split between the Middle rank and `joint` -/

open Row314MiddleFootprints (Allowed)
open ThreeRow224Price (Live)

/-- Old (Middle) and new (Shield-conditioned Floor) weights. -/
noncomputable abbrev W (L : ℕ) := Row314MiddleFootprints.weight L
noncomputable abbrev V (L : ℕ) := Row314ShieldFloor.joint L

theorem price_le (b : ℕ) :
    Row314MiddleRaise.price Allowed b ≤ Row314ShieldFloor.price' Allowed b := by
  by_cases hp : Row314MiddleRaise.Promoted Allowed b
  · rw [Row314MiddleRaise.on hp, Row314ShieldFloor.on (Row314ShieldFloor.promotion_preserved hp)]
  · rw [Row314MiddleRaise.off hp]; exact Row314ShieldFloor.old_le Allowed b

/-- Points whose price changes between the two ranks. -/
def Changed (b : ℕ) : Prop :=
  Row314ShieldFloor.Promoted' Allowed b ∧ ¬Row314MiddleRaise.Promoted Allowed b

theorem price_eq {b : ℕ} (same : ¬Changed b) :
    Row314MiddleRaise.price Allowed b = Row314ShieldFloor.price' Allowed b := by
  by_cases hp : Row314MiddleRaise.Promoted Allowed b
  · rw [Row314MiddleRaise.on hp, Row314ShieldFloor.on (Row314ShieldFloor.promotion_preserved hp)]
  · have np : ¬Row314ShieldFloor.Promoted' Allowed b := fun h' => same ⟨h',hp⟩
    rw [Row314MiddleRaise.off hp, Row314ShieldFloor.off np]

theorem weight_mono (L b : ℕ) : W L b ≤ V L b := by
  change ThreeRow314Price.weight L _ _ b ≤ ThreeRow314Price.weight L _ _ b
  by_cases active : Live b ∧ b%288=82
  · rw [ThreeRow314Price.at_open314 active.1 active.2, ThreeRow314Price.at_open314 active.1 active.2]
    exact Nat.mul_le_mul_right _ (price_le b)
  · rw [ThreeRow314Price.at_protected active, ThreeRow314Price.at_protected active]

theorem weight_same {L b : ℕ} (same : ¬Changed b) : W L b = V L b := by
  change ThreeRow314Price.weight L _ _ b = ThreeRow314Price.weight L _ _ b
  by_cases active : Live b ∧ b%288=82
  · rw [ThreeRow314Price.at_open314 active.1 active.2, ThreeRow314Price.at_open314 active.1 active.2,
      price_eq same]
  · rw [ThreeRow314Price.at_protected active, ThreeRow314Price.at_protected active]

/-- Exactly the newly promoted 127-image callers change price. -/
theorem changed_iff {b : ℕ} : Changed b ↔
    ∃ t, b = caller t ∧ Row314FootRank.Foot (buyer t) ∧ ¬Retained t := by
  constructor
  · rintro ⟨p',np⟩
    have kept : Row314MiddleFootprints.Kept b := ⟨p'.2.2.1, np⟩
    have gone : ¬Row314ShieldFloor.Kept' b := fun k => k.2 p'
    exact Row314ShieldFloor.kept_removed_iff.mp ⟨kept,gone⟩
  · intro hit
    obtain ⟨kept,gone⟩ := Row314ShieldFloor.kept_removed_iff.mpr hit
    refine ⟨?_,kept.2⟩
    by_contra np
    exact gone ⟨kept.1,np⟩

/-- Single-helper order split: an old comparison survives at `joint`, or its
helper is a newly promoted 127-image caller. -/
theorem single_split {L b c : ℕ} (lt : W L c < W L b) :
    V L c < V L b ∨ ∃ t, c = caller t ∧ Row314FootRank.Foot (buyer t) ∧ ¬Retained t := by
  by_cases risk : Changed c
  · exact Or.inr (changed_iff.mp risk)
  · left
    rw [←weight_same risk]
    exact lt.trans_le (weight_mono L b)

/-- The single-helper clause of `Row314CommonRank.Paid`. -/
def Single (Wt : ℕ → ℕ) (h : ℕ) : Prop :=
  ∃ c, 0<c ∧ c%9=1 ∧ Wt c<Wt (parent h) ∧
    Meets (parent h) c ∧ Meets (9*parent h-1) (9*c-1)

theorem single_paid {Wt : ℕ → ℕ} {h : ℕ} (s : Single Wt h) : Paid Wt h :=
  Or.inr (Or.inr (Or.inl s))

/-- Receipts through a 127 helper in some window: price-free. -/
def WindowPaid (h : ℕ) : Prop :=
  ∃ t n, Window t n ∧ Meets (parent h) (C t) ∧ Meets (9*parent h-1) (9*C t-1)

/-- What is left of the single-helper risk: a promoted 127 helper outside
every window. -/
def OpenRisk (h : ℕ) : Prop :=
  ∃ t, Row314FootRank.Foot (buyer t) ∧ ¬Retained t ∧ (∀ n, ¬Window t n) ∧
    Meets (parent h) (caller t) ∧ Meets (9*parent h-1) (9*caller t-1)

theorem window_pay {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a)) {h : ℕ}
    (w : WindowPaid h) : Q P (parent h) := by
  obtain ⟨t,n,win,lo,hi⟩ := w
  exact pay inv win lo hi

/-- Every old single-helper receipt is a single-helper receipt at `joint`,
a window receipt, or an open-risk receipt. -/
theorem single_carry {L h : ℕ} (old : Single (W L) h) :
    Single (V L) h ∨ WindowPaid h ∨ OpenRisk h := by
  obtain ⟨c,cp,cr,lt,lo,hi⟩ := old
  rcases single_split lt with keep | ⟨t,rfl,foot,nr⟩
  · exact Or.inl ⟨_,cp,cr,keep,lo,hi⟩
  · by_cases win : ∃ n, Window t n
    · obtain ⟨n,win⟩ := win
      rw [caller_eq] at lo hi
      exact Or.inr (Or.inl ⟨t,n,win,lo,hi⟩)
    · exact Or.inr (Or.inr ⟨t,foot,nr,fun n w => win ⟨n,w⟩,lo,hi⟩)

/-- Payment at the joint rank of every old single-helper receipt outside
`OpenRisk`. -/
theorem single_pay {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a)) {L h : ℕ}
    (old : Single (W L) h) (closed : ¬OpenRisk h)
    (below : TriplingAgreementBelowWith (V L) P (parent h)) : Q P (parent h) := by
  rcases single_carry old with s | w | r
  · exact Row314CommonRank.pay inv (single_paid s) below
  · exact window_pay inv w
  · exact (closed r).elim

/-- Split of an arbitrary old `Paid` receipt: the merged clause is
rank-free, the single-helper clause splits as above, and the two other
clauses are returned unchanged at the old rank. -/
theorem paid_split {L h : ℕ} (old : Paid (W L) h) :
    Paid (V L) h ∨ WindowPaid h ∨ OpenRisk h ∨
      Row314SeedContraction.Contracted (W L) h ∨
      (Row314SmallerPaths.Covered h ∧
        ∀ c, Live c → c%288=82 → c<parent h → W L c<W L (parent h)) := by
  rcases old with merged | contract | single | path
  · exact Or.inl (Or.inl merged)
  · exact Or.inr (Or.inr (Or.inr (Or.inl contract)))
  · rcases single_carry single with s | w | r
    · exact Or.inl (single_paid s)
    · exact Or.inr (Or.inl w)
    · exact Or.inr (Or.inr (Or.inl r))
  · exact Or.inr (Or.inr (Or.inr (Or.inr path)))

#print axioms merge
#print axioms reroute
#print axioms pay
#print axioms depth_unique
#print axioms progression
#print axioms changed_iff
#print axioms single_split
#print axioms single_carry
#print axioms single_pay
#print axioms paid_split
end CollatzConjecture.Row314Floor127WindowMerge
