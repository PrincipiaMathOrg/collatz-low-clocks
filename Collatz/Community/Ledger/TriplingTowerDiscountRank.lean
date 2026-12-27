import Collatz.Community.Ledger.TriplingChargedClassRank

/-! A selective tower discount and one actual original-parent purchase.
The old interval's prices are preserved. The discounted part of profile
(2;5,7) is a NEW comparison debt: this file does not close that profile or
assert a retained-rank Collatz reduction. -/
namespace CollatzConjecture.TriplingTowerDiscountRank
open TriplingChargedClassRank
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- The literal nine-callback candidate's admitted CRT mask. -/
def m9 : List (ℕ × ℕ) :=
  [(36,1),(72,55),(144,19),(144,64),(288,100),(288,226),
   (288,262),(576,136),(576,172),(576,280),(576,424)]

/-- Exactly the flagship helpers n=32v with v=-1 mod128 and v=101 mod1458. -/
def Discounted (n : ℕ) : Prop := n%2985984=983008
instance (n : ℕ) : Decidable (Discounted n) := inferInstanceAs (Decidable (n%2985984=983008))

theorem discount_iff_flagship_helper {n : ℕ} : Discounted n ↔
    ∃ k : ℕ, n=32*(101+1458*k) ∧ (101+1458*k)%128=127 := by
  constructor
  · intro on
    unfold Discounted at on
    exact ⟨21+64*(n/2985984), by omega, by omega⟩
  · rintro ⟨k,rfl,deep⟩
    unfold Discounted
    omega

/-- Arithmetic height/cofactor prices, with no dynamical hypothesis. -/
def towerCosts (v : ℕ) : Set ℕ :=
  {c | ∃ h m : ℕ, 7≤h ∧ 0 < m ∧ v+1=2^h*m ∧ c=(h+1)*m}

noncomputable def towerPrice (v : ℕ) : ℕ := sInf (towerCosts v)

/-- Natural-valued selective rank. The minimum makes price retention explicit. -/
noncomputable def discountedRank (base : ℕ → ℕ) (n : ℕ) : ℕ :=
  if Discounted n then min (base n) (towerPrice (n/32)) else base n

noncomputable def W : ℕ → ℕ := discountedRank (rank m9)

theorem rank_le_base (base : ℕ → ℕ) (n : ℕ) : discountedRank base n ≤ base n := by
  unfold discountedRank
  split_ifs <;> simp

theorem rank_eq_base {base : ℕ → ℕ} {n : ℕ} (off : ¬Discounted n) :
    discountedRank base n=base n := by simp [discountedRank,off]

/-- At every unchanged parent the entire old Below hypothesis is retained. -/
theorem below_base_of_unchanged {base : ℕ → ℕ} {P : ℕ → Prop} {B : ℕ}
    (off : ¬Discounted B) (below : TriplingAgreementBelowWith (discountedRank base) P B) :
    TriplingAgreementBelowWith base P B := by
  intro c pos adm price
  apply below c pos adm
  rw [rank_eq_base off]
  exact (rank_le_base base c).trans_lt price

/-- Every previously permitted helper retains its old price. -/
theorem retained_prices : Prices m9 W := by
  intro x k paid
  exact (rank_le_base (rank m9) (TriplingAffineRoute.value x k)).trans
    (prices m9 x k paid)

/-- This is an ordinary well-founded natural-number rank. -/
theorem wellFounded_rank : WellFounded (fun a b : ℕ => W a < W b) :=
  InvImage.wf W Nat.lt_wfRel.wf

private theorem tower_price_le {v h m : ℕ} (hh : 7≤h) (hm : 0 < m)
    (rep : v+1=2^h*m) : towerPrice v ≤ (h+1)*m := by
  exact Nat.sInf_le ⟨h,m,hh,hm,rep,rfl⟩

/-- Uniform strict inequality, including the constant term. -/
theorem height_margin {h : ℕ} (hh : 7≤h) : 81*(h+1)+6 < 8*2^h := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hh
  clear hh
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [show 7+(j+1)=(7+j)+1 by omega, pow_succ]
    nlinarith

/-- At the flagship parent, the discounted helper is genuinely earlier. -/
theorem tower_budget {B v h m : ℕ} (hh : 7≤h) (hm : 0 < m)
    (rep : v+1=2^h*m) (shape : 81*B=8*v+2) : (h+1)*m < B := by
  have margin := Nat.mul_lt_mul_of_pos_right (height_margin hh) hm
  nlinarith

private theorem modulus_of_height {v h m : ℕ} (hh : 7≤h)
    (rep : v+1=2^h*m) : v%128=127 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [pow_add] at rep
  norm_num at rep
  rw [Nat.mul_assoc] at rep
  omega

theorem discount_helper {v : ℕ} (hv : v%128=127) (ad : v%1458=101) :
    Discounted (32*v) := by
  unfold Discounted
  omega

private theorem base_parent_free : permit m9 (10,144)=true := by decide +kernel

theorem parent_rank (k : ℕ) : W (10+144*k)=10+144*k := by
  have off : ¬Discounted (10+144*k) := by unfold Discounted; omega
  rw [W,rank_eq_base off]
  exact rank_free (permit_free base_parent_free k)

/-- Actual helper C=32v, not a hypothetical parameter lift. -/
theorem helper_affordable (k h m : ℕ) (hh : 7≤h) (hm : 0 < m)
    (rep : (101+1458*k)+1=2^h*m) :
    W (32*(101+1458*k)) < W (10+144*k) := by
  let v := 101+1458*k
  have hv : v%128=127 := modulus_of_height hh rep
  have ad : v%1458=101 := by dsimp [v]; omega
  have on : Discounted (32*v) := discount_helper hv ad
  have cheap : W (32*v) ≤ (h+1)*m := by
    change discountedRank (rank m9) (32*v) ≤ (h+1)*m
    unfold discountedRank
    rw [ite_eq_left on, Nat.mul_div_cancel_left _ (by decide : 0 < 32)]
    exact (min_le_right _ _).trans (tower_price_le hh hm rep)
  rw [parent_rank]
  have shape : 81*(10+144*k)=8*v+2 := by dsimp [v]; ring
  exact cheap.trans_lt (tower_budget hh hm rep shape)

/-- The exception is exactly a deep part of physical profile(2;5,7).
In particular this discount does not introduce another depth or clock. -/
theorem exception_coordinates {n : ℕ} (on : Discounted n) :
    ∃ k : ℕ, n=2^5*(767+1152*k) ∧
      Odd (767+1152*k) ∧ Odd (419357+629856*k) ∧
      3^7*(767+1152*k)=1+2^2*(419357+629856*k) ∧
      (767+1152*k)%128=127 ∧ (767+1152*k)%9=2 := by
  have coarse : n%36864=24544 := by unfold Discounted at on; omega
  refine ⟨n/36864, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num; omega
  · exact ⟨383+576*(n/36864), by omega⟩
  · exact ⟨209678+314928*(n/36864), by omega⟩
  · norm_num; ring
  · omega
  · omega

/-- Every clock at least four is outside the discount, regardless of depth. -/
theorem no_discount_large_clock {n d D u g v : ℕ}
    (src : n=2^d*u) (ou : Odd u) (phase : D=d+2 ∨ D=d+3)
    (hg : 4≤g) (shape : 3^D*u=1+2^g*v) : ¬Discounted n := by
  intro on
  obtain ⟨k,nk,_,_,_,_,_⟩ := exception_coordinates on
  have n64 : n%64=32 := by norm_num at nk; omega
  have dl : d<6 := by
    by_contra bad
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 6≤d by omega)
    rw [pow_add] at src
    norm_num at src
    rw [Nat.mul_assoc] at src
    omega
  have de : d=5 := by
    obtain ⟨a,ha⟩ := ou
    interval_cases d <;> norm_num at src <;> omega
  subst d
  have ue : u=767+1152*k := by norm_num at src nk; omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hg
  rw [pow_add] at shape
  rcases phase with rfl|rfl <;> norm_num at shape <;> rw [ue, Nat.mul_assoc] at shape <;> omega

theorem large_clock_rank_unchanged {n d D u g v : ℕ}
    (src : n=2^d*u) (ou : Odd u) (phase : D=d+2 ∨ D=d+3)
    (hg : 4≤g) (shape : 3^D*u=1+2^g*v) : W n=rank m9 n :=
  rank_eq_base (no_discount_large_clock src ou phase hg shape)

private theorem double_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (a n : ℕ) : P n ↔ P (2^a*n) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have ev : Even (2^(a+1)*n) := ⟨2^a*n, by rw [pow_succ]; ring⟩
    have step : shortcutStep (2^(a+1)*n)=2^a*n := by
      rw [shortcutStep,ite_eq_left ev,pow_succ]
      rw [show 2^a*2*n=2*(2^a*n) by ring]
      exact Nat.mul_div_cancel_left _ (by decide)
    exact ih.trans (by simpa only [step] using (hp (2^(a+1)*n)).symm)

/-- Five ordinary doublings reach the newly affordable comparison.
The SAME original Below at B=10+144k pays it. This supplies an edge only;
the discounted profile's own comparison remains a separate proof obligation. -/
theorem original_parent_edge {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k h m : ℕ)
    (below : TriplingAgreementBelowWith W P (10+144*k))
    (hh : 7≤h) (hm : 0 < m) (rep : (101+1458*k)+1=2^h*m) :
    P (101+1458*k) ↔ P (288*(101+1458*k)-1) := by
  have paid := below (32*(101+1458*k)) (by omega) (by omega)
    (helper_affordable k h m hh hm rep)
  have ordinary := double_label hp 5 (101+1458*k)
  norm_num at ordinary
  have eq : 9*(32*(101+1458*k))=288*(101+1458*k) := by ring
  rw [eq] at paid
  exact ordinary.trans paid

open TriplingTowerForkRoute
open private follow walk_label iter_label from Collatz.Community.Ledger.TriplingTowerForkRoute

private theorem debt_prefix_checked :
    follow (fun _ => false) (150994655,150994944)
      (digits "OOOOOHHOHHOOHHOHHOHHHHHH") = some (531440,531441) := by
  decide +kernel

private theorem debt_prefix {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) (pos : 0 < t) :
    P (150994944*t-289) ↔ P (531441*t-1) := by
  have lab := walk_label hp (afford:=fun _ => false) (k:=t-1)
    (by intros; contradiction) (digits "OOOOOHHOHHOOHHOHHOHHHHHH")
    (150994655,150994944) (531440,531441) debt_prefix_checked
  change P (150994655+150994944*(t-1)) ↔ P (531440+531441*(t-1)) at lab
  rw [show 150994655+150994944*(t-1)=150994944*t-289 by omega,
    show 531440+531441*(t-1)=531441*t-1 by omega] at lab
  exact lab

/-- The new debt is a seven-level ternary ladder comparison. This exact
ordinary reformulation is NOT a proof of the ladder comparison. -/
theorem discounted_debt_iff_ladder {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (h m : ℕ)
    (hh : 19≤h) (hm : 0 < m) :
    (P (32*(2^h*m-1)) ↔ P (9*(32*(2^h*m-1))-1)) ↔
      (P (3^h*m-1) ↔ P (3^(h-7)*m-1)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hh
  have half : P (32*(2^(19+j)*m-1)) ↔ P (2^(19+j)*m-1) := by
    simpa using (double_label hp 5 (2^(19+j)*m-1)).symm
  have left := half.trans (iter_label hp (adaptive_odd_shift (19+j) m hm))
  have tp : 0 < 2^j*m := Nat.mul_pos (pow_pos (by decide) _) hm
  have pref := debt_prefix hp (2^j*m) tp
  have srcEq : 9*(32*(2^(19+j)*m-1))-1=150994944*(2^j*m)-289 := by
    have powEq : 2^(19+j)*m=524288*(2^j*m) := by rw [pow_add]; norm_num; ring
    rw [powEq]
    omega
  have midEq : 531441*(2^j*m)-1=2^j*(3^12*m)-1 := by
    apply congrArg (fun x : ℕ => x-1)
    norm_num
    ring
  rw [midEq] at pref
  have merge := iter_label hp (adaptive_odd_shift j (3^12*m) (by positivity))
  have endEq : 3^j*(3^12*m)-1=3^((19+j)-7)*m-1 := by
    apply congrArg (fun x : ℕ => x-1)
    rw [show (19+j)-7=j+12 by omega,pow_add]
    ring
  rw [endEq] at merge
  have right : P (9*(32*(2^(19+j)*m-1))-1) ↔ P (3^((19+j)-7)*m-1) := by
    rw [srcEq]
    exact pref.trans merge
  constructor
  · intro e; exact left.symm.trans (e.trans right)
  · intro e; exact left.trans (e.trans right.symm)

#print axioms discount_iff_flagship_helper
#print axioms below_base_of_unchanged
#print axioms retained_prices
#print axioms wellFounded_rank
#print axioms helper_affordable
#print axioms exception_coordinates
#print axioms large_clock_rank_unchanged
#print axioms discounted_debt_iff_ladder
#print axioms original_parent_edge
end CollatzConjecture.TriplingTowerDiscountRank
