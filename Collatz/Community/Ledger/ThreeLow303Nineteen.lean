import Collatz.Community.Ledger.ThreeSaturated224Nineteen
import Collatz.Community.Ledger.ThreeRow303LowW303H31
/-! Complete row303 exact heights35,33,31 at the existing W19 caller.
This reinterprets the admitted public CovW trees using a shared same-caller price
proof; it does not refine their97 leaves or recompute any ordinary walk. All280
helper occurrences satisfy the new ratio check. Four full-cap cases use1024;
the other276 retain their original residue tariff. The rank itself is unchanged.
Remaining: row224 below19; row303 below31 and exact32/34/36; row314 the displayed
prior guard. Original-rank walls and Sparse Residual4 remain open.
Connection to Collatz: these three retained W19 callbacks imply global agreement
by this iff, then the accepted Three weighted-tripling reduction gives both
noDivergentOrbit and noNontrivialCycle. None of those callbacks is proved here.
Credits: existing low30335/33/31 certificates and ordinary interpreter belong to
the admitted ThreeRow303LowW303H35H33/H31 modules; this file supplies their W19
pricing and the same-rank remaining-callback consumer. No new orbit search.
-/
namespace CollatzConjecture.ThreeLow303Nineteen
open TriplingNineStackedThree ThreeRow314Height38Residue ThreeRow303LowW303H35H33
  ThreeRow303LowW303H31 ThreeSaturated224Nineteen
open private cap_bottom low_price full30319 rank_bottom from Collatz.Community.Ledger.ThreeSaturated224Nineteen
private def fee19 (c S E : ℕ) : ℕ :=
  if tariff c S E = 0 then 0
  else if c % 144 = 91 ∧ (3*c - 1) % 2^(min S 8) ≠ 0 then tariff c S E
  else if c % 288 = 244 ∧ (56 + 72*(c/288)) % 2^(min (S-2) 19) ≠ 0 then tariff c S E
  else if c % 288 = 82 then tariff c S E
  else 1024
private theorem tariff_bottom (c S E m : ℕ) (ht : tariff c S E ≠ 0) :
    Bottom (c + 2^S*3^E*m) := by
  obtain ⟨v, rfl⟩ : ∃ v, E = v + 2 := ⟨E-2, by have := two_le_E ht; omega⟩
  have hcases : (5 ≤ S ∧ c % 288 = 244) ∨ (4 ≤ S ∧ c % 144 = 91) ∨
      (5 ≤ S ∧ c % 288 = 82) := by
    by_contra hh
    push Not at hh
    apply ht
    simp only [tariff]
    split_ifs <;> omega
  rcases hcases with h | h | h
  · obtain ⟨u, rfl⟩ : ∃ u, S = u+5 := ⟨S-5, by omega⟩
    have e : c + 2^(u+5)*3^(v+2)*m = c+288*(2^u*3^v*m) := by ring
    rw [e]
    exact Or.inl (by omega)
  · obtain ⟨u, rfl⟩ : ∃ u, S = u+4 := ⟨S-4, by omega⟩
    have e : c + 2^(u+4)*3^(v+2)*m = c+144*(2^u*3^v*m) := by ring
    rw [e]
    exact Or.inr (Or.inl (by omega))
  · obtain ⟨u, rfl⟩ : ∃ u, S = u+5 := ⟨S-5, by omega⟩
    have e : c + 2^(u+5)*3^(v+2)*m = c+288*(2^u*3^v*m) := by ring
    rw [e]
    exact Or.inr (Or.inr (by omega))
private theorem fee19_spec (c S E m : ℕ) (ht : tariff c S E ≠ 0) :
    0 < c + 2^S*3^E*m ∧ (c + 2^S*3^E*m) % 9 = 1 ∧
    W19 (c + 2^S*3^E*m) ≤ fee19 c S E * (c + 2^S*3^E*m) := by
  obtain ⟨pos, m9, cap⟩ := tariff_spec c S E m ht
  have bottom := tariff_bottom c S E m ht
  refine ⟨pos,m9,?_⟩
  have c1 : 1 ≤ c := by
    have := (tariff_spec c S E 0 ht).2.1
    simp only [Nat.mul_zero, Nat.add_zero] at this
    omega
  obtain ⟨v, rfl⟩ : ∃ v, E = v+2 := ⟨E-2, by have := two_le_E ht; omega⟩
  unfold fee19
  rw [ite_eq_right ht]
  split_ifs with h1 h2 h3
  · obtain ⟨u, rfl⟩ : ∃ u, S=u+4 := ⟨S-4, by have := four_le_of_91 ht h1.1; omega⟩
    obtain ⟨X, hX⟩ : ∃ X, 2^u*3^v*m=X := ⟨_,rfl⟩
    have hb : c+2^(u+4)*3^(v+2)*m=c+144*X := by rw [←hX]; ring
    have hd : 2^(min (u+4) 8) ∣ 3*(144*X) := by
      have : 3*(144*X)=2^(u+4)*(27*3^v*m) := by rw [←hX]; ring
      rw [this]; exact Dvd.dvd.mul_right (pow_dvd_pow 2 (min_le_left _ _)) _
    rw [hb] at cap bottom ⊢
    rw [low_price bottom (by intro h; omega) ?_]
    · exact cap
    · intro _ h8
      apply h1.2
      apply Nat.mod_eq_zero_of_dvd
      have hh : 2^(min (u+4) 8) ∣ 3*(c+144*X)-1 := dvd_trans (pow_dvd_pow 2 (min_le_right _ _)) h8
      rw [show 3*(c+144*X)-1=3*(144*X)+(3*c-1) by omega] at hh
      exact (Nat.dvd_add_right hd).mp hh
  · obtain ⟨u, rfl⟩ : ∃ u, S=u+5 := ⟨S-5, by have := five_le_of_288 ht (Or.inl h2.1); omega⟩
    obtain ⟨X, hX⟩ : ∃ X, 2^u*3^v*m=X := ⟨_,rfl⟩
    have hb : c+2^(u+5)*3^(v+2)*m=c+288*X := by rw [←hX]; ring
    have hq : (c+288*X)/288=c/288+X := by omega
    have hd : 2^(min (u+5-2) 19) ∣ 72*X := by
      have : 72*X=2^(u+5-2)*(9*3^v*m) := by rw [←hX,show u+5-2=u+3 by omega]; ring
      rw [this]; exact Dvd.dvd.mul_right (pow_dvd_pow 2 (min_le_left _ _)) _
    rw [hb] at cap bottom ⊢
    rw [low_price bottom ?_ (by intro h; omega)]
    · exact cap
    · intro _ h19
      apply h2.2
      apply Nat.mod_eq_zero_of_dvd
      have hh : 2^(min (u+5-2) 19) ∣ 56+72*((c+288*X)/288) := dvd_trans (pow_dvd_pow 2 (min_le_right _ _)) h19
      rw [hq,show 56+72*(c/288+X)=72*X+(56+72*(c/288)) by ring] at hh
      exact (Nat.dvd_add_right hd).mp hh
  · obtain ⟨u, rfl⟩ : ∃ u, S=u+5 := ⟨S-5, by have := five_le_of_288 ht (Or.inr h3); omega⟩
    have hb : c+2^(u+5)*3^(v+2)*m=c+288*(2^u*3^v*m) := by ring
    rw [hb] at cap bottom ⊢
    rw [low_price bottom (by intro h; omega) (by intro h; omega)]
    exact cap
  · exact cap_bottom bottom
private def safe19 (h : ℕ × ℕ × ℕ) : Bool :=
  decide (384 * fee19 h.1 h.2.1 h.2.2 ≤ 1024 * wW h.1 h.2.1 h.2.2)
private def safeTree : CovW → Bool
  | .leaf L => L.all safe19
  | .split l r => safeTree l && safeTree r
private theorem safe35 : safeTree T35 = true := by decide +kernel
private theorem safe33 : safeTree T33 = true := by decide +kernel
private theorem safe31 : safeTree T31 = true := by decide +kernel
open TriplingNineStackedThree ThreeGradeLadder ThreeRow314Height38Residue
  ThreeRow303LowW303H35H33 ThreeRow303LowW303H31 ThreeSaturated224Nineteen
open private full30319 rank_bottom from Collatz.Community.Ledger.ThreeSaturated224Nineteen
private theorem caller19 (i a n : ℕ) (ha : 8 ≤ a) (h : 272+432*i=2^a*n) :
    W19 (91+144*i)=1024*(91+144*i) := by
  have hd : 2^8 ∣ 272+432*i := by rw [h]; exact Dvd.dvd.mul_right (pow_dvd_pow 2 ha) n
  rw [full30319 hd, rank_bottom (Or.inr (Or.inl (by omega)))]
private theorem buy19 {P : ℕ → Prop} (b0 Bc m : ℕ) (h : ℕ × ℕ × ℕ)
    (hok : okW b0 Bc h=true) (hs : safe19 h=true)
    (cap : W19 (b0+Bc*m)=1024*(b0+Bc*m))
    (below : TriplingAgreementBelowWith W19 P (b0+Bc*m)) :
    P (h.1+2^h.2.1*3^h.2.2*m) ↔ P (9*(h.1+2^h.2.1*3^h.2.2*m)-1) := by
  obtain ⟨c,S,E⟩ := h
  simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hw,hc⟩,hS⟩ := hok
  have ht : tariff c S E ≠ 0 := by intro he; apply hw; simp only [wW,he,ite_true]
  obtain ⟨pos,m9,hprice⟩ := fee19_spec c S E m ht
  have ratio : 384*fee19 c S E ≤ 1024*wW c S E := by simpa only [safe19,decide_eq_true_eq] using hs
  have old : wW c S E*(c+2^S*3^E*m) < 384*(b0+Bc*m) := by
    have hh := Nat.mul_le_mul_right m hS
    calc
      _ = wW c S E*c+wW c S E*(2^S*3^E)*m := by ring
      _ < 384*b0+384*Bc*m := by omega
      _ = _ := by ring
  apply below _ pos m9
  rw [cap]
  have big : 384*W19 (c+2^S*3^E*m) < 384*(1024*(b0+Bc*m)) := by
    calc
      _ ≤ 384*(fee19 c S E*(c+2^S*3^E*m)) := Nat.mul_le_mul_left 384 hprice
      _ = (384*fee19 c S E)*(c+2^S*3^E*m) := by ring
      _ ≤ (1024*wW c S E)*(c+2^S*3^E*m) := Nat.mul_le_mul_right _ ratio
      _ = 1024*(wW c S E*(c+2^S*3^E*m)) := by ring
      _ < 1024*(384*(b0+Bc*m)) := Nat.mul_lt_mul_of_pos_left old (by decide)
      _ = _ := by ring
  omega
section Sound
variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp
private theorem helper19_iff (b0 Bc m : ℕ) (h : ℕ × ℕ × ℕ) (hok : okW b0 Bc h=true)
    (hs : safe19 h=true) (cap : W19 (b0+Bc*m)=1024*(b0+Bc*m))
    (below : TriplingAgreementBelowWith W19 P (b0+Bc*m)) :
    P ((arm h.1 h.2.1 h.2.2).1+3^(arm h.1 h.2.1 h.2.2).2*m) ↔
    P ((arm (9*h.1-1) h.2.1 (h.2.2+2)).1+3^(arm (9*h.1-1) h.2.1 (h.2.2+2)).2*m) := by
  have q := buy19 b0 Bc m h hok hs cap below
  obtain ⟨c,S,E⟩ := h
  dsimp only at hok q ⊢
  have ht : tariff c S E ≠ 0 := by
    simp only [okW,Bool.and_eq_true,decide_eq_true_eq] at hok
    intro he; apply hok.1.1; simp only [wW,he,ite_true]
  have c1 : 1 ≤ c := by
    have := (tariff_spec c S E 0 ht).2.1
    simp only [Nat.mul_zero,Nat.add_zero] at this
    omega
  have e9 : 9*(c+2^S*3^E*m)-1=(9*c-1)+2^S*3^(E+2)*m := by
    have : 9*(2^S*3^E*m)=2^S*3^(E+2)*m := by ring
    omega
  rw [e9] at q
  rw [← arm_iff hp, ← arm_iff hp]
  exact q
private theorem walk19_sound (b0 Bc m : ℕ) (cap : W19 (b0+Bc*m)=1024*(b0+Bc*m))
    (below : TriplingAgreementBelowWith W19 P (b0+Bc*m)) :
    ∀ (cert : List (ℕ × ℕ × ℕ)) (cur fin : ℕ × ℕ), cert.all (okW b0 Bc)=true →
      cert.all safe19=true → walk cur cert=some fin →
      (P (cur.1+3^cur.2*m) ↔ P (fin.1+3^fin.2*m)) := by
  intro cert
  induction cert with
  | nil => intro cur fin _ _ hw; simp only [walk,Option.some.injEq] at hw; rw [hw]
  | cons h rest ih =>
    intro cur fin hall hsafe hw
    simp only [List.all_cons,Bool.and_eq_true] at hall hsafe
    have hh := helper19_iff hp b0 Bc m h hall.1 hsafe.1 cap below
    simp only [walk] at hw
    by_cases h1 : cur=arm h.1 h.2.1 h.2.2
    · rw [ite_eq_left h1] at hw
      rw [h1]; exact hh.trans (ih _ _ hall.2 hsafe.2 hw)
    · rw [ite_eq_right h1] at hw
      by_cases h2 : cur=arm (9*h.1-1) h.2.1 (h.2.2+2)
      · rw [ite_eq_left h2] at hw
        rw [h2]; exact hh.symm.trans (ih _ _ hall.2 hsafe.2 hw)
      · rw [ite_eq_right h2] at hw
        exact absurd hw (by simp)
private theorem class19_sound (a t r : ℕ) (cert : List (ℕ × ℕ × ℕ)) (hc : checkW a t r cert = true) (hs : cert.all safe19 = true)
    (ha : 8 ≤ a) (i n m : ℕ) (hh : 272 + 432*i = 2^a*n) (hm : n = r + 27*2^t*m)
    (below : TriplingAgreementBelowWith W19 P (91 + 144*i)) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) := by
  have cap := caller19 i a n ha hh
  simp only [checkW, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨h3, hall⟩, hw⟩ := hc
  set b0 := (1 + 2^a*r)/3 with hb0
  have e3 : 3*b0 = 1 + 2^a*r := by omega
  have hb : 91 + 144*i = b0 + 9*2^(a+t)*m := by
    have h1 : 3*(91 + 144*i) = 1 + (272 + 432*i) := by ring
    rw [hh, hm] at h1
    have h2 : 1 + 2^a*(r + 27*2^t*m) = 3*(b0 + 9*2^(a+t)*m) := by
      rw [mul_add 3, e3, pow_add]; ring
    omega
  rw [hb] at below cap ⊢
  have lo : P (b0 + 9*2^(a+t)*m) ↔ P ((arm b0 (a+t) 2).1 + 3^(arm b0 (a+t) 2).2*m) := by
    rw [show b0 + 9*2^(a+t)*m = b0 + 2^(a+t)*3^2*m by ring]
    exact arm_iff hp _ _ _ _
  have b1 : 1 ≤ b0 := by
    have : 1 ≤ 2^a*r ∨ 2^a*r = 0 := by omega
    omega
  have up : P (9*(b0 + 9*2^(a+t)*m) - 1) ↔
      P ((arm (9*b0-1) (a+t) 4).1 + 3^(arm (9*b0-1) (a+t) 4).2*m) := by
    have : 9*(b0 + 9*2^(a+t)*m) - 1 = (9*b0 - 1) + 2^(a+t)*3^4*m := by
      have : 9*(9*2^(a+t)*m) = 2^(a+t)*3^4*m := by ring
      omega
    rw [this]
    exact arm_iff hp _ _ _ _
  rw [lo, up]
  exact walk19_sound hp b0 _ m cap below cert _ _ hall hs hw

/-- **Soundness of a checked dyadic cover.** -/
private theorem cov19_sound (a : ℕ) (ha : 8 ≤ a) :
    ∀ (cv : CovW) (r t : ℕ), covW a r t cv = true → safeTree cv = true → ∀ i n m,
      272 + 432*i = 2^a*n → n = r + 27*2^t*m →
      TriplingAgreementBelowWith W19 P (91 + 144*i) →
      (P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1)) := by
  intro cv
  induction cv with
  | leaf L =>
    intro r t hcov hsafe i n m h hm below
    simp only [covW] at hcov
    exact class19_sound hp a t r L hcov hsafe ha i n m h hm below
  | split l q ihl ihq =>
    intro r t hcov hsafe i n m h hm below
    simp only [covW, Bool.and_eq_true] at hcov
    obtain ⟨hl, hq⟩ := hcov
    simp only [safeTree,Bool.and_eq_true] at hsafe
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ihl r (t+1) hl hsafe.1 i n k h (by rw [hm, hk, pow_succ]; ring) below
    · exact ihq (r + 27*2^t) (t+1) hq hsafe.2 i n k h (by rw [hm, hk, pow_succ]; ring) below

end Sound
private theorem q303_height35_W19 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (i n : ℕ)
    (hn : n % 2 = 1) (h : 272 + 432*i = 2^35*n)
    (below : TriplingAgreementBelowWith W19 P (91 + 144*i)) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) := by
  have h27 : n % 27 = 4 := by
    have e : (2^35*n) % 27 = 2 := by rw [← h]; clear h below; omega
    rw [Nat.mul_mod, show (2:ℕ)^35 % 27 = 14 by norm_num] at e
    clear h below; omega
  obtain ⟨m, hm⟩ : ∃ m, n = 31 + 54*m := ⟨n / 54, by clear h below; omega⟩
  exact cov19_sound hp 35 (by norm_num) T35 31 1 ok35 safe35 i n m h (by rw [hm]; ring) below

private theorem q303_height33_W19 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (i n : ℕ)
    (hn : n % 2 = 1) (h : 272 + 432*i = 2^33*n)
    (below : TriplingAgreementBelowWith W19 P (91 + 144*i)) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) := by
  have h27 : n % 27 = 16 := by
    have e : (2^33*n) % 27 = 2 := by rw [← h]; clear h below; omega
    rw [Nat.mul_mod, show (2:ℕ)^33 % 27 = 17 by norm_num] at e
    clear h below; omega
  obtain ⟨m, hm⟩ : ∃ m, n = 43 + 54*m := ⟨n / 54, by clear h below; omega⟩
  exact cov19_sound hp 33 (by norm_num) T33 43 1 ok33 safe33 i n m h (by rw [hm]; ring) below

private theorem q303_height31_W19 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (i n : ℕ)
    (hn : n % 2 = 1) (h : 272 + 432*i = 2^31*n)
    (below : TriplingAgreementBelowWith W19 P (91 + 144*i)) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) := by
  have h27 : n % 27 = 10 := by
    have e : (2^31*n) % 27 = 2 := by rw [← h]; clear h below; omega
    rw [Nat.mul_mod, show (2:ℕ)^31 % 27 = 11 by norm_num] at e
    clear h below; omega
  obtain ⟨m, hm⟩ : ∃ m, n = 37 + 54*m := ⟨n / 54, by clear h below; omega⟩
  exact cov19_sound hp 31 (by norm_num) T31 37 1 ok31 safe31 i n m h (by rw [hm]; ring) below


open ThreeSaturated224Nineteen
private theorem odd_exact (a x n : ℕ) (eq : x=2^a*n) (hn : ¬2^(a+1) ∣ x) : n%2=1 := by
  by_contra h
  have he : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨m,hm⟩ := he
  apply hn
  rw [eq,hm,pow_succ]
  exact ⟨m,by ring⟩
theorem residue_agreement_iff_remaining
    {P : ℕ → Prop} (hp : ∀ n : ℕ, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n%9=1 → (P n ↔ P (9*n-1))) ↔
    ((∀ k : ℕ, ¬2^19 ∣ 56+72*k →
        TriplingAgreementBelowWith W19 P (244+288*k) →
        (P (244+288*k) ↔ P (9*(244+288*k)-1))) ∧
     (∀ i : ℕ,
        ¬(((2^31 ∣ 272+432*i) ∧ ¬2^32 ∣ 272+432*i) ∨
          ((2^33 ∣ 272+432*i) ∧ ¬2^34 ∣ 272+432*i) ∨
          ((2^35 ∣ 272+432*i) ∧ ¬2^36 ∣ 272+432*i) ∨
          (2^37 ∣ 272+432*i)) →
        TriplingAgreementBelowWith W19 P (91+144*i) →
        (P (91+144*i) ↔ P (9*(91+144*i)-1))) ∧
     (∀ h : ℕ,
        ¬((2^38 ∣ 46+162*h) ∨
          ((2^32 ∣ 46+162*h) ∧ ¬2^33 ∣ 46+162*h) ∨
          ((2^34 ∣ 46+162*h) ∧ ¬2^35 ∣ 46+162*h) ∨
          ((2^36 ∣ 46+162*h) ∧ ¬2^37 ∣ 46+162*h) ∨
          (2^61 ∣ 56+216*h)) →
        TriplingAgreementBelowWith W19 P (82+288*h) →
        (P (82+288*h) ↔ P (9*(82+288*h)-1)))) := by
  constructor
  · intro all
    exact ⟨fun k _ _ => all _ (by omega) (by omega),
      fun i _ _ => all _ (by omega) (by omega),
      fun h _ _ => all _ (by omega) (by omega)⟩
  · rintro ⟨h224,h303,h314⟩
    apply (ThreeSaturated224Nineteen.residue_agreement_iff_remaining hp).mpr
    refine ⟨h224,?_,h314⟩
    intro i no37 below
    by_cases h31 : (2^31 ∣ 272+432*i) ∧ ¬2^32 ∣ 272+432*i
    · obtain ⟨n,eq⟩ := h31.1
      exact q303_height31_W19 hp i n (odd_exact 31 _ n eq h31.2) eq below
    by_cases h33 : (2^33 ∣ 272+432*i) ∧ ¬2^34 ∣ 272+432*i
    · obtain ⟨n,eq⟩ := h33.1
      exact q303_height33_W19 hp i n (odd_exact 33 _ n eq h33.2) eq below
    by_cases h35 : (2^35 ∣ 272+432*i) ∧ ¬2^36 ∣ 272+432*i
    · obtain ⟨n,eq⟩ := h35.1
      exact q303_height35_W19 hp i n (odd_exact 35 _ n eq h35.2) eq below
    exact h303 i (by tauto) below

#print axioms residue_agreement_iff_remaining
end CollatzConjecture.ThreeLow303Nineteen
