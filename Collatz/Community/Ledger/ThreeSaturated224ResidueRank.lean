import Collatz.Community.Ledger.ThreeRaised303ResidueRank
import Collatz.Community.Ledger.ThreeRow224From22
import Collatz.Community.Ledger.ThreeRow224Height20

/-! # Three callbacks with a saturated row-224 parent

At an exact row-224 height of 20 or 22 through 26, the parent reaches the
common bound of 384 times its original rank. The original row-224 theorems
therefore apply at this same parent. The other paid sectors keep their
original gates and ordinary label comparisons. The remaining row-224
callback covers heights below 20 and height 21.
-/

namespace CollatzConjecture.ThreeSaturated224ResidueRank

open TriplingNineStackedThree ThreeRaised303ResidueRank

def W224 (b : ℕ) : ℕ :=
  if b % 288 = 244 ∧
      (((2 ^ 20 ∣ 56 + 72 * (b / 288)) ∧
          ¬ (2 ^ 21 ∣ 56 + 72 * (b / 288))) ∨
       ((2 ^ 22 ∣ 56 + 72 * (b / 288)) ∧
          ¬ (2 ^ 27 ∣ 56 + 72 * (b / 288)))) then
    384 * TriplingNineStackedThree.rank b
  else
    ThreeRaised303ResidueRank.W274 b

private abbrev Marked (k : ℕ) : Prop :=
  ((2^20 ∣ 56+72*k) ∧ ¬ (2^21 ∣ 56+72*k)) ∨
  ((2^22 ∣ 56+72*k) ∧ ¬ (2^27 ∣ 56+72*k))

private theorem old_cap (b : ℕ) : W274 b ≤ 384*rank b := by
  unfold W274
  split
  · exact Nat.mul_le_mul_right _ (by decide)
  · exact residueRank_cap b

private theorem new_cap (b : ℕ) : W224 b ≤ 384*rank b := by
  unfold W224
  split
  · exact le_rfl
  · exact old_cap b

private theorem old_le_new (b : ℕ) : W274 b ≤ W224 b := by
  unfold W224
  split
  · exact old_cap b
  · exact le_rfl

private theorem outside224 {b : ℕ} (h : b%288≠244) : W224 b=W274 b := by
  simp [W224, h]

private theorem new_off_bottom {b : ℕ} (off : ¬ Bottom b) : W224 b=384*rank b := by
  have row224 : b%288≠244 := fun x => off (Or.inl x)
  have row303 : b%144≠91 := fun x => off (Or.inr (Or.inl x))
  rw [outside224 row224]
  simpa [W274, row303] using residueRank_off_bottom off

private theorem indexed224 (k : ℕ) :
    W224 (244+288*k) =
      (if Marked k then 384*rank (244+288*k) else W274 (244+288*k)) := by
  simp only [W224, Marked, show (244+288*k)%288=244 by omega,
    show (244+288*k)/288=k by omega, true_and]

private theorem full_at_mark {k : ℕ} (inside : Marked k) :
    W224 (244+288*k)=384*rank (244+288*k) := by
  rw [indexed224, ite_eq_left inside]

private theorem original_at_full {P : ℕ → Prop} {b : ℕ}
    (full : W224 b=384*rank b) (below : TriplingAgreementBelowWith W224 P b) :
    TriplingAgreementBelowWith rank P b := by
  intro c positive unit smaller
  apply below c positive unit
  calc W224 c ≤ 384*rank c := new_cap c
       _ < 384*rank b := Nat.mul_lt_mul_of_pos_left smaller (by decide)
       _ = W224 b := full.symm

private theorem unmarked_low {k : ℕ} (low : ¬ 256 ∣ 56+72*k) : ¬ Marked k := by
  rintro (⟨h, _⟩ | ⟨h, _⟩)
  · exact low (dvd_trans (by decide : 256 ∣ (2:ℕ)^20) h)
  · exact low (dvd_trans (by decide : 256 ∣ (2:ℕ)^22) h)

private theorem unmarked_high {k : ℕ} (high : 2^27 ∣ 56+72*k) : ¬ Marked k := by
  rintro (⟨_, h⟩ | ⟨_, h⟩)
  · exact h (dvd_trans (by decide : (2:ℕ)^21 ∣ 2^27) high)
  · exact h high

private theorem even_of_not_odd (m : ℕ) (h : m%2≠1) : m=2*(m/2) := by
  omega

private theorem odd_at_twenty {x m : ℕ} (eq : x=2^20*m) (stop : ¬ 2^21 ∣ x) :
    m%2=1 := by
  by_contra h
  apply stop
  refine ⟨m/2, ?_⟩
  rw [eq, show (2:ℕ)^21=2^20*2 by decide, Nat.mul_assoc]
  exact congrArg (fun z : ℕ => 2^20*z) (even_of_not_odd m h)

private theorem lower_power_dvd {j n x : ℕ} (s : ℕ) (hs : s≤j) (eq : x=2^j*n) :
    2^s ∣ x := by
  obtain ⟨d,rfl⟩ : ∃ d, j=s+d := ⟨j-s,by omega⟩
  exact ⟨2^d*n, by rw [eq, pow_add, Nat.mul_assoc]⟩

/-- The row-224 index advances by a multiple of 32. A centre whose own
address is nonzero modulo 256 therefore stays outside both marked bands. -/
private theorem lift_unchanged (c S E n : ℕ) (hs : 10≤S) (he : 2≤E)
    (centre : c%288≠244 ∨ ∃ k, c=244+288*k ∧ ¬ 256 ∣ 56+72*k) :
    W224 (c+2^S*3^E*n) = W274 (c+2^S*3^E*n) := by
  obtain ⟨s,rfl⟩ : ∃ s, S=10+s := ⟨S-10,by omega⟩
  obtain ⟨e,rfl⟩ : ∃ e, E=2+e := ⟨E-2,by omega⟩
  have period : 2^(10+s)*3^(2+e)*n=9216*(2^s*3^e*n) := by ring
  rw [period]
  rcases centre with off | ⟨k, hk, low⟩
  · exact outside224 (by omega)
  · have index : c+9216*(2^s*3^e*n)=244+288*(k+32*(2^s*3^e*n)) := by omega
    rw [index, indexed224, ite_eq_right (unmarked_low (by omega))]

private theorem preserved_buy {P : ℕ → Prop} {b d : ℕ}
    (below : TriplingAgreementBelowWith W224 P b) (positive : 0<d) (unit : d%9=1)
    (fixed : W224 d=W274 d) (price : W274 d<W274 b) : P d ↔ P (9*d-1) := by
  apply below d positive unit
  rw [fixed]
  exact price.trans_le (old_le_new b)

open private rank_224 rank_303 rank_314 rank_unchanged from Collatz.Community.Ledger.ThreeRaised303ResidueRank

section Row224

open ThreeRow224ResidueRank
open private index_form from Collatz.Community.Ledger.ThreeRow224ResidueRank

private theorem buy_parent {P : ℕ → Prop} {k d i : ℕ}
    (below : TriplingAgreementBelowWith W224 P (244+288*k))
    (index : d=91+144*i) (phase : i%8=3) (smaller : d<244+288*k) :
    P d ↔ P (9*d-1) := by
  have parent_price : W274 d=81*d := by
    rw [index,rank_303,ite_eq_right (by omega : i%8≠5)]
  have source_floor : 81*(244+288*k)≤W274 (244+288*k) := by
    rw [rank_224]
    split <;> omega
  apply preserved_buy below (by omega) (by omega) (outside224 (by omega))
  rw [parent_price]
  omega

private theorem paid224 {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k j n : ℕ) (hj : 27 ≤ j)
    (equation : 56 + 72*k = 2^j*n)
    (below : TriplingAgreementBelowWith
      W224 P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  obtain ⟨v,hk⟩ := index_form (by omega : 7≤j) equation
  have lower := buy_parent (d:=307+216*k) (i:=3+24*v) below (by omega) (by omega) (by omega)
  have upper := buy_parent (d:=235+288*k) (i:=3+32*v) below (by omega) (by omega) (by omega)
  apply (ThreeSourceNormalForms.src224 hp k j n (by omega) equation).mpr
  have lo := (ThreeRow224Height27.ladder307 hp k j n hj equation).mp lower
  have hi := (ThreeRow224Height27.ladder235 hp k j n (by omega) equation).mp upper
  exact lo.symm.trans hi

end Row224

section Row303

open private source_price fee303 fee224 fee314 tariff_period weighted_price even_chain odd_chain
  from Collatz.Community.Ledger.ThreeRaised303ResidueRank

private theorem buy_gate {P : ℕ → Prop} {i a n : ℕ}
    (equation : 272+432*i=2^a*n)
    (below : TriplingAgreementBelowWith W224 P (91+144*i)) (hn : 1 ≤ n)
    (c S E d w nu j : ℕ)
    (fixed : 10 ≤ S ∧ 2 ≤ E ∧ 0 < c ∧ c%9=1 ∧ 3*w=3^nu ∧
      3*w*c ≤ 2^S ∧ 3^(E+nu)+1 ≤ 274*2^d ∧ (c%288≠244 ∨ c=244))
    (height : S+(d+2*j)=a) (tariff : ∀ z, W274 (c+1152*z)=w*(c+1152*z)) :
    P (c+2^S*3^(E+j)*n) ↔ P (9*(c+2^S*3^(E+j)*n)-1) := by
  obtain ⟨hs,he,positive,unit,scale,constant,base,shape⟩ := fixed
  obtain ⟨z,period⟩ := tariff_period S (E+j) n (by omega) (by omega)
  have price := weighted_price hn equation c S E d w nu j height scale constant base
  have kept := lift_unchanged c S (E+j) n hs (by omega) (by
    rcases shape with off | hc
    · exact Or.inl off
    · exact Or.inr ⟨0, by omega, by decide⟩)
  apply preserved_buy below (by omega) (by rw [period]; omega) kept
  rw [source_price (by omega) equation]
  have exact_price : W274 (c+2^S*3^(E+j)*n)=w*(c+2^S*3^(E+j)*n) := by
    rw [period,tariff]
  rwa [exact_price]

private theorem paid303 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (i a n : ℕ) (hn : n%2=1) (high : 44≤a ∨ a=40 ∨ a=42)
    (equation : 272+432*i=2^a*n)
    (below : TriplingAgreementBelowWith W224 P (91+144*i)) :
    P (91+144*i) ↔ P (9*(91+144*i)-1) := by
  apply (ThreeSourceNormalForms.src303 hp i a n (by omega) equation).mpr
  by_cases even : a%2=0
  · obtain ⟨j,rfl⟩ : ∃ j, a=40+2*j := ⟨(a-40)/2, by omega⟩
    have buy := buy_gate equation below (by omega : 1≤n)
    have q1 := buy 523 24 10 16 81 5 j (by decide) (by omega) (fun z => fee303 3 z (by decide))
    have q2 := buy 667 37 2 3 81 5 j (by decide) (by omega) (fun z => fee303 4 z (by decide))
    have q3 := buy 244 29 7 11 81 5 j (by decide) (by omega) fee224
    have q4 := buy 82 29 6 11 243 6 j (by decide) (by omega) fee314
    have q5 := buy 91 18 13 22 81 5 j (by decide) (by omega) (fun z => fee303 0 z (by decide))
    rw [show 40+2*j-1=39+2*j by omega, show 40+2*j+1=41+2*j by omega]
    exact even_chain hp j n hn q1 q2 q3 q4 q5
  · obtain ⟨j,rfl⟩ : ∃ j, a=45+2*j := ⟨(a-45)/2, by omega⟩
    have buy := buy_gate equation below (by omega : 1≤n)
    have q1 := buy 91 37 4 8 81 5 j (by decide) (by omega) (fun z => fee303 0 z (by decide))
    have q2 := buy 235 32 8 13 81 5 j (by decide) (by omega) (fun z => fee303 1 z (by decide))
    have q3 := buy 82 40 2 5 243 6 j (by decide) (by omega) fee314
    have q4 := buy 91 29 9 16 81 5 j (by decide) (by omega) (fun z => fee303 0 z (by decide))
    rw [show 45+2*j-1=44+2*j by omega, show 45+2*j+1=46+2*j by omega]
    exact odd_chain hp j n hn q1 q2 q3 q4

end Row303

section Row314

open ThreeCentre314 ThreeSourceNormalForms ThreeCentre314ResidueRank
open private key_first key_second gate_index first_tariff second_tariff physical_price
  from Collatz.Community.Ledger.ThreeCentre314ResidueRank

private theorem buy314 {P : ℕ → Prop} {h d k : ℕ}
    (below : TriplingAgreementBelowWith W224 P (82+288*h))
    (positive : 0<d) (unit : d%9=1) (index : d=244+288*k)
    (tariff : k%12≠9) (small : d<3*(82+288*h)) (fixed : W224 d=W274 d) : P d ↔ P (9*d-1) := by
  have gate : W274 d = 81*d := by simp [index, rank_224, tariff]
  have floor : 243*(82+288*h) ≤ W274 (82+288*h) := by
    rw [rank_314]
    split <;> omega
  apply preserved_buy below positive unit fixed
  rw [gate]
  omega

private theorem paid314 {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (h a n : ℕ) (ha : 49 ≤ a)
    (equation : 46 + 162*h = 2^a*n)
    (below : TriplingAgreementBelowWith
      W224 P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with zero | pos
    · rw [zero, Nat.mul_zero] at equation
      omega
    · exact pos
  obtain ⟨q, hq, parity⟩ : ∃ q, q≤1 ∧ (a+1)%2=q := ⟨(a+1)%2, by omega, rfl⟩
  obtain ⟨F, height⟩ : ∃ F, 2*F+49+q=a := ⟨(a-49-q)/2, by omega⟩
  let G := 2*F+46+q
  have first : P (1+2^G*n) ↔ P (1+2^(G+3)*n) := by
    apply (ladder6004 hp G (45+q) (F+4) n (by dsimp [G]; omega) (by dsimp [G]; omega)).mp
    obtain ⟨_, unit, positive⟩ := gate_facts 6004 (45+q) (F+4) n
      (by decide) (by decide) (by decide) (by omega) (by omega)
    apply buy314 (k := 20+2^(40+q)*3^(F+2)*n) below positive unit _ (first_tariff F q n)
      (physical_price h a n 6004 (45+q) (F+4) (2*F+8) equation hn (by omega)
        (le_trans (by decide : 3*6004 ≤ (2:ℕ)^45) (Nat.pow_le_pow_right (by decide) (by omega)))
        (key_first F))
      (lift_unchanged 6004 (45+q) (F+4) n (by omega) (by omega) (Or.inr ⟨20, by decide, by decide⟩))
    rw [show 45+q = (40+q)+5 by omega, show F+4 = (F+2)+2 by omega]
    exact gate_index 6004 20 (40+q) (F+2) n (by decide)
  have second : P (1+2^G*n) ↔ P (1+2^(G+7)*n) := by
    apply (ladder532 hp G (48+q) (F+2) n (by dsimp [G]; omega) (by dsimp [G]; omega)).mp
    obtain ⟨_, unit, positive⟩ := gate_facts 532 (48+q) (F+2) n
      (by decide) (by decide) (by decide) (by omega) (by omega)
    apply buy314 (k := 1+2^(43+q)*3^F*n) below positive unit _
      (second_tariff h F q n (by rw [height]; exact equation))
      (physical_price h a n 532 (48+q) (F+2) (2*F+5) equation hn (by omega)
        (le_trans (by decide : 3*532 ≤ (2:ℕ)^48) (Nat.pow_le_pow_right (by decide) (by omega)))
        (key_second F))
      (lift_unchanged 532 (48+q) (F+2) n (by omega) (by omega) (Or.inr ⟨1, by decide, by decide⟩))
    rw [show 48+q = (43+q)+5 by omega]
    exact gate_index 532 1 (43+q) F n (by decide)
  rw [show G+3 = a by dsimp [G]; omega] at first
  rw [show G+7 = a+4 by dsimp [G]; omega] at second
  exact (src314 hp h a n equation).mpr (first.symm.trans second)

end Row314

private theorem paid_aligned {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h j n : ℕ) (hj : 61 ≤ j) (hk : 56 + 216*h = 2^j*n)
    (below : TriplingAgreementBelowWith W224 P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.mul_zero] at hk; omega
    · exact h0
  have h4 : h % 4 = 3 := by
    obtain ⟨q, hq⟩ : ∃ q, 2^j = 32*q :=
      ⟨2^(j-5), by rw [show (32:ℕ) = 2^5 by norm_num, ← pow_add]; congr 1; omega⟩
    have hk2 := hk
    rw [hq, mul_assoc] at hk2
    omega
  have rb : W274 (82 + 288*h) = 384*(82 + 288*h) := by
    rw [rank_314, ite_eq_left h4]
  have hc : P (244 + 864*h) ↔ P (9*(244 + 864*h) - 1) := by
    have high : 2^27 ∣ 56+72*(3*h) :=
      lower_power_dvd 27 (by omega : 27≤j) (by simpa only [show 56+72*(3*h)=56+216*h by ring] using hk)
    have fixed : W224 (244+864*h)=W274 (244+864*h) := by
      rw [show 244+864*h=244+288*(3*h) by ring, indexed224, ite_eq_right (unmarked_high high)]
    apply preserved_buy below (by omega) (by omega) fixed
    rw [rank_unchanged (by omega), rank_unchanged (by omega)]
    have lt := TriplingNineStackedThree.aligned_224_lt h
    rwa [show 244 + 288*(3*h) = 244 + 864*h by ring] at lt
  have hg : P (ThreeSourceNormalForms.D (j+1) n) ↔ P (9*ThreeSourceNormalForms.D (j+1) n - 1) := by
    obtain ⟨pos, m9, _⟩ := ThreeOriginalPrices.D_facts (j+1) n (by omega)
    obtain ⟨r, F, hr, hGF, hD⟩ := ThreeOriginalPrices.D_shape (j+1) n (by omega)
    have fixed : W224 (ThreeSourceNormalForms.D (j+1) n)=W274 (ThreeSourceNormalForms.D (j+1) n) := by
      rw [hD]
      exact lift_unchanged 7444 (31+r) F n (by omega) (by omega) (Or.inr ⟨25, by decide, by decide⟩)
    apply preserved_buy below pos m9 fixed
    have hrow : ThreeSourceNormalForms.D (j+1) n % 288 = 244 := by
      rw [hD]
      exact (ThreeGradeLadder.rows 4 2 (31+r) F n (by omega) (by omega) (by omega) (by omega)).2
    have lt : ThreeSourceNormalForms.D (j+1) n < 20 + 2^(31+r+(j-29-r))*n := by
      rw [hD]
      have kk : 3^0*3^F < 2^(j-29-r) :=
        ThreeOriginalPrices.key 8 0 19 F _ (by norm_num)
          (lt_of_lt_of_le (show 3^0*3^19 < 2^31 by norm_num)
            (Nat.pow_le_pow_right (by norm_num) (by omega))) (by omega)
      have := ThreeOriginalPrices.price 0 r F (j-29-r) n 7424 hn (by norm_num) kk
      simp only [pow_zero, one_mul] at this
      omega
    have hB : 4*(2^j*n) = 2^(31+r+(j-29-r))*n := by
      rw [show 31+r+(j-29-r) = j+2 by omega]; ring
    obtain ⟨d, hd⟩ : ∃ d, ThreeSourceNormalForms.D (j+1) n = d := ⟨_, rfl⟩
    rw [hd] at hrow lt ⊢
    have rD : W274 d ≤ 128*d := by
      have e : d = 244 + 288*(d / 288) := by omega
      rw [e, rank_224]
      split_ifs <;> omega
    rw [rb]
    omega
  exact ThreeAlignedDefect.aligned_transfer hp h j n (by omega) hk hc hg

open private odd_factor pow_two_dvd_factor from Collatz.Community.Ledger.ThreeRaised303ResidueRank

theorem residue_agreement_iff_remaining
    {P : ℕ → Prop}
    (hp : ∀ n : ℕ, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 →
      (P n ↔ P (9 * n - 1))) ↔
    ((∀ k : ℕ,
        ¬ (((2 ^ 20 ∣ 56 + 72 * k) ∧ ¬ (2 ^ 21 ∣ 56 + 72 * k)) ∨
          (2 ^ 22 ∣ 56 + 72 * k)) →
        TriplingAgreementBelowWith W224 P (244 + 288 * k) →
        (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1))) ∧
     (∀ i : ℕ,
        ¬ ((2 ^ 44 ∣ 272 + 432 * i) ∨
          ((2 ^ 40 ∣ 272 + 432 * i) ∧ ¬ (2 ^ 41 ∣ 272 + 432 * i)) ∨
          ((2 ^ 42 ∣ 272 + 432 * i) ∧ ¬ (2 ^ 43 ∣ 272 + 432 * i))) →
        TriplingAgreementBelowWith W224 P (91 + 144 * i) →
        (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1))) ∧
     (∀ h : ℕ,
        ¬ ((2 ^ 49 ∣ 46 + 162 * h) ∨ (2 ^ 61 ∣ 56 + 216 * h)) →
        TriplingAgreementBelowWith W224 P (82 + 288 * h) →
        (P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1)))) := by
  constructor
  · intro all
    exact ⟨fun k _ _ => all _ (by omega) (by omega),
           fun i _ _ => all _ (by omega) (by omega),
           fun h _ _ => all _ (by omega) (by omega)⟩
  · rintro ⟨row224, row303, row314⟩ n pn an
    apply agreement_of_rank_change hp (W := W224) (M := 384) (by decide)
      (fun c _ _ => new_cap c) (fun _ _ _ off => new_off_bottom off) ?_ pn an
    intro b _ _ _ bottom below
    rcases bottom with h224 | h303 | h314
    · obtain ⟨k, rfl⟩ : ∃ k, b=244+288*k := ⟨b/288, by omega⟩
      by_cases high27 : 2^27 ∣ 56+72*k
      · obtain ⟨m, eq⟩ := high27
        exact paid224 hp k 27 m (by decide) eq below
      by_cases high22 : 2^22 ∣ 56+72*k
      · have full := full_at_mark (Or.inr ⟨high22, high27⟩ : Marked k)
        obtain ⟨m, eq⟩ := high22
        exact ThreeRow224From22.q224_from22 hp k m eq (original_at_full full below)
      by_cases exact20 : (2^20 ∣ 56+72*k) ∧ ¬ (2^21 ∣ 56+72*k)
      · have full := full_at_mark (Or.inl exact20 : Marked k)
        obtain ⟨m, eq⟩ := exact20.1
        have odd := odd_at_twenty eq exact20.2
        exact ThreeRow224Height20.q224_height20 hp k m odd eq (original_at_full full below)
      exact row224 k (fun p => p.elim exact20 high22) below
    · obtain ⟨i, rfl⟩ : ∃ i, b=91+144*i := ⟨b/144, by omega⟩
      by_cases high : 2^44 ∣ 272+432*i ∨
          (2^40 ∣ 272+432*i ∧ ¬2^41 ∣ 272+432*i) ∨
          (2^42 ∣ 272+432*i ∧ ¬2^43 ∣ 272+432*i)
      · obtain ⟨a, m, odd, eq⟩ := odd_factor (272+432*i) (by omega)
        have test (r : ℕ) : 2^r ∣ 272+432*i ↔ r≤a := by
          rw [eq, pow_two_dvd_factor r a m odd]
        simp only [test] at high
        exact paid303 hp i a m odd (by omega) eq below
      · exact row303 i high below
    · obtain ⟨h, rfl⟩ : ∃ h, b=82+288*h := ⟨b/288, by omega⟩
      by_cases own : 2^49 ∣ 46+162*h
      · obtain ⟨m, eq⟩ := own
        exact paid314 hp h 49 m (by decide) eq below
      by_cases companion : 2^61 ∣ 56+216*h
      · obtain ⟨m, eq⟩ := companion
        exact paid_aligned hp h 61 m (by decide) eq below
      exact row314 h (fun p => p.elim own companion) below

#print axioms W224
#print axioms residue_agreement_iff_remaining

end CollatzConjecture.ThreeSaturated224ResidueRank
