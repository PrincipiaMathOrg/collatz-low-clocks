import Collatz.Community.Ledger.ThreeChain303
import Collatz.Community.Ledger.TriplingNineStackedThreeRankChange

/-! # Row 303 at the residue rank

The five even-height parents and four odd-height parents follow the ordinary
arms of `ThreeChain303`. Lowering their ternary exponents by two gives chains
at exact even heights from 46 and exact odd heights from 49. At these heights
the source has residue multiplier 122. Each parent is purchased strictly below
that same source in the residue rank.
-/

namespace CollatzConjecture.ThreeChain303ResidueRank

open ThreeChain303 TriplingNineStackedThree

private theorem source_price {i a n : ℕ} (ha : 7 ≤ a) (equation : 272+432*i=2^a*n) :
    residueRank (91+144*i) = 122*(91+144*i) := by
  obtain ⟨r,rfl⟩ : ∃ r, a = r+7 := ⟨a-7,by omega⟩
  rw [show (2:ℕ)^(r+7)*n=128*(2^r*n) by ring] at equation
  rw [residueRank_303, ite_eq_left (by omega : i%8=5)]

private theorem fee303 (i z : ℕ) (hi : i%8 ≠ 5) :
    residueRank ((91+144*i)+3456*z) = 81*((91+144*i)+3456*z) := by
  rw [show (91+144*i)+3456*z = 91+144*(i+24*z) by omega, residueRank_303,
      ite_eq_right (by omega : (i+24*z)%8 ≠ 5)]

private theorem fee224 (z : ℕ) :
    residueRank (244+3456*z)=81*(244+3456*z) := by
  rw [show 244+3456*z=244+288*(12*z) by omega, residueRank_224,
      ite_eq_right (by omega : (12*z)%12 ≠ 9)]

private theorem fee314 (z : ℕ) :
    residueRank (82+3456*z)=243*(82+3456*z) := by
  rw [show 82+3456*z=82+288*(12*z) by omega, residueRank_314,
      ite_eq_right (by omega : (12*z)%4 ≠ 3)]

private theorem tariff_period (S E n : ℕ) (hs : 7 ≤ S) (he : 3 ≤ E) :
    ∃ z : ℕ, 2^S*3^E*n = 3456*z := by
  obtain ⟨s,rfl⟩ : ∃ s, S=7+s := ⟨S-7,by omega⟩
  obtain ⟨e,rfl⟩ : ∃ e, E=3+e := ⟨E-3,by omega⟩
  exact ⟨2^s*3^e*n, by ring⟩

private theorem growing_gap (A d j : ℕ) (base : 3^A+1 ≤ 122*2^d) :
    3^(A+j)+1 ≤ 122*2^(d+2*j) := by
  induction j with
  | zero => simpa using base
  | succ j ih =>
    rw [show A+(j+1)=(A+j)+1 by omega, pow_succ (3:ℕ) (A+j),
        show d+2*(j+1)=(d+2*j)+2 by omega, pow_add (2:ℕ) (d+2*j) 2]
    omega

private theorem weighted_price {i a n : ℕ} (hn : 1 ≤ n) (equation : 272+432*i=2^a*n)
    (c S E d w nu j : ℕ) (height : S+(d+2*j)=a) (scale : 3*w=3^nu)
    (constant : 3*w*c ≤ 2^S) (base : 3^(E+nu)+1 ≤ 122*2^d) :
    w*(c+2^S*3^(E+j)*n) < 122*(91+144*i) := by
  have gap := growing_gap (E+nu) d j base
  have linked := Nat.mul_le_mul_right (2^S*n) gap
  have allowance : 3*w*c ≤ 2^S*n :=
    constant.trans (Nat.le_mul_of_pos_right _ hn)
  have parent : 3*(w*(c+2^S*3^(E+j)*n)) =
      3*w*c + 3^(E+nu+j)*(2^S*n) := by
    rw [show E+nu+j=nu+(E+j) by omega, pow_add (3:ℕ) nu (E+j), ← scale]
    ring
  have lhs : (3^(E+nu+j)+1)*(2^S*n) =
      3^(E+nu+j)*(2^S*n) + 2^S*n := by ring
  have rhs : (122*2^(d+2*j))*(2^S*n)=122*(2^a*n) := by
    rw [← height, pow_add (2:ℕ) S (d+2*j)]
    ring
  rw [lhs,rhs,← equation] at linked
  omega

private theorem buy_gate {P : ℕ → Prop} {i a n : ℕ}
    (equation : 272+432*i=2^a*n)
    (below : TriplingAgreementBelowWith residueRank P (91+144*i)) (hn : 1 ≤ n)
    (c S E d w nu j : ℕ)
    (fixed : 7 ≤ S ∧ 3 ≤ E ∧ 0 < c ∧ c%9=1 ∧ 3*w=3^nu ∧
      3*w*c ≤ 2^S ∧ 3^(E+nu)+1 ≤ 122*2^d)
    (height : S+(d+2*j)=a) (tariff : ∀ z, residueRank (c+3456*z)=w*(c+3456*z)) :
    P (c+2^S*3^(E+j)*n) ↔ P (9*(c+2^S*3^(E+j)*n)-1) := by
  obtain ⟨hs,he,positive,unit,scale,constant,base⟩ := fixed
  obtain ⟨z,period⟩ := tariff_period S (E+j) n hs (by omega)
  have price := weighted_price hn equation c S E d w nu j height scale constant base
  apply below _ (by omega) (by rw [period]; omega)
  rw [source_price (by omega) equation]
  have exact_price : residueRank (c+2^S*3^(E+j)*n)=w*(c+2^S*3^(E+j)*n) := by
    rw [period,tariff]
  rwa [exact_price]

private theorem even_chain {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (j n : ℕ) (hn2 : n % 2 = 1)
    (qe1 : P (523 + 2^24*3^(13+j)*n) ↔ P (9*(523 + 2^24*3^(13+j)*n) - 1))
    (qe2 : P (667 + 2^37*3^(5+j)*n) ↔ P (9*(667 + 2^37*3^(5+j)*n) - 1))
    (qe3 : P (244 + 2^29*3^(10+j)*n) ↔ P (9*(244 + 2^29*3^(10+j)*n) - 1))
    (qe4 : P (82 + 2^29*3^(9+j)*n) ↔ P (9*(82 + 2^29*3^(9+j)*n) - 1))
    (qe5 : P (91 + 2^18*3^(16+j)*n) ↔ P (9*(91 + 2^18*3^(16+j)*n) - 1))
    : P (1 + 2^(45+2*j)*n) ↔ P (1 + 2^(47+2*j)*n) := by
  have L1 : P (1 + 2^(45+2*j)*n) ↔ P (7 + 3^(24+j)*n) := by
    have h1 := lab_odd hp (22+j) n hn2
    rw [show 2*(22+j)+1 = 45+2*j by ring, show 22+j+2 = 24+j by ring] at h1
    exact h1
  have L2 : P (1 + 2^(47+2*j)*n) ↔ P (7 + 3^(25+j)*n) := by
    have h2 := lab_odd hp (23+j) n hn2
    rw [show 2*(23+j)+1 = 47+2*j by ring, show 23+j+2 = 25+j by ring] at h2
    exact h2
  have loe1 : P (523 + 2^24*3^(13+j)*n) ↔ P (155 + 3^(27+j)*n) :=
    arm_odd hp r523_24.1 r523_24.2 (by omega)
  have upe1 : P (9*(523 + 2^24*3^(13+j)*n) - 1) ↔ P (7 + 3^(24+j)*n) :=
    up_even hp (by norm_num) (by norm_num) u523_24.1 u523_24.2 (by norm_num)
      (by norm_num) (by omega) hn2
  have loe2 : P (667 + 2^37*3^(5+j)*n) ↔ P (155 + 3^(27+j)*n) :=
    arm_odd hp r667_37.1 r667_37.2 (by omega)
  have upe2 : P (9*(667 + 2^37*3^(5+j)*n) - 1) ↔ P (7 + 3^(23+j)*n) :=
    up_even hp (by norm_num) (by norm_num) u667_37.1 u667_37.2 (by norm_num)
      (by norm_num) (by omega) hn2
  have loe3 : P (244 + 2^29*3^(10+j)*n) ↔ P (7 + 3^(23+j)*n) :=
    arm_even hp r244_29.1 r244_29.2 (by norm_num) (by norm_num) (by omega) hn2
  have upe3 : P (9*(244 + 2^29*3^(10+j)*n) - 1) ↔ P (547 + 3^(29+j)*n) :=
    up_even hp (by norm_num) (by norm_num) u244_29.1 u244_29.2 (by norm_num)
      (by norm_num) (by omega) hn2
  have loe4 : P (82 + 2^29*3^(9+j)*n) ↔ P (1699 + 3^(30+j)*n) :=
    arm_even hp r82_29.1 r82_29.2 (by norm_num) (by norm_num) (by omega) hn2
  have upe4 : P (9*(82 + 2^29*3^(9+j)*n) - 1) ↔ P (547 + 3^(29+j)*n) :=
    up_even hp (by norm_num) (by norm_num) u82_29.1 u82_29.2 (by norm_num)
      (by norm_num) (by omega) hn2
  have loe5 : P (91 + 2^18*3^(16+j)*n) ↔ P (1699 + 3^(30+j)*n) :=
    arm_even hp r91_18.1 r91_18.2 (by norm_num) (by norm_num) (by omega) hn2
  have upe5 : P (9*(91 + 2^18*3^(16+j)*n) - 1) ↔ P (7 + 3^(25+j)*n) :=
    up_odd hp (by norm_num) (by norm_num) u91_18.1 u91_18.2 (by omega)
  exact L1.trans (((upe1.symm.trans (qe1.symm.trans loe1)).trans
    ((loe2.symm.trans (qe2.trans upe2)).trans
    ((loe3.symm.trans (qe3.trans upe3)).trans
    ((upe4.symm.trans (qe4.symm.trans loe4)).trans
    ((loe5.symm.trans (qe5.trans upe5))))))).trans L2.symm)

private theorem odd_chain {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (j n : ℕ) (hn2 : n % 2 = 1)
    (qo1 : P (91 + 2^37*3^(6+j)*n) ↔ P (9*(91 + 2^37*3^(6+j)*n) - 1))
    (qo2 : P (235 + 2^32*3^(10+j)*n) ↔ P (9*(235 + 2^32*3^(10+j)*n) - 1))
    (qo3 : P (82 + 2^40*3^(4+j)*n) ↔ P (9*(82 + 2^40*3^(4+j)*n) - 1))
    (qo4 : P (91 + 2^29*3^(11+j)*n) ↔ P (9*(91 + 2^29*3^(11+j)*n) - 1))
    : P (1 + 2^(48+2*j)*n) ↔ P (1 + 2^(50+2*j)*n) := by
  have L1 : P (1 + 2^(48+2*j)*n) ↔ P (1 + 3^(24+j)*n) := by
    have h1 := lab_even hp (24+j) n
    rw [show 2*(24+j) = 48+2*j by ring] at h1; exact h1
  have L2 : P (1 + 2^(50+2*j)*n) ↔ P (1 + 3^(25+j)*n) := by
    have h2 := lab_even hp (25+j) n
    rw [show 2*(25+j) = 50+2*j by ring] at h2; exact h2
  have loo1 : P (91 + 2^37*3^(6+j)*n) ↔ P (577 + 3^(31+j)*n) :=
    arm_odd hp r91_37.1 r91_37.2 (by omega)
  have upo1 : P (9*(91 + 2^37*3^(6+j)*n) - 1) ↔ P (1 + 3^(24+j)*n) :=
    up_odd hp (by norm_num) (by norm_num) u91_37.1 u91_37.2 (by omega)
  have loo2 : P (235 + 2^32*3^(10+j)*n) ↔ P (593 + 3^(31+j)*n) :=
    arm_odd hp r235_32.1 r235_32.2 (by omega)
  have upo2 : P (9*(235 + 2^32*3^(10+j)*n) - 1) ↔ P (577 + 3^(31+j)*n) :=
    up_odd hp (by norm_num) (by norm_num) u235_32.1 u235_32.2 (by omega)
  have loo3 : P (82 + 2^40*3^(4+j)*n) ↔ P (5467 + 3^(33+j)*n) :=
    arm_even hp r82_40.1 r82_40.2 (by norm_num) (by norm_num) (by omega) hn2
  have upo3 : P (9*(82 + 2^40*3^(4+j)*n) - 1) ↔ P (593 + 3^(31+j)*n) :=
    up_odd hp (by norm_num) (by norm_num) u82_40.1 u82_40.2 (by omega)
  have loo4 : P (91 + 2^29*3^(11+j)*n) ↔ P (5467 + 3^(33+j)*n) :=
    arm_even hp r91_29.1 r91_29.2 (by norm_num) (by norm_num) (by omega) hn2
  have upo4 : P (9*(91 + 2^29*3^(11+j)*n) - 1) ↔ P (1 + 3^(25+j)*n) :=
    up_odd hp (by norm_num) (by norm_num) u91_29.1 u91_29.2 (by omega)
  exact L1.trans (((upo1.symm.trans (qo1.symm.trans loo1)).trans
    ((upo2.symm.trans (qo2.symm.trans loo2)).trans
    ((upo3.symm.trans (qo3.symm.trans loo3)).trans
    ((loo4.symm.trans (qo4.trans upo4)))))).trans L2.symm)

/-- The literal same-parent residue budget pays row 303 at every exact even
height from 46 and every exact odd height from 49. -/
theorem q303_chain_residue {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (i a n : ℕ) (hn : n % 2 = 1)
    (ha : 48 ≤ a ∨ a = 46)
    (equation : 272 + 432*i = 2^a*n)
    (below : TriplingAgreementBelowWith
      TriplingNineStackedThree.residueRank P (91 + 144*i)) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) := by
  apply (ThreeSourceNormalForms.src303 hp i a n (by omega) equation).mpr
  by_cases even : a%2=0
  · obtain ⟨j,rfl⟩ : ∃ j, a=46+2*j := ⟨(a-46)/2,by omega⟩
    have buy := buy_gate equation below (by omega : 1≤n)
    have q1 := buy 523 24 13 22 81 5 j (by decide) (by omega) (fun z => fee303 3 z (by decide))
    have q2 := buy 667 37 5 9 81 5 j (by decide) (by omega) (fun z => fee303 4 z (by decide))
    have q3 := buy 244 29 10 17 81 5 j (by decide) (by omega) fee224
    have q4 := buy 82 29 9 17 243 6 j (by decide) (by omega) fee314
    have q5 := buy 91 18 16 28 81 5 j (by decide) (by omega) (fun z => fee303 0 z (by decide))
    rw [show 46+2*j-1=45+2*j by omega, show 46+2*j+1=47+2*j by omega]
    exact even_chain hp j n hn q1 q2 q3 q4 q5
  · obtain ⟨j,rfl⟩ : ∃ j, a=49+2*j := ⟨(a-49)/2,by omega⟩
    have buy := buy_gate equation below (by omega : 1≤n)
    have q1 := buy 91 37 6 12 81 5 j (by decide) (by omega) (fun z => fee303 0 z (by decide))
    have q2 := buy 235 32 10 17 81 5 j (by decide) (by omega) (fun z => fee303 1 z (by decide))
    have q3 := buy 82 40 4 9 243 6 j (by decide) (by omega) fee314
    have q4 := buy 91 29 11 20 81 5 j (by decide) (by omega) (fun z => fee303 0 z (by decide))
    rw [show 49+2*j-1=48+2*j by omega, show 49+2*j+1=50+2*j by omega]
    exact odd_chain hp j n hn q1 q2 q3 q4

#print axioms q303_chain_residue

end CollatzConjecture.ThreeChain303ResidueRank
