import Collatz.Community.Ledger.ThreeRow224ResidueRank
import Collatz.Community.Ledger.ThreeChain303ResidueRank
import Collatz.Community.Ledger.ThreeCentre314ResidueRank
import Collatz.Community.Ledger.ThreeAlignedResidueRank

/-! # The Three residual callbacks at the raised row-303 rank

The marked row-303 parents pay the five-gate even chain from height 40 and the
four-gate odd chain from height 45. Each purchase uses its own physical tariff
and the same parent's strict budget. The proof also buys the existing row-224,
own row-314 and aligned row-314 gates at their original addresses.

The residue intervals in the conclusion come from the ordinary arms and
centre ladders of Eric Hou and the Three rank-change induction at bound 384.
The remaining callbacks cover row 224 below height 27, row 303 below 40 and
at 41 and 43, and row 314 below 49 subject to its companion exclusion.
-/

namespace CollatzConjecture.ThreeRaised303ResidueRank

open TriplingNineStackedThree

def W274 (b : ℕ) : ℕ :=
  if b % 144 = 91 ∧ (b / 144) % 8 = 5 then
    274 * TriplingNineStackedThree.rank b
  else
    TriplingNineStackedThree.residueRank b

private theorem rank_cap (b : ℕ) : W274 b ≤ 384 * rank b := by
  unfold W274
  split
  · exact Nat.mul_le_mul_right (rank b) (by decide)
  · exact residueRank_cap b

private theorem rank_unchanged {b : ℕ} (unmarked : b % 144 ≠ 91) :
    W274 b = residueRank b := by
  simp [W274, unmarked]

private theorem rank_off_bottom {b : ℕ} (outside : ¬ Bottom b) :
    W274 b = 384 * rank b := by
  have off303 : b % 144 ≠ 91 := fun h => outside (Or.inr (Or.inl h))
  exact (rank_unchanged off303).trans (residueRank_off_bottom outside)

private theorem rank_303 (i : ℕ) :
    W274 (91 + 144*i) = (if i%8=5 then 274 else 81)*(91 + 144*i) := by
  have row : (91+144*i)%144=91 := by omega
  have index : (91+144*i)/144=i := by omega
  have bottom : Bottom (91+144*i) := Or.inr (Or.inl row)
  by_cases marked : i%8=5
  · simp [W274, row, index, marked, ThreeOriginalPrices.rank_bottom _ bottom]
  · simp [W274, row, index, marked, residueRank_303]

private theorem rank_224 (k : ℕ) :
    W274 (244+288*k) = (if k%12=9 then 128 else 81)*(244+288*k) :=
  (rank_unchanged (by omega)).trans (residueRank_224 k)

private theorem rank_314 (h : ℕ) :
    W274 (82+288*h) = (if h%4=3 then 384 else 243)*(82+288*h) :=
  (rank_unchanged (by omega)).trans (residueRank_314 h)

section Row224

open ThreeRow224ResidueRank
open private index_form from Collatz.Community.Ledger.ThreeRow224ResidueRank

private theorem buy_parent {P : ℕ → Prop} {k d i : ℕ}
    (below : TriplingAgreementBelowWith W274 P (244+288*k))
    (index : d=91+144*i) (phase : i%8=3) (smaller : d<244+288*k) :
    P d ↔ P (9*d-1) := by
  have parent_price : W274 d=81*d := by
    rw [index,rank_303,ite_eq_right (by omega : i%8≠5)]
  have source_floor : 81*(244+288*k)≤W274 (244+288*k) := by
    rw [rank_224]
    split <;> omega
  apply below d (by omega) (by omega)
  rw [parent_price]
  omega

private theorem paid224 {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k j n : ℕ) (hj : 27 ≤ j)
    (equation : 56 + 72*k = 2^j*n)
    (below : TriplingAgreementBelowWith
      W274 P (244 + 288*k)) :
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

open ThreeChain303

private theorem source_price {i a n : ℕ} (ha : 7 ≤ a) (equation : 272+432*i=2^a*n) :
    W274 (91+144*i) = 274*(91+144*i) := by
  obtain ⟨r,rfl⟩ : ∃ r, a = r+7 := ⟨a-7,by omega⟩
  rw [show (2:ℕ)^(r+7)*n=128*(2^r*n) by ring] at equation
  rw [rank_303, ite_eq_left (by omega : i%8=5)]

private theorem fee303 (i z : ℕ) (hi : i%8 ≠ 5) :
    W274 ((91+144*i)+1152*z) = 81*((91+144*i)+1152*z) := by
  rw [show (91+144*i)+1152*z = 91+144*(i+8*z) by omega, rank_303,
      ite_eq_right (by omega : (i+8*z)%8 ≠ 5)]

private theorem fee224 (z : ℕ) :
    W274 (244+1152*z)=81*(244+1152*z) := by
  rw [show 244+1152*z=244+288*(4*z) by omega, rank_224,
      ite_eq_right (by omega : (4*z)%12 ≠ 9)]

private theorem fee314 (z : ℕ) :
    W274 (82+1152*z)=243*(82+1152*z) := by
  rw [show 82+1152*z=82+288*(4*z) by omega, rank_314,
      ite_eq_right (by omega : (4*z)%4 ≠ 3)]

private theorem tariff_period (S E n : ℕ) (hs : 7 ≤ S) (he : 2 ≤ E) :
    ∃ z : ℕ, 2^S*3^E*n = 1152*z := by
  obtain ⟨s,rfl⟩ : ∃ s, S=7+s := ⟨S-7,by omega⟩
  obtain ⟨e,rfl⟩ : ∃ e, E=2+e := ⟨E-2,by omega⟩
  exact ⟨2^s*3^e*n, by ring⟩

private theorem growing_gap (A d j : ℕ) (base : 3^A+1 ≤ 274*2^d) :
    3^(A+j)+1 ≤ 274*2^(d+2*j) := by
  induction j with
  | zero => simpa using base
  | succ j ih =>
    rw [show A+(j+1)=(A+j)+1 by omega, pow_succ (3:ℕ) (A+j),
        show d+2*(j+1)=(d+2*j)+2 by omega, pow_add (2:ℕ) (d+2*j) 2]
    omega

private theorem weighted_price {i a n : ℕ} (hn : 1 ≤ n) (equation : 272+432*i=2^a*n)
    (c S E d w nu j : ℕ) (height : S+(d+2*j)=a) (scale : 3*w=3^nu)
    (constant : 3*w*c ≤ 2^S) (base : 3^(E+nu)+1 ≤ 274*2^d) :
    w*(c+2^S*3^(E+j)*n) < 274*(91+144*i) := by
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
  have rhs : (274*2^(d+2*j))*(2^S*n)=274*(2^a*n) := by
    rw [← height, pow_add (2:ℕ) S (d+2*j)]
    ring
  rw [lhs,rhs,← equation] at linked
  omega

private theorem buy_gate {P : ℕ → Prop} {i a n : ℕ}
    (equation : 272+432*i=2^a*n)
    (below : TriplingAgreementBelowWith W274 P (91+144*i)) (hn : 1 ≤ n)
    (c S E d w nu j : ℕ)
    (fixed : 7 ≤ S ∧ 2 ≤ E ∧ 0 < c ∧ c%9=1 ∧ 3*w=3^nu ∧
      3*w*c ≤ 2^S ∧ 3^(E+nu)+1 ≤ 274*2^d)
    (height : S+(d+2*j)=a) (tariff : ∀ z, W274 (c+1152*z)=w*(c+1152*z)) :
    P (c+2^S*3^(E+j)*n) ↔ P (9*(c+2^S*3^(E+j)*n)-1) := by
  obtain ⟨hs,he,positive,unit,scale,constant,base⟩ := fixed
  obtain ⟨z,period⟩ := tariff_period S (E+j) n hs (by omega)
  have price := weighted_price hn equation c S E d w nu j height scale constant base
  apply below _ (by omega) (by rw [period]; omega)
  rw [source_price (by omega) equation]
  have exact_price : W274 (c+2^S*3^(E+j)*n)=w*(c+2^S*3^(E+j)*n) := by
    rw [period,tariff]
  rwa [exact_price]

private theorem even_chain {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (j n : ℕ) (hn2 : n % 2 = 1)
    (qe1 : P (523 + 2^24*3^(10+j)*n) ↔ P (9*(523 + 2^24*3^(10+j)*n) - 1))
    (qe2 : P (667 + 2^37*3^(2+j)*n) ↔ P (9*(667 + 2^37*3^(2+j)*n) - 1))
    (qe3 : P (244 + 2^29*3^(7+j)*n) ↔ P (9*(244 + 2^29*3^(7+j)*n) - 1))
    (qe4 : P (82 + 2^29*3^(6+j)*n) ↔ P (9*(82 + 2^29*3^(6+j)*n) - 1))
    (qe5 : P (91 + 2^18*3^(13+j)*n) ↔ P (9*(91 + 2^18*3^(13+j)*n) - 1))
    : P (1 + 2^(39+2*j)*n) ↔ P (1 + 2^(41+2*j)*n) := by
  have L1 : P (1 + 2^(39+2*j)*n) ↔ P (7 + 3^(21+j)*n) := by
    have h1 := lab_odd hp (19+j) n hn2
    rw [show 2*(19+j)+1 = 39+2*j by ring, show 19+j+2 = 21+j by ring] at h1
    exact h1
  have L2 : P (1 + 2^(41+2*j)*n) ↔ P (7 + 3^(22+j)*n) := by
    have h2 := lab_odd hp (20+j) n hn2
    rw [show 2*(20+j)+1 = 41+2*j by ring, show 20+j+2 = 22+j by ring] at h2
    exact h2
  have loe1 : P (523 + 2^24*3^(10+j)*n) ↔ P (155 + 3^(24+j)*n) :=
    arm_odd hp r523_24.1 r523_24.2 (by omega)
  have upe1 : P (9*(523 + 2^24*3^(10+j)*n) - 1) ↔ P (7 + 3^(21+j)*n) :=
    up_even hp (by norm_num) (by norm_num) u523_24.1 u523_24.2 (by norm_num)
      (by norm_num) (by omega) hn2
  have loe2 : P (667 + 2^37*3^(2+j)*n) ↔ P (155 + 3^(24+j)*n) :=
    arm_odd hp r667_37.1 r667_37.2 (by omega)
  have upe2 : P (9*(667 + 2^37*3^(2+j)*n) - 1) ↔ P (7 + 3^(20+j)*n) :=
    up_even hp (by norm_num) (by norm_num) u667_37.1 u667_37.2 (by norm_num)
      (by norm_num) (by omega) hn2
  have loe3 : P (244 + 2^29*3^(7+j)*n) ↔ P (7 + 3^(20+j)*n) :=
    arm_even hp r244_29.1 r244_29.2 (by norm_num) (by norm_num) (by omega) hn2
  have upe3 : P (9*(244 + 2^29*3^(7+j)*n) - 1) ↔ P (547 + 3^(26+j)*n) :=
    up_even hp (by norm_num) (by norm_num) u244_29.1 u244_29.2 (by norm_num)
      (by norm_num) (by omega) hn2
  have loe4 : P (82 + 2^29*3^(6+j)*n) ↔ P (1699 + 3^(27+j)*n) :=
    arm_even hp r82_29.1 r82_29.2 (by norm_num) (by norm_num) (by omega) hn2
  have upe4 : P (9*(82 + 2^29*3^(6+j)*n) - 1) ↔ P (547 + 3^(26+j)*n) :=
    up_even hp (by norm_num) (by norm_num) u82_29.1 u82_29.2 (by norm_num)
      (by norm_num) (by omega) hn2
  have loe5 : P (91 + 2^18*3^(13+j)*n) ↔ P (1699 + 3^(27+j)*n) :=
    arm_even hp r91_18.1 r91_18.2 (by norm_num) (by norm_num) (by omega) hn2
  have upe5 : P (9*(91 + 2^18*3^(13+j)*n) - 1) ↔ P (7 + 3^(22+j)*n) :=
    up_odd hp (by norm_num) (by norm_num) u91_18.1 u91_18.2 (by omega)
  exact L1.trans (((upe1.symm.trans (qe1.symm.trans loe1)).trans
    ((loe2.symm.trans (qe2.trans upe2)).trans
    ((loe3.symm.trans (qe3.trans upe3)).trans
    ((upe4.symm.trans (qe4.symm.trans loe4)).trans
    ((loe5.symm.trans (qe5.trans upe5))))))).trans L2.symm)

private theorem odd_chain {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (j n : ℕ) (hn2 : n % 2 = 1)
    (qo1 : P (91 + 2^37*3^(4+j)*n) ↔ P (9*(91 + 2^37*3^(4+j)*n) - 1))
    (qo2 : P (235 + 2^32*3^(8+j)*n) ↔ P (9*(235 + 2^32*3^(8+j)*n) - 1))
    (qo3 : P (82 + 2^40*3^(2+j)*n) ↔ P (9*(82 + 2^40*3^(2+j)*n) - 1))
    (qo4 : P (91 + 2^29*3^(9+j)*n) ↔ P (9*(91 + 2^29*3^(9+j)*n) - 1))
    : P (1 + 2^(44+2*j)*n) ↔ P (1 + 2^(46+2*j)*n) := by
  have L1 : P (1 + 2^(44+2*j)*n) ↔ P (1 + 3^(22+j)*n) := by
    have h1 := lab_even hp (22+j) n
    rw [show 2*(22+j) = 44+2*j by ring] at h1; exact h1
  have L2 : P (1 + 2^(46+2*j)*n) ↔ P (1 + 3^(23+j)*n) := by
    have h2 := lab_even hp (23+j) n
    rw [show 2*(23+j) = 46+2*j by ring] at h2; exact h2
  have loo1 : P (91 + 2^37*3^(4+j)*n) ↔ P (577 + 3^(29+j)*n) :=
    arm_odd hp r91_37.1 r91_37.2 (by omega)
  have upo1 : P (9*(91 + 2^37*3^(4+j)*n) - 1) ↔ P (1 + 3^(22+j)*n) :=
    up_odd hp (by norm_num) (by norm_num) u91_37.1 u91_37.2 (by omega)
  have loo2 : P (235 + 2^32*3^(8+j)*n) ↔ P (593 + 3^(29+j)*n) :=
    arm_odd hp r235_32.1 r235_32.2 (by omega)
  have upo2 : P (9*(235 + 2^32*3^(8+j)*n) - 1) ↔ P (577 + 3^(29+j)*n) :=
    up_odd hp (by norm_num) (by norm_num) u235_32.1 u235_32.2 (by omega)
  have loo3 : P (82 + 2^40*3^(2+j)*n) ↔ P (5467 + 3^(31+j)*n) :=
    arm_even hp r82_40.1 r82_40.2 (by norm_num) (by norm_num) (by omega) hn2
  have upo3 : P (9*(82 + 2^40*3^(2+j)*n) - 1) ↔ P (593 + 3^(29+j)*n) :=
    up_odd hp (by norm_num) (by norm_num) u82_40.1 u82_40.2 (by omega)
  have loo4 : P (91 + 2^29*3^(9+j)*n) ↔ P (5467 + 3^(31+j)*n) :=
    arm_even hp r91_29.1 r91_29.2 (by norm_num) (by norm_num) (by omega) hn2
  have upo4 : P (9*(91 + 2^29*3^(9+j)*n) - 1) ↔ P (1 + 3^(23+j)*n) :=
    up_odd hp (by norm_num) (by norm_num) u91_29.1 u91_29.2 (by omega)
  exact L1.trans (((upo1.symm.trans (qo1.symm.trans loo1)).trans
    ((upo2.symm.trans (qo2.symm.trans loo2)).trans
    ((upo3.symm.trans (qo3.symm.trans loo3)).trans
    ((loo4.symm.trans (qo4.trans upo4)))))).trans L2.symm)

private theorem paid303 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (i a n : ℕ) (hn : n%2=1) (high : 44≤a ∨ a=40 ∨ a=42)
    (equation : 272+432*i=2^a*n)
    (below : TriplingAgreementBelowWith W274 P (91+144*i)) :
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
    (below : TriplingAgreementBelowWith W274 P (82+288*h))
    (positive : 0<d) (unit : d%9=1) (index : d=244+288*k)
    (tariff : k%12≠9) (small : d<3*(82+288*h)) : P d ↔ P (9*d-1) := by
  have gate : W274 d = 81*d := by simp [index, rank_224, tariff]
  have floor : 243*(82+288*h) ≤ W274 (82+288*h) := by
    rw [rank_314]
    split <;> omega
  apply below d positive unit
  rw [gate]
  omega

private theorem paid314 {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (h a n : ℕ) (ha : 49 ≤ a)
    (equation : 46 + 162*h = 2^a*n)
    (below : TriplingAgreementBelowWith
      W274 P (82 + 288*h)) :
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
    rw [show 48+q = (43+q)+5 by omega]
    exact gate_index 532 1 (43+q) F n (by decide)
  rw [show G+3 = a by dsimp [G]; omega] at first
  rw [show G+7 = a+4 by dsimp [G]; omega] at second
  exact (src314 hp h a n equation).mpr (first.symm.trans second)

end Row314

private theorem paid_aligned {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h j n : ℕ) (hj : 61 ≤ j) (hk : 56 + 216*h = 2^j*n)
    (below : TriplingAgreementBelowWith W274 P (82 + 288*h)) :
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
    apply below (244 + 864*h) (by omega) (by omega)
    rw [rank_unchanged (by omega), rank_unchanged (by omega)]
    have lt := TriplingNineStackedThree.aligned_224_lt h
    rwa [show 244 + 288*(3*h) = 244 + 864*h by ring] at lt
  have hg : P (ThreeSourceNormalForms.D (j+1) n) ↔ P (9*ThreeSourceNormalForms.D (j+1) n - 1) := by
    obtain ⟨pos, m9, _⟩ := ThreeOriginalPrices.D_facts (j+1) n (by omega)
    apply below (ThreeSourceNormalForms.D (j+1) n) pos m9
    obtain ⟨r, F, hr, hGF, hD⟩ := ThreeOriginalPrices.D_shape (j+1) n (by omega)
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

private theorem doubled (a n : ℕ) : 2^(a+1)*n=2*(2^a*n) := by
  rw [pow_succ]
  ring

private theorem odd_factor (m : ℕ) (positive : 0 < m) :
    ∃ a n : ℕ, n%2=1 ∧ m=2^a*n := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases odd : m%2=1
    · exact ⟨0, m, odd, by simp⟩
    obtain ⟨a, n, hn, half⟩ := ih (m/2) (Nat.div_lt_self positive (by decide)) (by omega)
    exact ⟨a+1, n, hn, by rw [doubled, ← half]; omega⟩

private theorem pow_two_dvd_factor (r a n : ℕ) (odd : n%2=1) :
    2^r ∣ 2^a*n ↔ r≤a := by
  induction r generalizing a with
  | zero => simp
  | succ r ih =>
    cases a with
    | zero =>
      constructor
      · rintro ⟨v, eq⟩
        rw [pow_zero, one_mul, doubled] at eq
        omega
      · omega
    | succ a =>
      constructor
      · rintro ⟨v, eq⟩
        rw [doubled, doubled] at eq
        have le : r≤a := (ih a).mp ⟨v, by omega⟩
        omega
      · intro le
        obtain ⟨v, eq⟩ := (ih a).mpr (by omega)
        exact ⟨v, by rw [doubled, doubled, eq]⟩

theorem residue_agreement_iff_remaining
    {P : ℕ → Prop}
    (hp : ∀ n : ℕ, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 →
      (P n ↔ P (9 * n - 1))) ↔
    ((∀ k : ℕ, ¬ (2 ^ 27 ∣ 56 + 72 * k) →
        TriplingAgreementBelowWith W274 P (244 + 288 * k) →
        (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1))) ∧
     (∀ i : ℕ,
        ¬ ((2 ^ 44 ∣ 272 + 432 * i) ∨
          ((2 ^ 40 ∣ 272 + 432 * i) ∧ ¬ (2 ^ 41 ∣ 272 + 432 * i)) ∨
          ((2 ^ 42 ∣ 272 + 432 * i) ∧ ¬ (2 ^ 43 ∣ 272 + 432 * i))) →
        TriplingAgreementBelowWith W274 P (91 + 144 * i) →
        (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1))) ∧
     (∀ h : ℕ,
        ¬ ((2 ^ 49 ∣ 46 + 162 * h) ∨ (2 ^ 61 ∣ 56 + 216 * h)) →
        TriplingAgreementBelowWith W274 P (82 + 288 * h) →
        (P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1)))) := by
  constructor
  · intro all
    exact ⟨fun k _ _ => all _ (by omega) (by omega),
           fun i _ _ => all _ (by omega) (by omega),
           fun h _ _ => all _ (by omega) (by omega)⟩
  · rintro ⟨row224, row303, row314⟩ n pn an
    apply agreement_of_rank_change hp (W := W274) (M := 384) (by decide)
      (fun c _ _ => rank_cap c) (fun _ _ _ off => rank_off_bottom off) ?_ pn an
    intro b _ _ _ bottom below
    rcases bottom with h224 | h303 | h314
    · obtain ⟨k, rfl⟩ : ∃ k, b=244+288*k := ⟨b/288, by omega⟩
      by_cases high : 2^27 ∣ 56+72*k
      · obtain ⟨m, eq⟩ := high
        exact paid224 hp k 27 m (by decide) eq below
      · exact row224 k high below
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

#print axioms W274
#print axioms residue_agreement_iff_remaining

end CollatzConjecture.ThreeRaised303ResidueRank
