import Collatz.Community.Ledger.ThreeSaturated224ResidueRank
import Collatz.Community.Ledger.ThreeRow314Height34Residue
import Collatz.Community.Ledger.ThreeSplit303A41
import Collatz.Community.Ledger.ThreeSplit303A43

/-! # Three callbacks at compatible prices

A row-303 caller at exact height 41 or 43 reaches the rank cap. Its full
original-rank budget funds the corresponding original theorem. The other
high row-303 callers use the existing chains. The row-314 certificates
reuse their original paths and coverage facts; their individual helper
prices are checked at the new caller. The theorem states the remaining
conditions for all three rows.
-/

namespace CollatzConjecture.ThreeCompatibleResidueRank

open TriplingNineStackedThree ThreeRaised303ResidueRank ThreeSaturated224ResidueRank

def WCompatible (b : ℕ) : ℕ :=
  if (b % 288 = 244 ∧
      (((2 ^ 20 ∣ 56 + 72 * (b / 288)) ∧
          ¬ (2 ^ 21 ∣ 56 + 72 * (b / 288))) ∨
       ((2 ^ 22 ∣ 56 + 72 * (b / 288)) ∧
          ¬ (2 ^ 27 ∣ 56 + 72 * (b / 288))))) ∨
      (b % 144 = 91 ∧
        (((2 ^ 41 ∣ 3 * b - 1) ∧ ¬ (2 ^ 42 ∣ 3 * b - 1)) ∨
         ((2 ^ 43 ∣ 3 * b - 1) ∧ ¬ (2 ^ 44 ∣ 3 * b - 1)))) then
    384 * TriplingNineStackedThree.rank b
  else if b % 144 = 91 ∧ 2 ^ 8 ∣ (3 * b - 1) then
    274 * TriplingNineStackedThree.rank b
  else
    TriplingNineStackedThree.residueRank b

open TriplingNineStackedThree ThreeRaised303ResidueRank ThreeSaturated224ResidueRank
open private Marked unmarked_low unmarked_high indexed224 old_le_new lower_power_dvd from Collatz.Community.Ledger.ThreeSaturated224ResidueRank
open private rank_224 rank_303 rank_314 rank_unchanged odd_factor pow_two_dvd_factor from Collatz.Community.Ledger.ThreeRaised303ResidueRank

private abbrev Split303 (x : ℕ) : Prop :=
  ((2^41 ∣ x) ∧ ¬(2^42 ∣ x)) ∨ ((2^43 ∣ x) ∧ ¬(2^44 ∣ x))

private theorem compatible_cap (b : ℕ) : WCompatible b ≤ 384*rank b := by
  unfold WCompatible
  split
  · exact le_rfl
  · split
    · exact Nat.mul_le_mul_right _ (by decide)
    · exact residueRank_cap b

private theorem same_non303 {b : ℕ} (off : b%144≠91) : WCompatible b=W224 b := by
  simp [WCompatible, W224, W274, off]

private theorem old_floor_non303 {b : ℕ} (off : b%144≠91) : W274 b≤WCompatible b := by
  rw [same_non303 off]
  exact old_le_new b

private theorem compatible_off_bottom {b : ℕ} (off : ¬Bottom b) : WCompatible b=384*rank b := by
  have off224 : b%288≠244 := fun h => off (Or.inl h)
  have off303 : b%144≠91 := fun h => off (Or.inr (Or.inl h))
  simpa [WCompatible, off224, off303] using residueRank_off_bottom off

private theorem original_at_cap {P : ℕ → Prop} {b : ℕ}
    (full : WCompatible b=384*rank b) (below : TriplingAgreementBelowWith WCompatible P b) :
    TriplingAgreementBelowWith rank P b := by
  intro c pc rc smaller
  apply below c pc rc
  calc WCompatible c ≤ 384*rank c := compatible_cap c
       _ < 384*rank b := Nat.mul_lt_mul_of_pos_left smaller (by decide)
       _ = WCompatible b := full.symm

private theorem full224 {k : ℕ} (mark : Marked k) :
    WCompatible (244+288*k)=384*rank (244+288*k) := by
  rw [same_non303 (by omega), indexed224, ite_eq_left mark]

private theorem full303 {i : ℕ} (mark : Split303 (272+432*i)) :
    WCompatible (91+144*i)=384*rank (91+144*i) := by
  unfold WCompatible
  apply ite_eq_left
  exact Or.inr ⟨by omega, by rwa [show 3*(91+144*i)-1=272+432*i by omega]⟩

private theorem low_state {b : ℕ}
    (low224 : b%288=244 → (b-20)%1024≠0)
    (low303 : b%144=91 → (3*b-1)%256≠0) : WCompatible b=residueRank b := by
  have no224 : ¬(b%288=244 ∧ Marked (b/288)) := by
    rintro ⟨row,mark⟩
    apply unmarked_low _ mark
    rintro ⟨v, eq⟩
    apply low224 row
    omega
  have no303 : ¬(b%144=91 ∧ Split303 (3*b-1)) := by
    rintro ⟨row,⟨hi,_⟩ | ⟨hi,_⟩⟩
    · exact low303 row (Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 256 ∣ (2:ℕ)^41) hi))
    · exact low303 row (Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 256 ∣ (2:ℕ)^43) hi))
  have low : ¬(b%144=91 ∧ 2^8 ∣ 3*b-1) :=
    fun h => low303 h.1 (Nat.mod_eq_zero_of_dvd h.2)
  unfold WCompatible
  rw [ite_eq_right (fun h => h.elim no224 no303), ite_eq_right low]

private theorem residue_le_old (b : ℕ) : residueRank b≤W274 b := by
  by_cases row : b%144=91
  · obtain ⟨i,rfl⟩ : ∃ i,b=91+144*i := ⟨b/144,by omega⟩
    rw [residueRank_303,rank_303]
    split_ifs <;> omega
  · exact (rank_unchanged row).ge

private theorem literal_rank (c S E n : ℕ) (hs : 10≤S) (he : 2≤E)
    (h224 : c%288≠244 ∨ (c-20)%1024≠0)
    (h303 : c%144≠91 ∨ (3*c-1)%256≠0) :
    WCompatible (c+2^S*3^E*n)=residueRank (c+2^S*3^E*n) := by
  obtain ⟨s,rfl⟩ : ∃ s,S=10+s := ⟨S-10,by omega⟩
  obtain ⟨e,rfl⟩ : ∃ e,E=2+e := ⟨E-2,by omega⟩
  rw [show 2^(10+s)*3^(2+e)*n=9216*(2^s*3^e*n) by ring]
  apply low_state
  · rcases h224 with h|h <;> omega
  · rcases h303 with h|h <;> omega

private theorem literal_le_old (c S E n : ℕ) (hs : 10≤S) (he : 2≤E)
    (h224 : c%288≠244 ∨ (c-20)%1024≠0)
    (h303 : c%144≠91 ∨ (3*c-1)%256≠0) :
    WCompatible (c+2^S*3^E*n) ≤ W274 (c+2^S*3^E*n) := by
  rw [literal_rank c S E n hs he h224 h303]
  exact residue_le_old _

private theorem old_floor_high303 {i a n : ℕ} (ha : 8≤a) (eq : 272+432*i=2^a*n) :
    W274 (91+144*i)≤WCompatible (91+144*i) := by
  have row : (91+144*i)%144=91 := by omega
  have bottom : Bottom (91+144*i) := Or.inr (Or.inl row)
  have high : 2^8 ∣ 3*(91+144*i)-1 := by
    rw [show 3*(91+144*i)-1=272+432*i by omega]
    exact lower_power_dvd 8 ha eq
  have bound : W274 (91+144*i) ≤ 274*rank (91+144*i) := by
    rw [rank_303, ThreeOriginalPrices.rank_bottom _ bottom]
    split_ifs <;> omega
  unfold WCompatible
  split
  · exact bound.trans (Nat.mul_le_mul_right _ (by decide))
  · rwa [ite_eq_left (And.intro row high)]

private theorem buy_unchanged {P : ℕ → Prop} {d b : ℕ}
    (below : TriplingAgreementBelowWith WCompatible P b) (positive : 0 < d) (unit : d%9=1)
    (gate : WCompatible d≤W274 d) (parent : W274 b≤WCompatible b)
    (price : W274 d<W274 b) : P d ↔ P (9*d-1) := by
  exact below d positive unit (lt_of_le_of_lt gate (price.trans_le parent))

section Row224

open ThreeRow224ResidueRank
open private index_form from Collatz.Community.Ledger.ThreeRow224ResidueRank

private theorem buy_parent {P : ℕ → Prop} {k d i : ℕ}
    (below : TriplingAgreementBelowWith WCompatible P (244+288*k))
    (index : d=91+144*i) (phase : i%8=3) (smaller : d<244+288*k) :
    P d ↔ P (9*d-1) := by
  have parent_price : W274 d=81*d := by
    rw [index,rank_303,ite_eq_right (by omega : i%8≠5)]
  have source_floor : 81*(244+288*k)≤W274 (244+288*k) := by
    rw [rank_224]
    split <;> omega
  have cheap : WCompatible d=residueRank d := by
    apply low_state
    · omega
    · intro _
      omega
  apply buy_unchanged below (by omega) (by omega) (cheap.le.trans (residue_le_old d))
    (old_floor_non303 (by omega))
  rw [parent_price]
  omega

private theorem paid224 {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k j n : ℕ) (hj : 27 ≤ j)
    (equation : 56 + 72*k = 2^j*n)
    (below : TriplingAgreementBelowWith
      WCompatible P (244 + 288*k)) :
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
    (below : TriplingAgreementBelowWith WCompatible P (91+144*i)) (hn : 1 ≤ n)
    (c S E d w nu j : ℕ)
    (fixed : 10 ≤ S ∧ 2 ≤ E ∧ 0 < c ∧ c%9=1 ∧ 3*w=3^nu ∧
      3*w*c ≤ 2^S ∧ 3^(E+nu)+1 ≤ 274*2^d ∧ (c%288≠244 ∨ (c-20)%1024≠0) ∧ (c%144≠91 ∨ (3*c-1)%256≠0))
    (height : S+(d+2*j)=a) (tariff : ∀ z, W274 (c+1152*z)=w*(c+1152*z)) :
    P (c+2^S*3^(E+j)*n) ↔ P (9*(c+2^S*3^(E+j)*n)-1) := by
  obtain ⟨hs,he,positive,unit,scale,constant,base,safe224,safe303⟩ := fixed
  obtain ⟨z,period⟩ := tariff_period S (E+j) n (by omega) (by omega)
  have price := weighted_price hn equation c S E d w nu j height scale constant base
  have kept := literal_le_old c S (E+j) n hs (by omega) safe224 safe303
  apply buy_unchanged below (by omega) (by rw [period]; omega) kept (old_floor_high303 (by omega) equation)
  rw [source_price (by omega) equation]
  have exact_price : W274 (c+2^S*3^(E+j)*n)=w*(c+2^S*3^(E+j)*n) := by
    rw [period,tariff]
  rwa [exact_price]

private theorem paid303 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (i a n : ℕ) (hn : n%2=1) (high : 44≤a ∨ a=40 ∨ a=42)
    (equation : 272+432*i=2^a*n)
    (below : TriplingAgreementBelowWith WCompatible P (91+144*i)) :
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
    (below : TriplingAgreementBelowWith WCompatible P (82+288*h))
    (positive : 0<d) (unit : d%9=1) (index : d=244+288*k)
    (tariff : k%12≠9) (small : d<3*(82+288*h)) (fixed : WCompatible d≤W274 d) : P d ↔ P (9*d-1) := by
  have gate : W274 d = 81*d := by simp [index, rank_224, tariff]
  have floor : 243*(82+288*h) ≤ W274 (82+288*h) := by
    rw [rank_314]
    split <;> omega
  apply buy_unchanged below positive unit fixed (old_floor_non303 (by omega))
  rw [gate]
  omega

private theorem paid314 {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (h a n : ℕ) (ha : 49 ≤ a)
    (equation : 46 + 162*h = 2^a*n)
    (below : TriplingAgreementBelowWith
      WCompatible P (82 + 288*h)) :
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
      (literal_le_old 6004 (45+q) (F+4) n (by omega) (by omega) (by decide) (by decide))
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
      (literal_le_old 532 (48+q) (F+2) n (by omega) (by omega) (by decide) (by decide))
    rw [show 48+q = (43+q)+5 by omega]
    exact gate_index 532 1 (43+q) F n (by decide)
  rw [show G+3 = a by dsimp [G]; omega] at first
  rw [show G+7 = a+4 by dsimp [G]; omega] at second
  exact (src314 hp h a n equation).mpr (first.symm.trans second)

end Row314

private theorem paid_aligned {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h j n : ℕ) (hj : 61 ≤ j) (hk : 56 + 216*h = 2^j*n)
    (below : TriplingAgreementBelowWith WCompatible P (82 + 288*h)) :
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
    have fixed : WCompatible (244+864*h)=W274 (244+864*h) := by
      rw [same_non303 (by omega), show 244+864*h=244+288*(3*h) by ring, indexed224, ite_eq_right (unmarked_high high)]
    apply buy_unchanged below (by omega) (by omega) fixed.le (old_floor_non303 (by omega))
    rw [rank_unchanged (by omega), rank_unchanged (by omega)]
    have lt := TriplingNineStackedThree.aligned_224_lt h
    rwa [show 244 + 288*(3*h) = 244 + 864*h by ring] at lt
  have hg : P (ThreeSourceNormalForms.D (j+1) n) ↔ P (9*ThreeSourceNormalForms.D (j+1) n - 1) := by
    obtain ⟨pos, m9, _⟩ := ThreeOriginalPrices.D_facts (j+1) n (by omega)
    obtain ⟨r, F, hr, hGF, hD⟩ := ThreeOriginalPrices.D_shape (j+1) n (by omega)
    have fixed : WCompatible (ThreeSourceNormalForms.D (j+1) n)≤W274 (ThreeSourceNormalForms.D (j+1) n) := by
      rw [hD]
      exact literal_le_old 7444 (31+r) F n (by omega) (by omega) (by decide) (by decide)
    apply buy_unchanged below pos m9 fixed (old_floor_non303 (by omega))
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

section PeerTables

open ThreeRow314Height38Residue ThreeRow314Height34Residue
open private outside224 from Collatz.Community.Ledger.ThreeSaturated224ResidueRank

private def affordableHelper (h : ℕ × ℕ × ℕ) : Bool :=
  decide (10≤h.2.1 ∧ 2≤h.2.2 ∧
    (h.1%288≠244 ∨ (h.1-20)%1024≠0) ∧ (h.1%144≠91 ∨ (3*h.1-1)%256≠0))

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

private theorem helper_price_iff (b0 Bc m : ℕ) (h : ℕ × ℕ × ℕ) (hok : okH b0 Bc h = true)
    (guard : affordableHelper h = true)
    (floor : 243*(b0 + Bc*m) ≤ WCompatible (b0 + Bc*m))
    (below : TriplingAgreementBelowWith WCompatible P (b0 + Bc*m)) :
    P ((arm h.1 h.2.1 h.2.2).1 + 3^(arm h.1 h.2.1 h.2.2).2*m) ↔
      P ((arm (9*h.1-1) h.2.1 (h.2.2+2)).1 + 3^(arm (9*h.1-1) h.2.1 (h.2.2+2)).2*m) := by
  obtain ⟨c, S, E⟩ := h
  have good := of_decide_eq_true guard
  obtain ⟨hs,he,rc,ru⟩ := good
  dsimp only at hok ⊢
  simp only [okH, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hw, hc⟩, hS⟩ := hok
  obtain ⟨pos, m9, cap⟩ := tariff_spec c S E m hw
  have c1 : 1 ≤ c := by
    have := (tariff_spec c S E 0 hw).2.1
    simp only [Nat.mul_zero, Nat.add_zero] at this
    omega
  have q : P (c + 2^S*3^E*m) ↔ P (9*(c + 2^S*3^E*m) - 1) := by
    apply below _ pos m9
    rw [literal_rank c S E m hs he rc ru]
    have e1 : tariff c S E * (c + 2^S*3^E*m) =
        tariff c S E * c + tariff c S E * (2^S*3^E) * m := by ring
    have h3 : tariff c S E * (2^S*3^E) * m ≤ 243*Bc*m := Nat.mul_le_mul_right m hS
    have e2 : 243*(b0 + Bc*m) = 243*b0 + 243*Bc*m := by ring
    omega
  have e9 : 9*(c + 2^S*3^E*m) - 1 = (9*c - 1) + 2^S*3^(E+2)*m := by
    have : 9*(2^S*3^E*m) = 2^S*3^(E+2)*m := by ring
    omega
  rw [e9] at q
  rw [← arm_iff hp, ← arm_iff hp]
  exact q

private theorem walk_paid (b0 Bc m : ℕ) (floor : 243*(b0 + Bc*m) ≤ WCompatible (b0 + Bc*m))
    (below : TriplingAgreementBelowWith WCompatible P (b0 + Bc*m)) :
    ∀ (cert : List (ℕ × ℕ × ℕ)) (cur fin : ℕ × ℕ), cert.all (okH b0 Bc) = true → cert.all affordableHelper = true →
      walk cur cert = some fin → (P (cur.1 + 3^cur.2*m) ↔ P (fin.1 + 3^fin.2*m)) := by
  intro cert
  induction cert with
  | nil => intro cur fin _ _ hw; simp only [walk, Option.some.injEq] at hw; rw [hw]
  | cons h rest ih =>
    intro cur fin hall safe hw
    simp only [List.all_cons, Bool.and_eq_true] at hall safe
    have hh := helper_price_iff hp b0 Bc m h hall.1 safe.1 floor below
    simp only [walk] at hw
    by_cases h1 : cur = arm h.1 h.2.1 h.2.2
    · rw [ite_eq_left h1] at hw
      rw [h1]; exact hh.trans (ih _ _ hall.2 safe.2 hw)
    · rw [ite_eq_right h1] at hw
      by_cases h2 : cur = arm (9*h.1-1) h.2.1 (h.2.2+2)
      · rw [ite_eq_left h2] at hw
        rw [h2]; exact hh.symm.trans (ih _ _ hall.2 safe.2 hw)
      · rw [ite_eq_right h2] at hw
        exact absurd hw (by simp)

private theorem class_paid (a t r : ℕ) (cert : List (ℕ × ℕ × ℕ)) (hc : check a t r cert = true)
    (safe : cert.all affordableHelper = true) (h n m : ℕ) (hh : 46 + 162*h = 2^a*n) (hm : n = r + 2^t*81*m)
    (below : TriplingAgreementBelowWith WCompatible P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) := by
  have floor : 243*(82 + 288*h) ≤ WCompatible (82 + 288*h) := by
    rw [same_non303 (by omega), outside224 (by omega), rank_314]; split <;> omega
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨h9, hall⟩, hw⟩ := hc
  set b0 := (2^(a+4)*r + 2)/9 with hb0
  have e9 : 9*b0 = 2^(a+4)*r + 2 := by omega
  have hb : 82 + 288*h = b0 + 2^(a+4+t)*9*m := by
    have h1 : 9*(82 + 288*h) = 2 + 16*(46 + 162*h) := by ring
    rw [hh, hm] at h1
    have h2 : 2 + 16*(2^a*(r + 2^t*81*m)) = 9*(b0 + 2^(a+4+t)*9*m) := by
      rw [mul_add 9, e9]; ring
    omega
  rw [hb] at below floor ⊢
  have lo : P (b0 + 2^(a+4+t)*9*m) ↔ P ((arm b0 (a+4+t) 2).1 + 3^(arm b0 (a+4+t) 2).2*m) := by
    rw [show b0 + 2^(a+4+t)*9*m = b0 + 2^(a+4+t)*3^2*m by norm_num]
    exact arm_iff hp _ _ _ _
  have b1 : 1 ≤ b0 := by omega
  have up : P (9*(b0 + 2^(a+4+t)*9*m) - 1) ↔
      P ((arm (9*b0-1) (a+4+t) 4).1 + 3^(arm (9*b0-1) (a+4+t) 4).2*m) := by
    have : 9*(b0 + 2^(a+4+t)*9*m) - 1 = (9*b0 - 1) + 2^(a+4+t)*3^4*m := by
      have : 9*(2^(a+4+t)*9*m) = 2^(a+4+t)*3^4*m := by ring
      omega
    rw [this]
    exact arm_iff hp _ _ _ _
  rw [lo, up]
  exact walk_paid hp b0 _ m floor below cert _ _ hall safe hw

private theorem table_paid (a tmax : ℕ) (tab : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)))
    (hok : tab.all (fun e => check a e.1 e.2.1 e.2.2) = true)
    (safe : tab.all (fun e => e.2.2.all affordableHelper) = true)
    (hcov : covers a tmax tab = true) (ht : 1 ≤ tmax) (ha : 1 ≤ a)
    (h n : ℕ) (hn : n % 2 = 1) (hh : 46 + 162*h = 2^a*n)
    (below : TriplingAgreementBelowWith WCompatible P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) := by
  obtain ⟨e, he, hr⟩ := covers_sound a tmax tab hcov ht ha h n hn hh
  have hc : check a e.1 e.2.1 e.2.2 = true := List.all_eq_true.mp hok e he
  have hm : n = e.2.1 + 2^e.1*81*(n / (2^e.1*81)) := by
    have := Nat.mod_add_div n (2^e.1*81); rw [hr] at this; omega
  exact class_paid hp a e.1 e.2.1 e.2.2 hc (List.all_eq_true.mp safe e he) h n _ hh hm below

private theorem tree_paid (a tmax r1 : ℕ) (tab : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)))
    (hok : tab.all (fun e => check a e.1 e.2.1 e.2.2) = true)
    (safe : tab.all (fun e => e.2.2.all affordableHelper) = true)
    (hcov : covT tab tmax 1 r1 = true) (hroot : covers a 1 [(1, r1, [])] = true) (ha : 1 ≤ a)
    (h n : ℕ) (hn : n % 2 = 1) (hh : 46 + 162*h = 2^a*n)
    (below : TriplingAgreementBelowWith WCompatible P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) := by
  obtain ⟨e0, he0, hr0⟩ := covers_sound a 1 [(1, r1, [])] hroot le_rfl ha h n hn hh
  simp only [List.mem_singleton] at he0
  subst he0
  obtain ⟨e, he, hr⟩ := covT_sound tab tmax 1 r1 n hcov hr0
  have hc : check a e.1 e.2.1 e.2.2 = true := List.all_eq_true.mp hok e he
  have hm : n = e.2.1 + 2^e.1*81*(n / (2^e.1*81)) := by
    have := Nat.mod_add_div n (2^e.1*81); rw [hr] at this; omega
  exact class_paid hp a e.1 e.2.1 e.2.2 hc (List.all_eq_true.mp safe e he) h n _ hh hm below

private theorem odd32 (h n : ℕ) (hn : n % 2 = 1) (equation : 46 + 162*h = 2^32*n)
    (below : TriplingAgreementBelowWith WCompatible P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) :=
  tree_paid hp 32 16 115 tab32 tab32_ok (by decide +kernel) tab32_cov (by decide +kernel) (by norm_num)
    h n hn equation below

private theorem odd34 (h n : ℕ) (hn : n % 2 = 1) (equation : 46 + 162*h = 2^34*n)
    (below : TriplingAgreementBelowWith WCompatible P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) :=
  tree_paid hp 34 16 49 tab34 tab34_ok (by decide +kernel) tab34_cov (by decide +kernel) (by norm_num)
    h n hn equation below

private theorem odd36 (h n : ℕ) (hn : n % 2 = 1) (equation : 46 + 162*h = 2^36*n)
    (below : TriplingAgreementBelowWith WCompatible P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) :=
  table_paid hp 36 3 tab36 tab36_ok (by decide +kernel) tab36_cov (by norm_num) (by norm_num) h n hn equation below

private theorem odd38 (h n : ℕ) (hn : n % 2 = 1) (equation : 46 + 162*h = 2^38*n)
    (below : TriplingAgreementBelowWith WCompatible P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) :=
  table_paid hp 38 5 tab38 tab38_ok (by decide +kernel) tab38_cov (by norm_num) (by norm_num) h n hn equation below

private theorem odd39 (h n : ℕ) (hn : n % 2 = 1) (equation : 46 + 162*h = 2^39*n)
    (below : TriplingAgreementBelowWith WCompatible P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) :=
  table_paid hp 39 1 tab39 tab39_ok (by decide +kernel) tab39_cov (by norm_num) (by norm_num) h n hn equation below

private theorem odd40 (h n : ℕ) (hn : n % 2 = 1) (equation : 46 + 162*h = 2^40*n)
    (below : TriplingAgreementBelowWith WCompatible P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) :=
  table_paid hp 40 1 tab40 tab40_ok (by decide +kernel) tab40_cov (by norm_num) (by norm_num) h n hn equation below

private theorem odd41 (h n : ℕ) (hn : n % 2 = 1) (equation : 46 + 162*h = 2^41*n)
    (below : TriplingAgreementBelowWith WCompatible P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) :=
  table_paid hp 41 1 tab41 tab41_ok (by decide +kernel) tab41_cov (by norm_num) (by norm_num) h n hn equation below

private theorem odd42 (h n : ℕ) (hn : n % 2 = 1) (equation : 46 + 162*h = 2^42*n)
    (below : TriplingAgreementBelowWith WCompatible P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) :=
  table_paid hp 42 1 tab42 tab42_ok (by decide +kernel) tab42_cov (by norm_num) (by norm_num) h n hn equation below

private theorem odd43 (h n : ℕ) (hn : n % 2 = 1) (equation : 46 + 162*h = 2^43*n)
    (below : TriplingAgreementBelowWith WCompatible P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) :=
  table_paid hp 43 1 tab43 tab43_ok (by decide +kernel) tab43_cov (by norm_num) (by norm_num) h n hn equation below

private theorem odd44 (h n : ℕ) (hn : n % 2 = 1) (equation : 46 + 162*h = 2^44*n)
    (below : TriplingAgreementBelowWith WCompatible P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) :=
  table_paid hp 44 1 tab44 tab44_ok (by decide +kernel) tab44_cov (by norm_num) (by norm_num) h n hn equation below

private theorem odd45 (h n : ℕ) (hn : n % 2 = 1) (equation : 46 + 162*h = 2^45*n)
    (below : TriplingAgreementBelowWith WCompatible P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) :=
  table_paid hp 45 1 tab45 tab45_ok (by decide +kernel) tab45_cov (by norm_num) (by norm_num) h n hn equation below

private theorem odd46 (h n : ℕ) (hn : n % 2 = 1) (equation : 46 + 162*h = 2^46*n)
    (below : TriplingAgreementBelowWith WCompatible P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) :=
  table_paid hp 46 1 tab46 tab46_ok (by decide +kernel) tab46_cov (by norm_num) (by norm_num) h n hn equation below

private theorem odd47 (h n : ℕ) (hn : n % 2 = 1) (equation : 46 + 162*h = 2^47*n)
    (below : TriplingAgreementBelowWith WCompatible P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) :=
  table_paid hp 47 1 tab47 tab47_ok (by decide +kernel) tab47_cov (by norm_num) (by norm_num) h n hn equation below

private theorem odd48 (h n : ℕ) (hn : n % 2 = 1) (equation : 46 + 162*h = 2^48*n)
    (below : TriplingAgreementBelowWith WCompatible P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) :=
  table_paid hp 48 1 tab48 tab48_ok (by decide +kernel) tab48_cov (by norm_num) (by norm_num) h n hn equation below

private theorem descend_paid : ∀ d h a n, a + d = 49 → 38 ≤ a → 46 + 162*h = 2^a*n →
    TriplingAgreementBelowWith WCompatible P (82 + 288*h) →
    (P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1)) := by
  intro d
  induction d with
  | zero =>
    intro h a n hd _ hh below
    exact paid314 hp h a n (by omega) hh below
  | succ d ih =>
    intro h a n hd ha hh below
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · apply ih h (a+1) k (by omega) (by omega) _ below
      rw [hh, pow_succ]; ring
    · have hn : (2*k+1) % 2 = 1 := by omega
      have ha' : a ≤ 48 := by omega
      interval_cases a
      · exact odd38 hp h _ hn hh below
      · exact odd39 hp h _ hn hh below
      · exact odd40 hp h _ hn hh below
      · exact odd41 hp h _ hn hh below
      · exact odd42 hp h _ hn hh below
      · exact odd43 hp h _ hn hh below
      · exact odd44 hp h _ hn hh below
      · exact odd45 hp h _ hn hh below
      · exact odd46 hp h _ hn hh below
      · exact odd47 hp h _ hn hh below
      · exact odd48 hp h _ hn hh below

private theorem from38 (h a n : ℕ) (ha : 38 ≤ a) (equation : 46 + 162*h = 2^a*n)
    (below : TriplingAgreementBelowWith WCompatible P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) := by
  by_cases hi : 49 ≤ a
  · exact paid314 hp h a n hi equation below
  · exact descend_paid hp (49 - a) h a n (by omega) ha equation below

end PeerTables

private theorem exact_quotient_odd {x m a : ℕ} (eq : x=2^a*m) (stop : ¬2^(a+1) ∣ x) :
    m%2=1 := by
  by_contra not_odd
  have ev : m=2*(m/2) := by omega
  apply stop
  refine ⟨m/2, ?_⟩
  rw [eq, pow_succ, Nat.mul_assoc]
  exact congrArg (fun z : ℕ => 2^a*z) ev

private theorem from40 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (i : ℕ) (high : 2^40 ∣ 272+432*i)
    (below : TriplingAgreementBelowWith WCompatible P (91+144*i)) :
    P (91+144*i) ↔ P (9*(91+144*i)-1) := by
  by_cases at41 : (2^41 ∣ 272+432*i) ∧ ¬(2^42 ∣ 272+432*i)
  · have original := original_at_cap (full303 (Or.inl at41)) below
    obtain ⟨n,eq⟩ := at41.1
    exact ThreeSplit303A41.q303_a41 hp i n (exact_quotient_odd eq at41.2) eq original
  by_cases at43 : (2^43 ∣ 272+432*i) ∧ ¬(2^44 ∣ 272+432*i)
  · have original := original_at_cap (full303 (Or.inr at43)) below
    obtain ⟨n,eq⟩ := at43.1
    exact ThreeSplit303A43.q303_a43 hp i n (exact_quotient_odd eq at43.2) eq original
  obtain ⟨a,n,odd,eq⟩ := odd_factor (272+432*i) (by omega)
  have test (r : ℕ) : 2^r ∣ 272+432*i ↔ r≤a := by
    rw [eq, pow_two_dvd_factor r a n odd]
  simp only [test] at high at41 at43
  exact paid303 hp i a n odd (by omega) eq below

private theorem covered314 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h : ℕ)
    (covered : (2^38 ∣ 46+162*h) ∨
      ((2^32 ∣ 46+162*h) ∧ ¬(2^33 ∣ 46+162*h)) ∨
      ((2^34 ∣ 46+162*h) ∧ ¬(2^35 ∣ 46+162*h)) ∨
      ((2^36 ∣ 46+162*h) ∧ ¬(2^37 ∣ 46+162*h)) ∨ (2^61 ∣ 56+216*h))
    (below : TriplingAgreementBelowWith WCompatible P (82+288*h)) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  rcases covered with high | lo32 | lo34 | lo36 | aligned
  · obtain ⟨n,eq⟩ := high
    exact from38 hp h 38 n (by decide) eq below
  · obtain ⟨⟨n,eq⟩,stop⟩ := lo32
    exact odd32 hp h n (exact_quotient_odd eq stop) eq below
  · obtain ⟨⟨n,eq⟩,stop⟩ := lo34
    exact odd34 hp h n (exact_quotient_odd eq stop) eq below
  · obtain ⟨⟨n,eq⟩,stop⟩ := lo36
    exact odd36 hp h n (exact_quotient_odd eq stop) eq below
  · obtain ⟨n,eq⟩ := aligned
    exact paid_aligned hp h 61 n (by decide) eq below

theorem residue_agreement_iff_remaining
    {P : ℕ → Prop}
    (hp : ∀ n : ℕ, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 →
      (P n ↔ P (9 * n - 1))) ↔
    ((∀ k : ℕ,
        ¬ (((2 ^ 20 ∣ 56 + 72 * k) ∧ ¬ (2 ^ 21 ∣ 56 + 72 * k)) ∨
          (2 ^ 22 ∣ 56 + 72 * k)) →
        TriplingAgreementBelowWith WCompatible P (244 + 288 * k) →
        (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1))) ∧
     (∀ i : ℕ,
        ¬ (2 ^ 40 ∣ 272 + 432 * i) →
        TriplingAgreementBelowWith WCompatible P (91 + 144 * i) →
        (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1))) ∧
     (∀ h : ℕ,
        ¬ ((2 ^ 38 ∣ 46 + 162 * h) ∨
          ((2 ^ 32 ∣ 46 + 162 * h) ∧ ¬ (2 ^ 33 ∣ 46 + 162 * h)) ∨
          ((2 ^ 34 ∣ 46 + 162 * h) ∧ ¬ (2 ^ 35 ∣ 46 + 162 * h)) ∨
          ((2 ^ 36 ∣ 46 + 162 * h) ∧ ¬ (2 ^ 37 ∣ 46 + 162 * h)) ∨
          (2 ^ 61 ∣ 56 + 216 * h)) →
        TriplingAgreementBelowWith WCompatible P (82 + 288 * h) →
        (P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1)))) := by
  constructor
  · intro all
    exact ⟨fun k _ _ => all _ (by omega) (by omega),
           fun i _ _ => all _ (by omega) (by omega),
           fun h _ _ => all _ (by omega) (by omega)⟩
  · rintro ⟨row224,row303,row314⟩ n positive unit
    apply agreement_of_rank_change hp (W := WCompatible) (M := 384) (by decide)
      (fun c _ _ => compatible_cap c) (fun _ _ _ off => compatible_off_bottom off) ?_ positive unit
    intro b _ _ _ bottom below
    rcases bottom with hc | hc | hc
    · obtain ⟨k,rfl⟩ : ∃ k,b=244+288*k := ⟨b/288,by omega⟩
      by_cases high27 : 2^27 ∣ 56+72*k
      · obtain ⟨m,eq⟩ := high27
        exact paid224 hp k 27 m (by decide) eq below
      by_cases high22 : 2^22 ∣ 56+72*k
      · have original := original_at_cap (full224 (Or.inr ⟨high22,high27⟩)) below
        obtain ⟨m,eq⟩ := high22
        exact ThreeRow224From22.q224_from22 hp k m eq original
      by_cases at20 : (2^20 ∣ 56+72*k) ∧ ¬(2^21 ∣ 56+72*k)
      · have original := original_at_cap (full224 (Or.inl at20)) below
        obtain ⟨m,eq⟩ := at20.1
        exact ThreeRow224Height20.q224_height20 hp k m (exact_quotient_odd eq at20.2) eq original
      exact row224 k (fun v => v.elim at20 high22) below
    · obtain ⟨i,rfl⟩ : ∃ i,b=91+144*i := ⟨b/144,by omega⟩
      by_cases high : 2^40 ∣ 272+432*i
      · exact from40 hp i high below
      · exact row303 i high below
    · obtain ⟨h,rfl⟩ : ∃ h,b=82+288*h := ⟨b/288,by omega⟩
      by_cases covered : (2^38 ∣ 46+162*h) ∨
        ((2^32 ∣ 46+162*h) ∧ ¬(2^33 ∣ 46+162*h)) ∨
        ((2^34 ∣ 46+162*h) ∧ ¬(2^35 ∣ 46+162*h)) ∨
        ((2^36 ∣ 46+162*h) ∧ ¬(2^37 ∣ 46+162*h)) ∨ (2^61 ∣ 56+216*h)
      · exact covered314 hp h covered below
      · exact row314 h covered below

#print axioms WCompatible
#print axioms residue_agreement_iff_remaining

end CollatzConjecture.ThreeCompatibleResidueRank
