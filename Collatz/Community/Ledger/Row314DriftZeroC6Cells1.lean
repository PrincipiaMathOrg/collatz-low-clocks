import Collatz.Community.Ledger.Row314DriftZeroLaps

/-! c=6 sibling drift-zero fusion cells (L mod 176, w mod 64), part 1/12: [(22, 29), (33, 55), (44, 5), (55, 47)].
For `h = (2^L w - 2)/3`, `B = 82+288h`, `shortcutStep^[L+11] B = shortcutStep^[L+11] (9B-1)`.
Template: Row314DriftZeroCellsB1/B2. -/

namespace CollatzConjecture.Row314DriftZeroC6Cells1
open Function


namespace C22_29

private theorem btail (R : ℕ) :
    shortcutStep^[10] (14693280768*R+6657892793) = 1162261467*R+526649723 := by
  have h1 : shortcutStep (14693280768*R+6657892793) = 22039921152*R+9986839190 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (22039921152*R+9986839190) = 11019960576*R+4993419595 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (11019960576*R+4993419595) = 16529940864*R+7490129393 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (16529940864*R+7490129393) = 24794911296*R+11235194090 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (24794911296*R+11235194090) = 12397455648*R+5617597045 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (12397455648*R+5617597045) = 18596183472*R+8426395568 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (18596183472*R+8426395568) = 9298091736*R+4213197784 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (9298091736*R+4213197784) = 4649045868*R+2106598892 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (4649045868*R+2106598892) = 2324522934*R+1053299446 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (2324522934*R+1053299446) = 1162261467*R+526649723 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

private theorem ytail (R : ℕ) :
    shortcutStep^[14] (8707129344*R+3945417947) = 1162261467*R+526649723 := by
  have h1 : shortcutStep (8707129344*R+3945417947) = 13060694016*R+5918126921 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (13060694016*R+5918126921) = 19591041024*R+8877190382 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (19591041024*R+8877190382) = 9795520512*R+4438595191 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (9795520512*R+4438595191) = 14693280768*R+6657892787 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (14693280768*R+6657892787) = 22039921152*R+9986839181 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (22039921152*R+9986839181) = 33059881728*R+14980258772 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (33059881728*R+14980258772) = 16529940864*R+7490129386 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (16529940864*R+7490129386) = 8264970432*R+3745064693 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (8264970432*R+3745064693) = 12397455648*R+5617597040 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (12397455648*R+5617597040) = 6198727824*R+2808798520 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (6198727824*R+2808798520) = 3099363912*R+1404399260 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (3099363912*R+1404399260) = 1549681956*R+702199630 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (1549681956*R+702199630) = 774840978*R+351099815 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (774840978*R+351099815) = 1162261467*R+526649723 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

/-- The caller on cell (L ≡ 22 mod 176, w ≡ 29 mod 64). -/
def caller (j w : ℕ) : ℕ := 402653184*2048^(16*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 2) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(22+176*j)*w := by
  have pw : 2^(22+176*j) = 4194304*2048^(16*j) := by
    rw [pow_add, show 176*j = 11*(16*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(16*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(16*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(16*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 2 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 402653184*P*w = 402653184*(P*w) := by ring
  have e2 : 4194304*P*w = 4194304*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(4194304*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 64 = 29) :
    shortcutStep^[33+176*j] (caller j w) = shortcutStep^[33+176*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(16*j)*w = 64*R+29 := ⟨(2187^(16*j)*w)/64, by
    have hmod : (2187^(16*j)*w) % 64 = 29 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(16*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(16*j+2)*(48*w)-55 := by
    unfold caller
    rw [show 402653184*2048^(16*j)*w = 402653184*(2048^(16*j)*w) by ring,
      show 2048^(16*j+2)*(48*w) = 201326592*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[33+176*j] (caller j w) = 1162261467*R+526649723 := by
    rw [show 33+176*j = 10+(11*(16*j+2)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(16*j+2)*(48*w) = 229582512*(2187^(16*j)*w) by ring, hR,
      show 229582512*(64*R+29)-55 = 14693280768*R+6657892793 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(6912*(2048^(16*j)*w))-991 := by
    unfold caller
    rw [show 402653184*2048^(16*j)*w = 402653184*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    omega
  have yside : shortcutStep^[33+176*j] (9*caller j w-1) = 1162261467*R+526649723 := by
    have pm : 1 ≤ 6912*(2048^(16*j)*w) := by omega
    rw [show 33+176*j = 14+(11*(16*j+0)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(6912*(2048^(16*j)*w)) = 2048^(16*j+0)*(136048896*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(16*j+0)*(136048896*w) = 136048896*(2187^(16*j)*w) by ring, hR,
      show 136048896*(64*R+29)-37 = 8707129344*R+3945417947 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 192 = 29 ∧ 3*h+2 = 2^(22+176*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (33+176*j) (caller j w),
    Row314DriftZeroLaps.labels inv (33+176*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C22_29


namespace C33_55

private theorem btail (R : ℕ) :
    shortcutStep^[10] (32134205039616*R+27615332455865) = 2541865828329*R+2184415946216 := by
  have h1 : shortcutStep (32134205039616*R+27615332455865) = 48201307559424*R+41422998683798 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (48201307559424*R+41422998683798) = 24100653779712*R+20711499341899 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (24100653779712*R+20711499341899) = 36150980669568*R+31067249012849 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (36150980669568*R+31067249012849) = 54226471004352*R+46600873519274 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (54226471004352*R+46600873519274) = 27113235502176*R+23300436759637 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (27113235502176*R+23300436759637) = 40669853253264*R+34950655139456 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (40669853253264*R+34950655139456) = 20334926626632*R+17475327569728 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (20334926626632*R+17475327569728) = 10167463313316*R+8737663784864 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (10167463313316*R+8737663784864) = 5083731656658*R+4368831892432 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (5083731656658*R+4368831892432) = 2541865828329*R+2184415946216 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

private theorem ytail (R : ℕ) :
    shortcutStep^[14] (19042491875328*R+16364641455323) = 2541865828329*R+2184415946216 := by
  have h1 : shortcutStep (19042491875328*R+16364641455323) = 28563737812992*R+24546962182985 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (28563737812992*R+24546962182985) = 42845606719488*R+36820443274478 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (42845606719488*R+36820443274478) = 21422803359744*R+18410221637239 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (21422803359744*R+18410221637239) = 32134205039616*R+27615332455859 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (32134205039616*R+27615332455859) = 48201307559424*R+41422998683789 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (48201307559424*R+41422998683789) = 72301961339136*R+62134498025684 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (72301961339136*R+62134498025684) = 36150980669568*R+31067249012842 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (36150980669568*R+31067249012842) = 18075490334784*R+15533624506421 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (18075490334784*R+15533624506421) = 27113235502176*R+23300436759632 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (27113235502176*R+23300436759632) = 13556617751088*R+11650218379816 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (13556617751088*R+11650218379816) = 6778308875544*R+5825109189908 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (6778308875544*R+5825109189908) = 3389154437772*R+2912554594954 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (3389154437772*R+2912554594954) = 1694577218886*R+1456277297477 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (1694577218886*R+1456277297477) = 2541865828329*R+2184415946216 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

/-- The caller on cell (L ≡ 33 mod 176, w ≡ 55 mod 64). -/
def caller (j w : ℕ) : ℕ := 824633720832*2048^(16*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 1) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(33+176*j)*w := by
  have pw : 2^(33+176*j) = 8589934592*2048^(16*j) := by
    rw [pow_add, show 176*j = 11*(16*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(16*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(16*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(16*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 1 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 824633720832*P*w = 824633720832*(P*w) := by ring
  have e2 : 8589934592*P*w = 8589934592*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(8589934592*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 64 = 55) :
    shortcutStep^[44+176*j] (caller j w) = shortcutStep^[44+176*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(16*j)*w = 64*R+55 := ⟨(2187^(16*j)*w)/64, by
    have hmod : (2187^(16*j)*w) % 64 = 55 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(16*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(16*j+3)*(48*w)-55 := by
    unfold caller
    rw [show 824633720832*2048^(16*j)*w = 824633720832*(2048^(16*j)*w) by ring,
      show 2048^(16*j+3)*(48*w) = 412316860416*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[44+176*j] (caller j w) = 2541865828329*R+2184415946216 := by
    rw [show 44+176*j = 10+(11*(16*j+3)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(16*j+3)*(48*w) = 502096953744*(2187^(16*j)*w) by ring, hR,
      show 502096953744*(64*R+55)-55 = 32134205039616*R+27615332455865 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(14155776*(2048^(16*j)*w))-991 := by
    unfold caller
    rw [show 824633720832*2048^(16*j)*w = 824633720832*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    omega
  have yside : shortcutStep^[44+176*j] (9*caller j w-1) = 2541865828329*R+2184415946216 := by
    have pm : 1 ≤ 14155776*(2048^(16*j)*w) := by omega
    rw [show 44+176*j = 14+(11*(16*j+1)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(14155776*(2048^(16*j)*w)) = 2048^(16*j+1)*(136048896*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(16*j+1)*(136048896*w) = 297538935552*(2187^(16*j)*w) by ring, hR,
      show 297538935552*(64*R+55)-37 = 19042491875328*R+16364641455323 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 192 = 55 ∧ 3*h+2 = 2^(33+176*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (44+176*j) (caller j w),
    Row314DriftZeroLaps.labels inv (44+176*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C33_55


namespace C44_5

private theorem btail (R : ℕ) :
    shortcutStep^[10] (70277506421640192*R+5490430189190585) = 5559060566555523*R+434301606762146 := by
  have h1 : shortcutStep (70277506421640192*R+5490430189190585) = 105416259632460288*R+8235645283785878 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (105416259632460288*R+8235645283785878) = 52708129816230144*R+4117822641892939 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (52708129816230144*R+4117822641892939) = 79062194724345216*R+6176733962839409 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (79062194724345216*R+6176733962839409) = 118593292086517824*R+9265100944259114 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (118593292086517824*R+9265100944259114) = 59296646043258912*R+4632550472129557 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (59296646043258912*R+4632550472129557) = 88944969064888368*R+6948825708194336 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (88944969064888368*R+6948825708194336) = 44472484532444184*R+3474412854097168 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (44472484532444184*R+3474412854097168) = 22236242266222092*R+1737206427048584 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (22236242266222092*R+1737206427048584) = 11118121133111046*R+868603213524292 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (11118121133111046*R+868603213524292) = 5559060566555523*R+434301606762146 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

private theorem ytail (R : ℕ) :
    shortcutStep^[14] (41645929731342336*R+3253588260261083) = 5559060566555523*R+434301606762146 := by
  have h1 : shortcutStep (41645929731342336*R+3253588260261083) = 62468894597013504*R+4880382390391625 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (62468894597013504*R+4880382390391625) = 93703341895520256*R+7320573585587438 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (93703341895520256*R+7320573585587438) = 46851670947760128*R+3660286792793719 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (46851670947760128*R+3660286792793719) = 70277506421640192*R+5490430189190579 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (70277506421640192*R+5490430189190579) = 105416259632460288*R+8235645283785869 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (105416259632460288*R+8235645283785869) = 158124389448690432*R+12353467925678804 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (158124389448690432*R+12353467925678804) = 79062194724345216*R+6176733962839402 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (79062194724345216*R+6176733962839402) = 39531097362172608*R+3088366981419701 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (39531097362172608*R+3088366981419701) = 59296646043258912*R+4632550472129552 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (59296646043258912*R+4632550472129552) = 29648323021629456*R+2316275236064776 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (29648323021629456*R+2316275236064776) = 14824161510814728*R+1158137618032388 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (14824161510814728*R+1158137618032388) = 7412080755407364*R+579068809016194 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (7412080755407364*R+579068809016194) = 3706040377703682*R+289534404508097 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (3706040377703682*R+289534404508097) = 5559060566555523*R+434301606762146 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

/-- The caller on cell (L ≡ 44 mod 176, w ≡ 5 mod 64). -/
def caller (j w : ℕ) : ℕ := 1688849860263936*2048^(16*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 2) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(44+176*j)*w := by
  have pw : 2^(44+176*j) = 17592186044416*2048^(16*j) := by
    rw [pow_add, show 176*j = 11*(16*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(16*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(16*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(16*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 2 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 1688849860263936*P*w = 1688849860263936*(P*w) := by ring
  have e2 : 17592186044416*P*w = 17592186044416*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(17592186044416*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 64 = 5) :
    shortcutStep^[55+176*j] (caller j w) = shortcutStep^[55+176*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(16*j)*w = 64*R+5 := ⟨(2187^(16*j)*w)/64, by
    have hmod : (2187^(16*j)*w) % 64 = 5 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(16*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(16*j+4)*(48*w)-55 := by
    unfold caller
    rw [show 1688849860263936*2048^(16*j)*w = 1688849860263936*(2048^(16*j)*w) by ring,
      show 2048^(16*j+4)*(48*w) = 844424930131968*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[55+176*j] (caller j w) = 5559060566555523*R+434301606762146 := by
    rw [show 55+176*j = 10+(11*(16*j+4)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(16*j+4)*(48*w) = 1098086037838128*(2187^(16*j)*w) by ring, hR,
      show 1098086037838128*(64*R+5)-55 = 70277506421640192*R+5490430189190585 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(28991029248*(2048^(16*j)*w))-991 := by
    unfold caller
    rw [show 1688849860263936*2048^(16*j)*w = 1688849860263936*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    omega
  have yside : shortcutStep^[55+176*j] (9*caller j w-1) = 5559060566555523*R+434301606762146 := by
    have pm : 1 ≤ 28991029248*(2048^(16*j)*w) := by omega
    rw [show 55+176*j = 14+(11*(16*j+2)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(28991029248*(2048^(16*j)*w)) = 2048^(16*j+2)*(136048896*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(16*j+2)*(136048896*w) = 650717652052224*(2187^(16*j)*w) by ring, hR,
      show 650717652052224*(64*R+5)-37 = 41645929731342336*R+3253588260261083 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 192 = 5 ∧ 3*h+2 = 2^(44+176*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (55+176*j) (caller j w),
    Row314DriftZeroLaps.labels inv (55+176*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C44_5


namespace C55_47

private theorem btail (R : ℕ) :
    shortcutStep^[10] (153696906544127099904*R+112871165743343338937) = 12157665459056928801*R+8928285571494932084 := by
  have h1 : shortcutStep (153696906544127099904*R+112871165743343338937) = 230545359816190649856*R+169306748615015008406 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (230545359816190649856*R+169306748615015008406) = 115272679908095324928*R+84653374307507504203 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (115272679908095324928*R+84653374307507504203) = 172909019862142987392*R+126980061461261256305 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (172909019862142987392*R+126980061461261256305) = 259363529793214481088*R+190470092191891884458 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (259363529793214481088*R+190470092191891884458) = 129681764896607240544*R+95235046095945942229 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (129681764896607240544*R+95235046095945942229) = 194522647344910860816*R+142852569143918913344 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (194522647344910860816*R+142852569143918913344) = 97261323672455430408*R+71426284571959456672 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (97261323672455430408*R+71426284571959456672) = 48630661836227715204*R+35713142285979728336 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (48630661836227715204*R+35713142285979728336) = 24315330918113857602*R+17856571142989864168 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (24315330918113857602*R+17856571142989864168) = 12157665459056928801*R+8928285571494932084 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

private theorem ytail (R : ℕ) :
    shortcutStep^[14] (91079648322445688832*R+66886616736796052699) = 12157665459056928801*R+8928285571494932084 := by
  have h1 : shortcutStep (91079648322445688832*R+66886616736796052699) = 136619472483668533248*R+100329925105194079049 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (136619472483668533248*R+100329925105194079049) = 204929208725502799872*R+150494887657791118574 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (204929208725502799872*R+150494887657791118574) = 102464604362751399936*R+75247443828895559287 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (102464604362751399936*R+75247443828895559287) = 153696906544127099904*R+112871165743343338931 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (153696906544127099904*R+112871165743343338931) = 230545359816190649856*R+169306748615015008397 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (230545359816190649856*R+169306748615015008397) = 345818039724285974784*R+253960122922522512596 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (345818039724285974784*R+253960122922522512596) = 172909019862142987392*R+126980061461261256298 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (172909019862142987392*R+126980061461261256298) = 86454509931071493696*R+63490030730630628149 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (86454509931071493696*R+63490030730630628149) = 129681764896607240544*R+95235046095945942224 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (129681764896607240544*R+95235046095945942224) = 64840882448303620272*R+47617523047972971112 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (64840882448303620272*R+47617523047972971112) = 32420441224151810136*R+23808761523986485556 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (32420441224151810136*R+23808761523986485556) = 16210220612075905068*R+11904380761993242778 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (16210220612075905068*R+11904380761993242778) = 8105110306037952534*R+5952190380996621389 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (8105110306037952534*R+5952190380996621389) = 12157665459056928801*R+8928285571494932084 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

/-- The caller on cell (L ≡ 55 mod 176, w ≡ 47 mod 64). -/
def caller (j w : ℕ) : ℕ := 3458764513820540928*2048^(16*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 1) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(55+176*j)*w := by
  have pw : 2^(55+176*j) = 36028797018963968*2048^(16*j) := by
    rw [pow_add, show 176*j = 11*(16*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(16*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(16*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(16*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 1 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 3458764513820540928*P*w = 3458764513820540928*(P*w) := by ring
  have e2 : 36028797018963968*P*w = 36028797018963968*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(36028797018963968*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 64 = 47) :
    shortcutStep^[66+176*j] (caller j w) = shortcutStep^[66+176*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(16*j)*w = 64*R+47 := ⟨(2187^(16*j)*w)/64, by
    have hmod : (2187^(16*j)*w) % 64 = 47 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(16*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(16*j+5)*(48*w)-55 := by
    unfold caller
    rw [show 3458764513820540928*2048^(16*j)*w = 3458764513820540928*(2048^(16*j)*w) by ring,
      show 2048^(16*j+5)*(48*w) = 1729382256910270464*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[66+176*j] (caller j w) = 12157665459056928801*R+8928285571494932084 := by
    rw [show 66+176*j = 10+(11*(16*j+5)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(16*j+5)*(48*w) = 2401514164751985936*(2187^(16*j)*w) by ring, hR,
      show 2401514164751985936*(64*R+47)-55 = 153696906544127099904*R+112871165743343338937 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(59373627899904*(2048^(16*j)*w))-991 := by
    unfold caller
    rw [show 3458764513820540928*2048^(16*j)*w = 3458764513820540928*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    omega
  have yside : shortcutStep^[66+176*j] (9*caller j w-1) = 12157665459056928801*R+8928285571494932084 := by
    have pm : 1 ≤ 59373627899904*(2048^(16*j)*w) := by omega
    rw [show 66+176*j = 14+(11*(16*j+3)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(59373627899904*(2048^(16*j)*w)) = 2048^(16*j+3)*(136048896*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(16*j+3)*(136048896*w) = 1423119505038213888*(2187^(16*j)*w) by ring, hR,
      show 1423119505038213888*(64*R+47)-37 = 91079648322445688832*R+66886616736796052699 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 192 = 175 ∧ 3*h+2 = 2^(55+176*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (66+176*j) (caller j w),
    Row314DriftZeroLaps.labels inv (66+176*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C55_47


end CollatzConjecture.Row314DriftZeroC6Cells1
