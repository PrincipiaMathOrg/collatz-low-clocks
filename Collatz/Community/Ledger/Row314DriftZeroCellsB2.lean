import Collatz.Community.Ledger.Row314DriftZeroLaps

/-! Clock-5 drift-zero fusion cells (L mod 88, w mod 32): (35,17), (39,9), (46,19),
(50,27), (57,25), (61,17), (68,11), (72,19), (79,1), (83,25).
For `h = (2^L w - 2)/3`, `B = 82+288h`, `shortcutStep^[L+10] B = shortcutStep^[L+10] (9B-1)`.
Template: Row314DriftZeroFusion (cell (17,1)) and Row314DriftZeroCellsA. -/

namespace CollatzConjecture.Row314DriftZeroCellsB2
open Function


namespace C61_17

private theorem btail (R : ℕ) :
    shortcutStep^[15] (4918301009412067196928*R+2612847411250160698313) = 328256967394537077627*R+174386513928347822486 := by
  have h1 : shortcutStep (4918301009412067196928*R+2612847411250160698313) = 7377451514118100795392*R+3919271116875241047470 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (7377451514118100795392*R+3919271116875241047470) = 3688725757059050397696*R+1959635558437620523735 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (3688725757059050397696*R+1959635558437620523735) = 5533088635588575596544*R+2939453337656430785603 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (5533088635588575596544*R+2939453337656430785603) = 8299632953382863394816*R+4409180006484646178405 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (8299632953382863394816*R+4409180006484646178405) = 12449449430074295092224*R+6613770009726969267608 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (12449449430074295092224*R+6613770009726969267608) = 6224724715037147546112*R+3306885004863484633804 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (6224724715037147546112*R+3306885004863484633804) = 3112362357518573773056*R+1653442502431742316902 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (3112362357518573773056*R+1653442502431742316902) = 1556181178759286886528*R+826721251215871158451 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (1556181178759286886528*R+826721251215871158451) = 2334271768138930329792*R+1240081876823806737677 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (2334271768138930329792*R+1240081876823806737677) = 3501407652208395494688*R+1860122815235710106516 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (3501407652208395494688*R+1860122815235710106516) = 1750703826104197747344*R+930061407617855053258 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (1750703826104197747344*R+930061407617855053258) = 875351913052098873672*R+465030703808927526629 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (875351913052098873672*R+465030703808927526629) = 1313027869578148310508*R+697546055713391289944 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (1313027869578148310508*R+697546055713391289944) = 656513934789074155254*R+348773027856695644972 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h15 : shortcutStep (656513934789074155254*R+348773027856695644972) = 328256967394537077627*R+174386513928347822486 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

private theorem ytail (R : ℕ) :
    shortcutStep^[8] (3112362357518573773056*R+1653442502431742316899) = 328256967394537077627*R+174386513928347822486 := by
  have h1 : shortcutStep (3112362357518573773056*R+1653442502431742316899) = 4668543536277860659584*R+2480163753647613475349 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (4668543536277860659584*R+2480163753647613475349) = 7002815304416790989376*R+3720245630471420213024 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (7002815304416790989376*R+3720245630471420213024) = 3501407652208395494688*R+1860122815235710106512 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (3501407652208395494688*R+1860122815235710106512) = 1750703826104197747344*R+930061407617855053256 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (1750703826104197747344*R+930061407617855053256) = 875351913052098873672*R+465030703808927526628 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (875351913052098873672*R+465030703808927526628) = 437675956526049436836*R+232515351904463763314 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (437675956526049436836*R+232515351904463763314) = 218837978263024718418*R+116257675952231881657 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (218837978263024718418*R+116257675952231881657) = 328256967394537077627*R+174386513928347822486 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8]

/-- The caller on cell (L ≡ 61 mod 88, w ≡ 17 mod 32): `B = 3*2^(61+88j+5)*w - 110`. -/
def caller (j w : ℕ) : ℕ := 221360928884514619392*2048^(8*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 1) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(61+88*j)*w := by
  have pw : 2^(61+88*j) = 2305843009213693952*2048^(8*j) := by
    rw [pow_add, show 88*j = 11*(8*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(8*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(8*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(8*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 1 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 221360928884514619392*P*w = 221360928884514619392*(P*w) := by ring
  have e2 : 2305843009213693952*P*w = 2305843009213693952*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(2305843009213693952*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 32 = 17) :
    shortcutStep^[71+88*j] (caller j w) = shortcutStep^[71+88*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(8*j)*w = 32*R+17 := ⟨(2187^(8*j)*w)/32, by
    have := Row314DriftZeroLaps.key_mod j w 17 hw; omega⟩
  have p : 1 ≤ 2048^(8*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(8*j+5)*(3072*w)-55 := by
    unfold caller
    rw [show 221360928884514619392*2048^(8*j)*w = 221360928884514619392*(2048^(8*j)*w) by ring,
      show 2048^(8*j+5)*(3072*w) = 110680464442257309696*(2048^(8*j)*w) by ring]
    generalize 2048^(8*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[71+88*j] (caller j w) = 328256967394537077627*R+174386513928347822486 := by
    rw [show 71+88*j = 15+(11*(8*j+5)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(8*j+5)*(3072*w) = 153696906544127099904*(2187^(8*j)*w) by ring, hR,
      show 153696906544127099904*(32*R+17)-55 = 4918301009412067196928*R+2612847411250160698313 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(3799912185593856*(2048^(8*j)*w))-991 := by
    unfold caller
    rw [show 221360928884514619392*2048^(8*j)*w = 221360928884514619392*(2048^(8*j)*w) by ring]
    generalize 2048^(8*j)*w = X at p
    omega
  have yside : shortcutStep^[71+88*j] (9*caller j w-1) = 328256967394537077627*R+174386513928347822486 := by
    have pm : 1 ≤ 3799912185593856*(2048^(8*j)*w) := by omega
    rw [show 71+88*j = 8+(11*(8*j+4)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(3799912185593856*(2048^(8*j)*w)) = 2048^(8*j+4)*(4251528*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(8*j+4)*(4251528*w) = 97261323672455430408*(2187^(8*j)*w) by ring, hR,
      show 97261323672455430408*(32*R+17)-37 = 3112362357518573773056*R+1653442502431742316899 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 96 = 49 ∧ 3*h+2 = 2^(61+88*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (71+88*j) (caller j w),
    Row314DriftZeroLaps.labels inv (71+88*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C61_17


namespace C68_11

private theorem btail (R : ℕ) :
    shortcutStep^[11] (672270269224011934980096*R+231092905045754102649353) = 79766443076872509863361*R+27419714807674925265524 := by
  have h1 : shortcutStep (672270269224011934980096*R+231092905045754102649353) = 1008405403836017902470144*R+346639357568631153974030 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (1008405403836017902470144*R+346639357568631153974030) = 504202701918008951235072*R+173319678784315576987015 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (504202701918008951235072*R+173319678784315576987015) = 756304052877013426852608*R+259979518176473365480523 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (756304052877013426852608*R+259979518176473365480523) = 1134456079315520140278912*R+389969277264710048220785 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (1134456079315520140278912*R+389969277264710048220785) = 1701684118973280210418368*R+584953915897065072331178 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (1701684118973280210418368*R+584953915897065072331178) = 850842059486640105209184*R+292476957948532536165589 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (850842059486640105209184*R+292476957948532536165589) = 1276263089229960157813776*R+438715436922798804248384 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (1276263089229960157813776*R+438715436922798804248384) = 638131544614980078906888*R+219357718461399402124192 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (638131544614980078906888*R+219357718461399402124192) = 319065772307490039453444*R+109678859230699701062096 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (319065772307490039453444*R+109678859230699701062096) = 159532886153745019726722*R+54839429615349850531048 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (159532886153745019726722*R+54839429615349850531048) = 79766443076872509863361*R+27419714807674925265524 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem ytail (R : ℕ) :
    shortcutStep^[15] (398382381762377442951168*R+136943943730817246014427) = 79766443076872509863361*R+27419714807674925265524 := by
  have h1 : shortcutStep (398382381762377442951168*R+136943943730817246014427) = 597573572643566164426752*R+205415915596225869021641 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (597573572643566164426752*R+205415915596225869021641) = 896360358965349246640128*R+308123873394338803532462 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (896360358965349246640128*R+308123873394338803532462) = 448180179482674623320064*R+154061936697169401766231 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (448180179482674623320064*R+154061936697169401766231) = 672270269224011934980096*R+231092905045754102649347 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (672270269224011934980096*R+231092905045754102649347) = 1008405403836017902470144*R+346639357568631153974021 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (1008405403836017902470144*R+346639357568631153974021) = 1512608105754026853705216*R+519959036352946730961032 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (1512608105754026853705216*R+519959036352946730961032) = 756304052877013426852608*R+259979518176473365480516 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (756304052877013426852608*R+259979518176473365480516) = 378152026438506713426304*R+129989759088236682740258 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (378152026438506713426304*R+129989759088236682740258) = 189076013219253356713152*R+64994879544118341370129 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (189076013219253356713152*R+64994879544118341370129) = 283614019828880035069728*R+97492319316177512055194 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (283614019828880035069728*R+97492319316177512055194) = 141807009914440017534864*R+48746159658088756027597 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (141807009914440017534864*R+48746159658088756027597) = 212710514871660026302296*R+73119239487133134041396 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (212710514871660026302296*R+73119239487133134041396) = 106355257435830013151148*R+36559619743566567020698 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (106355257435830013151148*R+36559619743566567020698) = 53177628717915006575574*R+18279809871783283510349 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h15 : shortcutStep (53177628717915006575574*R+18279809871783283510349) = 79766443076872509863361*R+27419714807674925265524 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

/-- The caller on cell (L ≡ 68 mod 88, w ≡ 11 mod 32): `B = 3*2^(68+88j+5)*w - 110`. -/
def caller (j w : ℕ) : ℕ := 28334198897217871282176*2048^(8*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 2) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(68+88*j)*w := by
  have pw : 2^(68+88*j) = 295147905179352825856*2048^(8*j) := by
    rw [pow_add, show 88*j = 11*(8*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(8*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(8*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(8*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 2 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 28334198897217871282176*P*w = 28334198897217871282176*(P*w) := by ring
  have e2 : 295147905179352825856*P*w = 295147905179352825856*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(295147905179352825856*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 32 = 11) :
    shortcutStep^[78+88*j] (caller j w) = shortcutStep^[78+88*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(8*j)*w = 32*R+11 := ⟨(2187^(8*j)*w)/32, by
    have := Row314DriftZeroLaps.key_mod j w 11 hw; omega⟩
  have p : 1 ≤ 2048^(8*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(8*j+6)*(192*w)-55 := by
    unfold caller
    rw [show 28334198897217871282176*2048^(8*j)*w = 28334198897217871282176*(2048^(8*j)*w) by ring,
      show 2048^(8*j+6)*(192*w) = 14167099448608935641088*(2048^(8*j)*w) by ring]
    generalize 2048^(8*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[78+88*j] (caller j w) = 79766443076872509863361*R+27419714807674925265524 := by
    rw [show 78+88*j = 11+(11*(8*j+6)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(8*j+6)*(192*w) = 21008445913250372968128*(2187^(8*j)*w) by ring, hR,
      show 21008445913250372968128*(32*R+11)-55 = 672270269224011934980096*R+231092905045754102649353 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(486388759756013568*(2048^(8*j)*w))-991 := by
    unfold caller
    rw [show 28334198897217871282176*2048^(8*j)*w = 28334198897217871282176*(2048^(8*j)*w) by ring]
    generalize 2048^(8*j)*w = X at p
    omega
  have yside : shortcutStep^[78+88*j] (9*caller j w-1) = 79766443076872509863361*R+27419714807674925265524 := by
    have pm : 1 ≤ 486388759756013568*(2048^(8*j)*w) := by omega
    rw [show 78+88*j = 15+(11*(8*j+4)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(486388759756013568*(2048^(8*j)*w)) = 2048^(8*j+4)*(544195584*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(8*j+4)*(544195584*w) = 12449449430074295092224*(2187^(8*j)*w) by ring, hR,
      show 12449449430074295092224*(32*R+11)-37 = 398382381762377442951168*R+136943943730817246014427 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 96 = 11 ∧ 3*h+2 = 2^(68+88*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (78+88*j) (caller j w),
    Row314DriftZeroLaps.labels inv (78+88*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C68_11


namespace C72_19

private theorem btail (R : ℕ) :
    shortcutStep^[15] (10756324307584190959681536*R+6386567557628113382310857) = 717897987691852588770249*R+426251930192037474582332 := by
  have h1 : shortcutStep (10756324307584190959681536*R+6386567557628113382310857) = 16134486461376286439522304*R+9579851336442170073466286 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (16134486461376286439522304*R+9579851336442170073466286) = 8067243230688143219761152*R+4789925668221085036733143 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (8067243230688143219761152*R+4789925668221085036733143) = 12100864846032214829641728*R+7184888502331627555099715 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (12100864846032214829641728*R+7184888502331627555099715) = 18151297269048322244462592*R+10777332753497441332649573 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (18151297269048322244462592*R+10777332753497441332649573) = 27226945903572483366693888*R+16165999130246161998974360 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (27226945903572483366693888*R+16165999130246161998974360) = 13613472951786241683346944*R+8082999565123080999487180 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (13613472951786241683346944*R+8082999565123080999487180) = 6806736475893120841673472*R+4041499782561540499743590 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (6806736475893120841673472*R+4041499782561540499743590) = 3403368237946560420836736*R+2020749891280770249871795 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (3403368237946560420836736*R+2020749891280770249871795) = 5105052356919840631255104*R+3031124836921155374807693 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (5105052356919840631255104*R+3031124836921155374807693) = 7657578535379760946882656*R+4546687255381733062211540 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (7657578535379760946882656*R+4546687255381733062211540) = 3828789267689880473441328*R+2273343627690866531105770 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (3828789267689880473441328*R+2273343627690866531105770) = 1914394633844940236720664*R+1136671813845433265552885 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (1914394633844940236720664*R+1136671813845433265552885) = 2871591950767410355080996*R+1705007720768149898329328 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (2871591950767410355080996*R+1705007720768149898329328) = 1435795975383705177540498*R+852503860384074949164664 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h15 : shortcutStep (1435795975383705177540498*R+852503860384074949164664) = 717897987691852588770249*R+426251930192037474582332 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

private theorem ytail (R : ℕ) :
    shortcutStep^[8] (6806736475893120841673472*R+4041499782561540499743587) = 717897987691852588770249*R+426251930192037474582332 := by
  have h1 : shortcutStep (6806736475893120841673472*R+4041499782561540499743587) = 10210104713839681262510208*R+6062249673842310749615381 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (10210104713839681262510208*R+6062249673842310749615381) = 15315157070759521893765312*R+9093374510763466124423072 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (15315157070759521893765312*R+9093374510763466124423072) = 7657578535379760946882656*R+4546687255381733062211536 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (7657578535379760946882656*R+4546687255381733062211536) = 3828789267689880473441328*R+2273343627690866531105768 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (3828789267689880473441328*R+2273343627690866531105768) = 1914394633844940236720664*R+1136671813845433265552884 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (1914394633844940236720664*R+1136671813845433265552884) = 957197316922470118360332*R+568335906922716632776442 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (957197316922470118360332*R+568335906922716632776442) = 478598658461235059180166*R+284167953461358316388221 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (478598658461235059180166*R+284167953461358316388221) = 717897987691852588770249*R+426251930192037474582332 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8]

/-- The caller on cell (L ≡ 72 mod 88, w ≡ 19 mod 32): `B = 3*2^(72+88j+5)*w - 110`. -/
def caller (j w : ℕ) : ℕ := 453347182355485940514816*2048^(8*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 2) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(72+88*j)*w := by
  have pw : 2^(72+88*j) = 4722366482869645213696*2048^(8*j) := by
    rw [pow_add, show 88*j = 11*(8*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(8*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(8*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(8*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 2 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 453347182355485940514816*P*w = 453347182355485940514816*(P*w) := by ring
  have e2 : 4722366482869645213696*P*w = 4722366482869645213696*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(4722366482869645213696*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 32 = 19) :
    shortcutStep^[82+88*j] (caller j w) = shortcutStep^[82+88*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(8*j)*w = 32*R+19 := ⟨(2187^(8*j)*w)/32, by
    have := Row314DriftZeroLaps.key_mod j w 19 hw; omega⟩
  have p : 1 ≤ 2048^(8*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(8*j+6)*(3072*w)-55 := by
    unfold caller
    rw [show 453347182355485940514816*2048^(8*j)*w = 453347182355485940514816*(2048^(8*j)*w) by ring,
      show 2048^(8*j+6)*(3072*w) = 226673591177742970257408*(2048^(8*j)*w) by ring]
    generalize 2048^(8*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[82+88*j] (caller j w) = 717897987691852588770249*R+426251930192037474582332 := by
    rw [show 82+88*j = 15+(11*(8*j+6)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(8*j+6)*(3072*w) = 336135134612005967490048*(2187^(8*j)*w) by ring, hR,
      show 336135134612005967490048*(32*R+19)-55 = 10756324307584190959681536*R+6386567557628113382310857 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(7782220156096217088*(2048^(8*j)*w))-991 := by
    unfold caller
    rw [show 453347182355485940514816*2048^(8*j)*w = 453347182355485940514816*(2048^(8*j)*w) by ring]
    generalize 2048^(8*j)*w = X at p
    omega
  have yside : shortcutStep^[82+88*j] (9*caller j w-1) = 717897987691852588770249*R+426251930192037474582332 := by
    have pm : 1 ≤ 7782220156096217088*(2048^(8*j)*w) := by omega
    rw [show 82+88*j = 8+(11*(8*j+5)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(7782220156096217088*(2048^(8*j)*w)) = 2048^(8*j+5)*(4251528*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(8*j+5)*(4251528*w) = 212710514871660026302296*(2187^(8*j)*w) by ring, hR,
      show 212710514871660026302296*(32*R+19)-37 = 6806736475893120841673472*R+4041499782561540499743587 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 96 = 83 ∧ 3*h+2 = 2^(72+88*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (82+88*j) (caller j w),
    Row314DriftZeroLaps.labels inv (82+88*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C72_19


namespace C79_1

private theorem btail (R : ℕ) :
    shortcutStep^[11] (1470255078792914101801469952*R+45945471212278565681295881) = 174449211009120179071170507*R+5451537844035005595974072 := by
  have h1 : shortcutStep (1470255078792914101801469952*R+45945471212278565681295881) = 2205382618189371152702204928*R+68918206818417848521943822 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (2205382618189371152702204928*R+68918206818417848521943822) = 1102691309094685576351102464*R+34459103409208924260971911 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (1102691309094685576351102464*R+34459103409208924260971911) = 1654036963642028364526653696*R+51688655113813386391457867 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (1654036963642028364526653696*R+51688655113813386391457867) = 2481055445463042546789980544*R+77532982670720079587186801 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (2481055445463042546789980544*R+77532982670720079587186801) = 3721583168194563820184970816*R+116299474006080119380780202 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (3721583168194563820184970816*R+116299474006080119380780202) = 1860791584097281910092485408*R+58149737003040059690390101 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (1860791584097281910092485408*R+58149737003040059690390101) = 2791187376145922865138728112*R+87224605504560089535585152 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (2791187376145922865138728112*R+87224605504560089535585152) = 1395593688072961432569364056*R+43612302752280044767792576 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (1395593688072961432569364056*R+43612302752280044767792576) = 697796844036480716284682028*R+21806151376140022383896288 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (697796844036480716284682028*R+21806151376140022383896288) = 348898422018240358142341014*R+10903075688070011191948144 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (348898422018240358142341014*R+10903075688070011191948144) = 174449211009120179071170507*R+5451537844035005595974072 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem ytail (R : ℕ) :
    shortcutStep^[15] (871262268914319467734204416*R+27226945903572483366693851) = 174449211009120179071170507*R+5451537844035005595974072 := by
  have h1 : shortcutStep (871262268914319467734204416*R+27226945903572483366693851) = 1306893403371479201601306624*R+40840418855358725050040777 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (1306893403371479201601306624*R+40840418855358725050040777) = 1960340105057218802401959936*R+61260628283038087575061166 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (1960340105057218802401959936*R+61260628283038087575061166) = 980170052528609401200979968*R+30630314141519043787530583 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (980170052528609401200979968*R+30630314141519043787530583) = 1470255078792914101801469952*R+45945471212278565681295875 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (1470255078792914101801469952*R+45945471212278565681295875) = 2205382618189371152702204928*R+68918206818417848521943813 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (2205382618189371152702204928*R+68918206818417848521943813) = 3308073927284056729053307392*R+103377310227626772782915720 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (3308073927284056729053307392*R+103377310227626772782915720) = 1654036963642028364526653696*R+51688655113813386391457860 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (1654036963642028364526653696*R+51688655113813386391457860) = 827018481821014182263326848*R+25844327556906693195728930 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (827018481821014182263326848*R+25844327556906693195728930) = 413509240910507091131663424*R+12922163778453346597864465 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (413509240910507091131663424*R+12922163778453346597864465) = 620263861365760636697495136*R+19383245667680019896796698 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (620263861365760636697495136*R+19383245667680019896796698) = 310131930682880318348747568*R+9691622833840009948398349 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (310131930682880318348747568*R+9691622833840009948398349) = 465197896024320477523121352*R+14537434250760014922597524 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (465197896024320477523121352*R+14537434250760014922597524) = 232598948012160238761560676*R+7268717125380007461298762 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (232598948012160238761560676*R+7268717125380007461298762) = 116299474006080119380780338*R+3634358562690003730649381 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h15 : shortcutStep (116299474006080119380780338*R+3634358562690003730649381) = 174449211009120179071170507*R+5451537844035005595974072 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

/-- The caller on cell (L ≡ 79 mod 88, w ≡ 1 mod 32): `B = 3*2^(79+88j+5)*w - 110`. -/
def caller (j w : ℕ) : ℕ := 58028439341502200385896448*2048^(8*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 1) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(79+88*j)*w := by
  have pw : 2^(79+88*j) = 604462909807314587353088*2048^(8*j) := by
    rw [pow_add, show 88*j = 11*(8*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(8*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(8*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(8*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 1 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 58028439341502200385896448*P*w = 58028439341502200385896448*(P*w) := by ring
  have e2 : 604462909807314587353088*P*w = 604462909807314587353088*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(604462909807314587353088*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 32 = 1) :
    shortcutStep^[89+88*j] (caller j w) = shortcutStep^[89+88*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(8*j)*w = 32*R+1 := ⟨(2187^(8*j)*w)/32, by
    have := Row314DriftZeroLaps.key_mod j w 1 hw; omega⟩
  have p : 1 ≤ 2048^(8*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(8*j+7)*(192*w)-55 := by
    unfold caller
    rw [show 58028439341502200385896448*2048^(8*j)*w = 58028439341502200385896448*(2048^(8*j)*w) by ring,
      show 2048^(8*j+7)*(192*w) = 29014219670751100192948224*(2048^(8*j)*w) by ring]
    generalize 2048^(8*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[89+88*j] (caller j w) = 174449211009120179071170507*R+5451537844035005595974072 := by
    rw [show 89+88*j = 11+(11*(8*j+7)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(8*j+7)*(192*w) = 45945471212278565681295936*(2187^(8*j)*w) by ring, hR,
      show 45945471212278565681295936*(32*R+1)-55 = 1470255078792914101801469952*R+45945471212278565681295881 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(996124179980315787264*(2048^(8*j)*w))-991 := by
    unfold caller
    rw [show 58028439341502200385896448*2048^(8*j)*w = 58028439341502200385896448*(2048^(8*j)*w) by ring]
    generalize 2048^(8*j)*w = X at p
    omega
  have yside : shortcutStep^[89+88*j] (9*caller j w-1) = 174449211009120179071170507*R+5451537844035005595974072 := by
    have pm : 1 ≤ 996124179980315787264*(2048^(8*j)*w) := by omega
    rw [show 89+88*j = 15+(11*(8*j+5)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(996124179980315787264*(2048^(8*j)*w)) = 2048^(8*j+5)*(544195584*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(8*j+5)*(544195584*w) = 27226945903572483366693888*(2187^(8*j)*w) by ring, hR,
      show 27226945903572483366693888*(32*R+1)-37 = 871262268914319467734204416*R+27226945903572483366693851 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 96 = 1 ∧ 3*h+2 = 2^(79+88*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (89+88*j) (caller j w),
    Row314DriftZeroLaps.labels inv (89+88*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C79_1


namespace C83_25

private theorem btail (R : ℕ) :
    shortcutStep^[15] (23524081260686625628823519232*R+18378188484911426272518374345) = 1570042899082081611640534563*R+1226596014907876259094167624 := by
  have h1 : shortcutStep (23524081260686625628823519232*R+18378188484911426272518374345) = 35286121891029938443235278848*R+27567282727367139408777561518 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (35286121891029938443235278848*R+27567282727367139408777561518) = 17643060945514969221617639424*R+13783641363683569704388780759 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (17643060945514969221617639424*R+13783641363683569704388780759) = 26464591418272453832426459136*R+20675462045525354556583171139 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (26464591418272453832426459136*R+20675462045525354556583171139) = 39696887127408680748639688704*R+31013193068288031834874756709 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (39696887127408680748639688704*R+31013193068288031834874756709) = 59545330691113021122959533056*R+46519789602432047752312135064 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (59545330691113021122959533056*R+46519789602432047752312135064) = 29772665345556510561479766528*R+23259894801216023876156067532 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (29772665345556510561479766528*R+23259894801216023876156067532) = 14886332672778255280739883264*R+11629947400608011938078033766 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (14886332672778255280739883264*R+11629947400608011938078033766) = 7443166336389127640369941632*R+5814973700304005969039016883 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (7443166336389127640369941632*R+5814973700304005969039016883) = 11164749504583691460554912448*R+8722460550456008953558525325 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (11164749504583691460554912448*R+8722460550456008953558525325) = 16747124256875537190832368672*R+13083690825684013430337787988 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (16747124256875537190832368672*R+13083690825684013430337787988) = 8373562128437768595416184336*R+6541845412842006715168893994 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (8373562128437768595416184336*R+6541845412842006715168893994) = 4186781064218884297708092168*R+3270922706421003357584446997 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (4186781064218884297708092168*R+3270922706421003357584446997) = 6280171596328326446562138252*R+4906384059631505036376670496 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (6280171596328326446562138252*R+4906384059631505036376670496) = 3140085798164163223281069126*R+2453192029815752518188335248 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h15 : shortcutStep (3140085798164163223281069126*R+2453192029815752518188335248) = 1570042899082081611640534563*R+1226596014907876259094167624 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

private theorem ytail (R : ℕ) :
    shortcutStep^[8] (14886332672778255280739883264*R+11629947400608011938078033763) = 1570042899082081611640534563*R+1226596014907876259094167624 := by
  have h1 : shortcutStep (14886332672778255280739883264*R+11629947400608011938078033763) = 22329499009167382921109824896*R+17444921100912017907117050645 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (22329499009167382921109824896*R+17444921100912017907117050645) = 33494248513751074381664737344*R+26167381651368026860675575968 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (33494248513751074381664737344*R+26167381651368026860675575968) = 16747124256875537190832368672*R+13083690825684013430337787984 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (16747124256875537190832368672*R+13083690825684013430337787984) = 8373562128437768595416184336*R+6541845412842006715168893992 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (8373562128437768595416184336*R+6541845412842006715168893992) = 4186781064218884297708092168*R+3270922706421003357584446996 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (4186781064218884297708092168*R+3270922706421003357584446996) = 2093390532109442148854046084*R+1635461353210501678792223498 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (2093390532109442148854046084*R+1635461353210501678792223498) = 1046695266054721074427023042*R+817730676605250839396111749 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (1046695266054721074427023042*R+817730676605250839396111749) = 1570042899082081611640534563*R+1226596014907876259094167624 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8]

/-- The caller on cell (L ≡ 83 mod 88, w ≡ 25 mod 32): `B = 3*2^(83+88j+5)*w - 110`. -/
def caller (j w : ℕ) : ℕ := 928455029464035206174343168*2048^(8*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 1) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(83+88*j)*w := by
  have pw : 2^(83+88*j) = 9671406556917033397649408*2048^(8*j) := by
    rw [pow_add, show 88*j = 11*(8*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(8*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(8*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(8*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 1 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 928455029464035206174343168*P*w = 928455029464035206174343168*(P*w) := by ring
  have e2 : 9671406556917033397649408*P*w = 9671406556917033397649408*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(9671406556917033397649408*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 32 = 25) :
    shortcutStep^[93+88*j] (caller j w) = shortcutStep^[93+88*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(8*j)*w = 32*R+25 := ⟨(2187^(8*j)*w)/32, by
    have := Row314DriftZeroLaps.key_mod j w 25 hw; omega⟩
  have p : 1 ≤ 2048^(8*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(8*j+7)*(3072*w)-55 := by
    unfold caller
    rw [show 928455029464035206174343168*2048^(8*j)*w = 928455029464035206174343168*(2048^(8*j)*w) by ring,
      show 2048^(8*j+7)*(3072*w) = 464227514732017603087171584*(2048^(8*j)*w) by ring]
    generalize 2048^(8*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[93+88*j] (caller j w) = 1570042899082081611640534563*R+1226596014907876259094167624 := by
    rw [show 93+88*j = 15+(11*(8*j+7)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(8*j+7)*(3072*w) = 735127539396457050900734976*(2187^(8*j)*w) by ring, hR,
      show 735127539396457050900734976*(32*R+25)-55 = 23524081260686625628823519232*R+18378188484911426272518374345 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(15937986879685052596224*(2048^(8*j)*w))-991 := by
    unfold caller
    rw [show 928455029464035206174343168*2048^(8*j)*w = 928455029464035206174343168*(2048^(8*j)*w) by ring]
    generalize 2048^(8*j)*w = X at p
    omega
  have yside : shortcutStep^[93+88*j] (9*caller j w-1) = 1570042899082081611640534563*R+1226596014907876259094167624 := by
    have pm : 1 ≤ 15937986879685052596224*(2048^(8*j)*w) := by omega
    rw [show 93+88*j = 8+(11*(8*j+6)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(15937986879685052596224*(2048^(8*j)*w)) = 2048^(8*j+6)*(4251528*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(8*j+6)*(4251528*w) = 465197896024320477523121352*(2187^(8*j)*w) by ring, hR,
      show 465197896024320477523121352*(32*R+25)-37 = 14886332672778255280739883264*R+11629947400608011938078033763 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 96 = 25 ∧ 3*h+2 = 2^(83+88*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (93+88*j) (caller j w),
    Row314DriftZeroLaps.labels inv (93+88*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C83_25



end CollatzConjecture.Row314DriftZeroCellsB2
