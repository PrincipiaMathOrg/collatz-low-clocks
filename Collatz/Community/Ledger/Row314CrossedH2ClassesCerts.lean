import Collatz.Community.Ledger.Row314CrossedH2NeverKept

namespace CollatzConjecture.Row314CrossedH2Kept
open ThreeHeightSixGateCertificates (Form Gate value Avoids)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 70000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 4096

def lowCtxC : List (ℕ × ℕ) := [(27154738, 37748736), (99802137394, 154618822656), (15492202771762, 39582418599936), (69595762341682, 158329674399744), (16754793778, 77309411328), (3787610604850, 4947802324992), (5110131764530, 9895604649984), (11752863077170, 79164837199872), (4672295750962, 19791209299968), (3657224613682, 9895604649984), (117780056455474, 158329674399744), (35893207157554, 39582418599936), (1375282, 2359296), (261094501317682, 5066549580791808), (4843980520498, 9895604649984), (393256048852018, 633318697598976), (71138305965106, 1266637395197952), (585100096240690, 2533274790395904)]
def footCtxC : List (ℕ × ℕ × List (ℕ × ℕ)) := [(27154738, 37748736, [(1594323, 336928), (59049, 9675), (129140163, 75508565), (3486784401, 2599853315), (3486784401, 275330381), (3486784401, 1825012337)]), (99802137394, 154618822656, []), (15492202771762, 39582418599936, [(129140163, 67769705), (3486784401, 3331880327), (3486784401, 1007357393), (3486784401, 1394777882)]), (69595762341682, 158329674399744, [(1594323, 374709)]), (16754793778, 77309411328, [(129140163, 16490532), (43046721, 995950), (129140163, 112598560), (177147, 78649), (3486784401, 2750223036), (3486784401, 1587961569), (3486784401, 1200541080)]), (3787610604850, 4947802324992, [(129140163, 66568713), (3486784401, 609701415), (3486784401, 2934224349), (3486784401, 2546803860)]), (5110131764530, 9895604649984, [(129140163, 70574576), (177147, 53953), (3486784401, 987841742), (3486784401, 2150103209), (3486784401, 213000764)]), (11752863077170, 79164837199872, [(59049, 30616)]), (4672295750962, 19791209299968, [(129140163, 123852437), (177147, 107199), (3486784401, 2519588465), (3486784401, 1357326998), (3486784401, 2132167976)]), (3657224613682, 9895604649984, [(1594323, 706353)]), (117780056455474, 158329674399744, [(1594323, 770624), (59049, 29404), (129140163, 48768888), (1594323, 132341), (3486784401, 1704207603), (3486784401, 2866469070), (3486784401, 2091628092)]), (35893207157554, 39582418599936, []), (177426022034, 274877906944, [(1594323, 11657), (43046721, 23408300), (129140163, 36223310), (129140163, 100724060), (1162261467, 270514046)]), (123725799718546, 281474976710656, [(1594323, 613428), (43046721, 37528350), (129140163, 8681838), (129140163, 36111579), (1162261467, 486313134)]), (20893978803858, 140737488355328, [(1594323, 1303838), (43046721, 16143731), (129140163, 44544149), (129140163, 99403631), (1162261467, 354105926)]), (6501732646546, 17592186044416, [(1594323, 1337211), (43046721, 30774267), (129140163, 51152652), (129140163, 128837448), (1162261467, 797369382)]), (63810146057874, 70368744177664, [(1594323, 700621), (43046721, 20814469), (129140163, 101240827), (129140163, 120662026), (1162261467, 998065906)]), (261094501317682, 5066549580791808, [(1594323, 64107)]), (4843980520498, 9895604649984, [(1594323, 1457035)]), (393256048852018, 633318697598976, [(1594323, 436004)]), (71138305965106, 1266637395197952, [(1594323, 801960)]), (585100096240690, 2533274790395904, [(1594323, 1289686)])]
def usedCtxC : List (ℕ × ℕ) := [(27154738, 37748736), (99802137394, 154618822656), (15492202771762, 39582418599936), (69595762341682, 158329674399744), (16754793778, 77309411328), (3787610604850, 4947802324992), (5110131764530, 9895604649984), (11752863077170, 79164837199872), (4672295750962, 19791209299968), (3657224613682, 9895604649984), (117780056455474, 158329674399744), (35893207157554, 39582418599936), (726945202, 3439853568), (22714092086202802, 43283374739030016), (1116732559769833906, 1168651117953810432), (337631814467293618, 1168651117953810432), (467481938684383666, 1168651117953810432), (61036649753514418, 259700248434180096), (10795045963186, 84537841287168), (733465982386, 31701690482688), (82923033900466, 95105071448064), (3127739015602, 7044820107264), (1800353299383730, 2282521714753536), (1039512727799218, 2282521714753536), (785899203937714, 2282521714753536), (2788945085782450, 5410421842378752), (25543887978420658, 146081389744226304), (122931481141238194, 146081389744226304), (106700215614101938, 146081389744226304), (274641290026930, 901736973729792), (311692696575922, 601157982486528), (20755554773581234, 21641687369515008), (1091359319980978, 1803473947459584), (422240026632732082, 584325558976905216), (227464840307097010, 584325558976905216), (357314964524187058, 584325558976905216), (7191145770118066, 16231265527136256), (6973751988150706, 14427791579676672), (7184635071152050, 14427791579676672), (336831681130930, 4057816381784064)]
def usedPinCtxC : List (ℕ × ℕ × List (ℕ × ℕ)) := [(563651506, 3439853568, [(16384, 11852)]), (24135488434, 41278242816, [(256, 104)]), (831014720434, 1114512556032, [(256, 234)]), (88006349746, 1114512556032, [(256, 64)]), (583345263538, 1114512556032, [(256, 92)])]
def edgeCtxC : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) := [(27154738, 37748736, [(1594323, 336928), (59049, 9675), (129140163, 75508565), (3486784401, 2599853315), (3486784401, 275330381), (3486784401, 1825012337)], [(1594323, 336928, 4710322, 3359232, 82411817266, 58773123072), (59049, 9675, 6018994, 3359232, 3900307762, 2176782336), (129140163, 75508565, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 2599853315, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 275330381, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1825012337, 783890866, 272097792, 92575943492914, 32134205039616)]), (99802137394, 154618822656, [], []), (15492202771762, 39582418599936, [(129140163, 67769705), (3486784401, 3331880327), (3486784401, 1007357393), (3486784401, 1394777882)], [(129140163, 67769705, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 3331880327, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 1007357393, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1394777882, 783890866, 272097792, 92575943492914, 32134205039616)]), (69595762341682, 158329674399744, [(1594323, 374709)], [(1594323, 374709, 53154226, 30233088, 51665909554, 29386561536)]), (16754793778, 77309411328, [(129140163, 16490532), (43046721, 995950), (129140163, 112598560), (177147, 78649), (3486784401, 2750223036), (3486784401, 1587961569), (3486784401, 1200541080)], [(129140163, 16490532, 19561906, 10077696, 2310221974834, 1190155742208), (43046721, 995950, 41500594, 30233088, 4356566318386, 3173748645888), (129140163, 112598560, 143397298, 90699264, 15053274717490, 9521245937664), (177147, 78649, 5129650, 3359232, 9972038962, 6530347008), (3486784401, 2750223036, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 1587961569, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1200541080, 783890866, 272097792, 92575943492914, 32134205039616)]), (3787610604850, 4947802324992, [(129140163, 66568713), (3486784401, 609701415), (3486784401, 2934224349), (3486784401, 2546803860)], [(129140163, 66568713, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 609701415, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 2934224349, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 2546803860, 783890866, 272097792, 92575943492914, 32134205039616)]), (5110131764530, 9895604649984, [(129140163, 70574576), (177147, 53953), (3486784401, 987841742), (3486784401, 2150103209), (3486784401, 213000764)], [(177147, 53953, 5129650, 3359232, 9972038962, 6530347008)]), (11752863077170, 79164837199872, [(59049, 30616)], [(59049, 30616, 2028466, 1119744, 15773340466, 8707129344)]), (4672295750962, 19791209299968, [(129140163, 123852437), (177147, 107199), (3486784401, 2519588465), (3486784401, 1357326998), (3486784401, 2132167976)], [(129140163, 123852437, 19561906, 10077696, 2310221974834, 1190155742208), (177147, 107199, 5129650, 3359232, 9972038962, 6530347008), (3486784401, 2519588465, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 1357326998, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 2132167976, 783890866, 272097792, 92575943492914, 32134205039616)]), (3657224613682, 9895604649984, [(1594323, 706353)], [(1594323, 706353, 53154226, 30233088, 51665909554, 29386561536)]), (117780056455474, 158329674399744, [(1594323, 770624), (59049, 29404), (129140163, 48768888), (1594323, 132341), (3486784401, 1704207603), (3486784401, 2866469070), (3486784401, 2091628092)], [(1594323, 770624, 4710322, 3359232, 82411817266, 58773123072), (59049, 29404, 6018994, 3359232, 3900307762, 2176782336), (1594323, 132341, 40661938, 30233088, 2529497921842, 1880739938304)]), (35893207157554, 39582418599936, [], [])]
def buyerCtxC : List (ℕ × ℕ) := [(726945202, 3439853568), (563651506, 3439853568), (24135488434, 41278242816), (831014720434, 1114512556032), (88006349746, 1114512556032), (583345263538, 1114512556032), (22714092086202802, 43283374739030016), (1116732559769833906, 1168651117953810432), (337631814467293618, 1168651117953810432), (467481938684383666, 1168651117953810432), (61036649753514418, 259700248434180096), (10795045963186, 84537841287168), (733465982386, 31701690482688), (82923033900466, 95105071448064), (3127739015602, 7044820107264), (1800353299383730, 2282521714753536), (1039512727799218, 2282521714753536), (785899203937714, 2282521714753536), (2788945085782450, 5410421842378752), (25543887978420658, 146081389744226304), (122931481141238194, 146081389744226304), (106700215614101938, 146081389744226304), (274641290026930, 901736973729792), (311692696575922, 601157982486528), (20755554773581234, 21641687369515008), (1091359319980978, 1803473947459584), (422240026632732082, 584325558976905216), (227464840307097010, 584325558976905216), (357314964524187058, 584325558976905216), (7191145770118066, 16231265527136256), (6973751988150706, 14427791579676672), (7184635071152050, 14427791579676672), (336831681130930, 4057816381784064)]

theorem known_okC {gs : List Gate} (h : Row314JointCheap.Known gs) :
    gs.all (fun g => lowCtxC.all (fun p => gateOk p.1 p.2 [] g)) = true := by
  cases h <;> decide +kernel

theorem path_okC {rs : List Row314FootInterior.Receipt} (h : Row314JointInterior.PathData rs) :
    rs.all (fun r => lowCtxC.all (fun p => gateOk p.1 p.2 [] r.gate)) = true := by
  cases h <;> decide +kernel

theorem companion_okC {gs : List Gate} (h : Row314FootRank.CompanionBook gs) :
    gs.all (fun g => footCtxC.all (fun p => gateOk p.1 p.2.1 p.2.2 g)) = true := by
  cases h <;> decide +kernel

theorem used_okC {rs : List Row314FootOne.Ticket} (h : Row314TwoFamilyIndependentOne.Used rs) :
    rs.all (fun r => usedCtxC.all (fun p => gateOk p.1 p.2 [] r.gate)) = true := by
  cases h <;> decide +kernel

theorem used_pin_okC {rs : List Row314FootOne.Ticket} (h : Row314TwoFamilyIndependentOne.Used rs) :
    rs.all (fun r => usedPinCtxC.all (fun p => gateOk p.1 p.2.1 p.2.2 r.gate)) = true := by
  cases h <;> decide +kernel

theorem carry_okC {f : Form} {gs : List Gate} (h : Row314CarrySix.Book f gs) :
    gs.all (fun g =>
      (edgeCtxC.all (fun p =>
        gateOk p.1 p.2.1 p.2.2.1 g &&
        p.2.2.2.all (fun x =>
          decide (f = ⟨x.2.2.1, x.2.2.2.1⟩ ∧ g.form = ⟨x.2.2.2.2.1, x.2.2.2.2.2⟩) ||
          decide (Avoids (p.1 + p.2.1 * x.2.1) (p.2.1 * x.1)
            g.form.slope (g.form.constant % g.form.slope))))) &&
      buyerCtxC.all (fun p => gateOk p.1 p.2 [] g)) = true := by
  cases h <;> decide +kernel

theorem not_lowC {a s q : ℕ} (ctx : (a, s) ∈ lowCtxC) :
    ¬ Row314LocalizedFootprints.LowDonors (a + s * q) := by
  intro hit
  have h := Row314LocalizedFootprints.lowDonors_subset hit
  unfold Row314StratifiedFootprints.LowDonors at h
  rcases h with cheap | interior
  · unfold Row314JointCheap.ExtraCheap at cheap
    obtain ⟨gs, known, g, mem, hit⟩ := cheap
    have all := List.all_eq_true.mp (known_okC known) g mem
    have ok := List.all_eq_true.mp all (a, s) ctx
    obtain ⟨m, r, mem2, -⟩ := gate_hit ok hit
    cases mem2
  · unfold Row314JointInterior.Donors at interior
    obtain ⟨rs, path, r, mem, hit⟩ := interior
    have all := List.all_eq_true.mp (path_okC path) r mem
    have ok := List.all_eq_true.mp all (a, s) ctx
    obtain ⟨m, r', mem2, -⟩ := gate_hit ok hit
    cases mem2

theorem foot_pinC {a s q : ℕ} {classes : List (ℕ × ℕ)}
    (ctx : (a, s, classes) ∈ footCtxC)
    (hit : Row314FootRank.Foot (a + s * q)) :
    ∃ m r, (m, r) ∈ classes ∧ q % m = r % m := by
  unfold Row314FootRank.Foot at hit
  obtain ⟨gs, book, g, mem, hit⟩ := hit
  have all := List.all_eq_true.mp (companion_okC book) g mem
  have ok := List.all_eq_true.mp all (a, s, classes) ctx
  exact gate_hit ok hit

theorem not_usedC {a s q : ℕ} (ctx : (a, s) ∈ usedCtxC)
    {rs : List Row314FootOne.Ticket} (used : Row314TwoFamilyIndependentOne.Used rs)
    {r : Row314FootOne.Ticket} (mem : r ∈ rs) {t : ℕ}
    (eq : a + s * q = value r.gate.form t) : False := by
  have all := List.all_eq_true.mp (used_okC used) r mem
  have ok := List.all_eq_true.mp all (a, s) ctx
  have hit : (a + s * q) % r.gate.form.slope = r.gate.form.constant % r.gate.form.slope := by
    rw [eq]; unfold value; exact Nat.add_mul_mod_self_left _ _ _
  obtain ⟨m, r', mem2, -⟩ := gate_hit ok hit
  cases mem2

theorem used_pinC {a s q : ℕ} {classes : List (ℕ × ℕ)}
    (ctx : (a, s, classes) ∈ usedPinCtxC)
    {rs : List Row314FootOne.Ticket} (used : Row314TwoFamilyIndependentOne.Used rs)
    {r : Row314FootOne.Ticket} (mem : r ∈ rs) {t : ℕ}
    (eq : a + s * q = value r.gate.form t) :
    ∃ m r', (m, r') ∈ classes ∧ q % m = r' % m := by
  have all := List.all_eq_true.mp (used_pin_okC used) r mem
  have ok := List.all_eq_true.mp all (a, s, classes) ctx
  have hit : (a + s * q) % r.gate.form.slope = r.gate.form.constant % r.gate.form.slope := by
    rw [eq]; unfold value; exact Nat.add_mul_mod_self_left _ _ _
  exact gate_hit ok hit

theorem not_carry_gateC {a s q : ℕ} (ctx : (a, s) ∈ buyerCtxC)
    {f : Form} {gs : List Gate} (book : Row314CarrySix.Book f gs)
    {g : Gate} (mem : g ∈ gs) {t : ℕ}
    (eq : a + s * q = value g.form t) : False := by
  have all := List.all_eq_true.mp (carry_okC book) g mem
  rw [Bool.and_eq_true] at all
  have ok := List.all_eq_true.mp all.2 (a, s) ctx
  have hit : (a + s * q) % g.form.slope = g.form.constant % g.form.slope := by
    rw [eq]; unfold value; exact Nat.add_mul_mod_self_left _ _ _
  obtain ⟨m, r, mem2, -⟩ := gate_hit ok hit
  cases mem2


theorem six_falseC {b bs mod r fc fs gc gs t0 T B0 S c m z0 zu w q : ℕ}
    {balls : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hq : q = r + mod * w)
    {allclasses : List (ℕ × ℕ)} (ectx : (b, bs, allclasses, balls) ∈ edgeCtxC)
    (ballmem : (mod, r, fc, fs, gc, gs) ∈ balls)
    (buyctx : (B0, S) ∈ buyerCtxC) (usedctx : (B0, S) ∈ usedCtxC)
    (h1 : b + bs * r = gc + gs * t0) (h2 : bs * mod = gs * T)
    (h3 : B0 = fc + fs * t0) (h4 : S = fs * T)
    (h5 : B0 = 946 + 4608 * (c + m * z0)) (h6 : S = 4608 * (m * zu))
    (hgs : 0 < gs) (hsix : ∀ x, Row314TwoFamilyLower.SixImages x → x ≠ B0 + S * w) (hsel : ∀ z, Row314SixWithoutFive.Selected (c + m * z))
    (six : Row314MiddleFootprints.SixDonor (b + bs * q)) : False := by
  unfold Row314MiddleFootprints.SixDonor Row314CarrySix.Edge at six
  obtain ⟨buyer, earlier, f, gs', book, g, gmem, t, hbuyer, hcaller⟩ := six
  have all := List.all_eq_true.mp (carry_okC book) g gmem
  rw [Bool.and_eq_true] at all
  have ectx' := List.all_eq_true.mp all.1 (b, bs, allclasses, balls) ectx
  rw [Bool.and_eq_true] at ectx'
  have hforce := List.all_eq_true.mp ectx'.2 (mod, r, fc, fs, gc, gs) ballmem
  rw [Bool.or_eq_true] at hforce
  have hfg : f = ⟨fc, fs⟩ ∧ g.form = ⟨gc, gs⟩ := by
    rcases hforce with hfeq | hmiss
    · exact of_decide_eq_true hfeq
    · exfalso
      have hhit : ((b + bs * r) + (bs * mod) * w) % g.form.slope =
          g.form.constant % g.form.slope := by
        have heq : (b + bs * r) + (bs * mod) * w = b + bs * q := by rw [hq]; ring
        rw [heq, hcaller]
        unfold value
        exact Nat.add_mul_mod_self_left _ _ _
      exact avoids_at (of_decide_eq_true hmiss) w hhit
  have ht : t = t0 + T * w := by
    rw [hfg.2] at hcaller
    change b + bs * q = gc + gs * t at hcaller
    have key : gc + gs * t = gc + gs * (t0 + T * w) := by
      calc gc + gs * t = b + bs * q := hcaller.symm
      _ = (b + bs * r) + (bs * mod) * w := by rw [hq]; ring
      _ = gc + gs * (t0 + T * w) := by rw [h1, h2]; ring
    exact Nat.eq_of_mul_eq_mul_left hgs (Nat.add_left_cancel key)
  have hbuy : buyer = B0 + S * w := by
    rw [hfg.1, ht] at hbuyer
    change buyer = fc + fs * (t0 + T * w) at hbuyer
    calc buyer = fc + fs * (t0 + T * w) := hbuyer
    _ = B0 + S * w := by rw [h3, h4]; ring
  unfold Row314ChooseSix.Earlier at earlier
  rcases earlier with cheap | notsel
  · unfold Row314TwoFamilyIndependentFootprints.CheapSix at cheap
    rcases cheap with ticket | ⟨-, a, edge⟩ | siximages
    · unfold Row314TwoFamilyIndependentOne.SixDonor at ticket
      obtain ⟨-, rs, used, r', rmem, t', eq⟩ := ticket
      rw [hbuy] at eq
      exact not_usedC usedctx used rmem eq
    · unfold Row314CarrySix.Edge at edge
      obtain ⟨f2, gs2, book2, g2, gmem2, t2, -, eq⟩ := edge
      rw [hbuy] at eq
      exact not_carry_gateC buyctx book2 gmem2 eq
    · rw [hbuy] at siximages
      exact hsix _ siximages rfl
  · apply notsel
    have hidx : (buyer - 946) / 4608 = c + m * (z0 + zu * w) := by
      have hbuy2 : buyer = 946 + 4608 * (c + m * (z0 + zu * w)) := by
        rw [hbuy, h5, h6]; ring
      omega
    rw [hidx]
    exact hsel _


theorem six_false_pinC {b bs mod r fc fs gc gs t0 T B0 S c m z0 zu w q : ℕ}
    {balls : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hq : q = r + mod * w)
    {allclasses : List (ℕ × ℕ)} (ectx : (b, bs, allclasses, balls) ∈ edgeCtxC)
    (ballmem : (mod, r, fc, fs, gc, gs) ∈ balls)
    (buyctx : (B0, S) ∈ buyerCtxC) {M R mwp rwp : ℕ} (usedctx : (B0, S, [(mwp, rwp)]) ∈ usedPinCtxC)
    (hM : M = mod * mwp) (hR : R = r + mod * rwp) (hoff : q % M ≠ R % M)
    (h1 : b + bs * r = gc + gs * t0) (h2 : bs * mod = gs * T)
    (h3 : B0 = fc + fs * t0) (h4 : S = fs * T)
    (h5 : B0 = 946 + 4608 * (c + m * z0)) (h6 : S = 4608 * (m * zu))
    (hgs : 0 < gs) (hsix : ∀ x, Row314TwoFamilyLower.SixImages x → x ≠ B0 + S * w) (hsel : ∀ z, Row314SixWithoutFive.Selected (c + m * z))
    (six : Row314MiddleFootprints.SixDonor (b + bs * q)) : False := by
  unfold Row314MiddleFootprints.SixDonor Row314CarrySix.Edge at six
  obtain ⟨buyer, earlier, f, gs', book, g, gmem, t, hbuyer, hcaller⟩ := six
  have all := List.all_eq_true.mp (carry_okC book) g gmem
  rw [Bool.and_eq_true] at all
  have ectx' := List.all_eq_true.mp all.1 (b, bs, allclasses, balls) ectx
  rw [Bool.and_eq_true] at ectx'
  have hforce := List.all_eq_true.mp ectx'.2 (mod, r, fc, fs, gc, gs) ballmem
  rw [Bool.or_eq_true] at hforce
  have hfg : f = ⟨fc, fs⟩ ∧ g.form = ⟨gc, gs⟩ := by
    rcases hforce with hfeq | hmiss
    · exact of_decide_eq_true hfeq
    · exfalso
      have hhit : ((b + bs * r) + (bs * mod) * w) % g.form.slope =
          g.form.constant % g.form.slope := by
        have heq : (b + bs * r) + (bs * mod) * w = b + bs * q := by rw [hq]; ring
        rw [heq, hcaller]
        unfold value
        exact Nat.add_mul_mod_self_left _ _ _
      exact avoids_at (of_decide_eq_true hmiss) w hhit
  have ht : t = t0 + T * w := by
    rw [hfg.2] at hcaller
    change b + bs * q = gc + gs * t at hcaller
    have key : gc + gs * t = gc + gs * (t0 + T * w) := by
      calc gc + gs * t = b + bs * q := hcaller.symm
      _ = (b + bs * r) + (bs * mod) * w := by rw [hq]; ring
      _ = gc + gs * (t0 + T * w) := by rw [h1, h2]; ring
    exact Nat.eq_of_mul_eq_mul_left hgs (Nat.add_left_cancel key)
  have hbuy : buyer = B0 + S * w := by
    rw [hfg.1, ht] at hbuyer
    change buyer = fc + fs * (t0 + T * w) at hbuyer
    calc buyer = fc + fs * (t0 + T * w) := hbuyer
    _ = B0 + S * w := by rw [h3, h4]; ring
  unfold Row314ChooseSix.Earlier at earlier
  rcases earlier with cheap | notsel
  · unfold Row314TwoFamilyIndependentFootprints.CheapSix at cheap
    rcases cheap with ticket | ⟨-, a, edge⟩ | siximages
    · unfold Row314TwoFamilyIndependentOne.SixDonor at ticket
      obtain ⟨-, rs, used, r', rmem, t', eq⟩ := ticket
      rw [hbuy] at eq
      obtain ⟨m', r'', mem2, hpin⟩ := used_pinC usedctx used rmem eq
      simp only [List.mem_singleton, Prod.mk.injEq] at mem2
      obtain ⟨rfl, rfl⟩ := mem2
      apply hoff
      rcases le_total r'' w with hle | hle
      · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp hpin.symm
        have hq2 : q = R + M * k := by
          have hw : w = r'' + m' * k := by omega
          rw [hq, hw, hR, hM]; ring
        rw [hq2]; exact Nat.add_mul_mod_self_left _ _ _
      · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp hpin
        have hR2 : R = q + M * k := by
          have hrw : r'' = w + m' * k := by omega
          rw [hR, hrw, hq, hM]; ring
        rw [hR2]; exact (Nat.add_mul_mod_self_left _ _ _).symm
    · unfold Row314CarrySix.Edge at edge
      obtain ⟨f2, gs2, book2, g2, gmem2, t2, -, eq⟩ := edge
      rw [hbuy] at eq
      exact not_carry_gateC buyctx book2 gmem2 eq
    · rw [hbuy] at siximages
      exact hsix _ siximages rfl
  · apply notsel
    have hidx : (buyer - 946) / 4608 = c + m * (z0 + zu * w) := by
      have hbuy2 : buyer = 946 + 4608 * (c + m * (z0 + zu * w)) := by
        rw [hbuy, h5, h6]; ring
      omega
    rw [hidx]
    exact hsel _


end CollatzConjecture.Row314CrossedH2Kept
