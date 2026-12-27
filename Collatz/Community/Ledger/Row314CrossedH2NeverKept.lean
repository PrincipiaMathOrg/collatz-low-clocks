import Collatz.Community.Ledger.Row314MiddleFootprints
import Collatz.Community.Ledger.Original54Crossed
import Collatz.Community.Ledger.Row314StratifiedFootprints
import Collatz.Community.Ledger.Row314JointCheapCatalog

namespace CollatzConjecture.Row314CrossedH2Kept
open ThreeHeightSixGateCertificates (Form Gate value Avoids)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 70000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 4096

/-- A gate either misses the progression `a + s*q` entirely, or pins `q`
to one of the listed classes `q ≡ r (mod m)`. -/
def gateOk (a s : ℕ) (classes : List (ℕ × ℕ)) (g : Gate) : Bool :=
  decide (Avoids a s g.form.slope (g.form.constant % g.form.slope)) ||
  classes.any (fun mr =>
    decide ((a + s * mr.2) % g.form.slope = g.form.constant % g.form.slope ∧
      0 < g.form.slope ∧ mr.1 ∣ g.form.slope / Nat.gcd g.form.slope s))

theorem gate_hit {a s q : ℕ} {classes : List (ℕ × ℕ)} {g : Gate}
    (ok : gateOk a s classes g = true)
    (hit : (a + s * q) % g.form.slope = g.form.constant % g.form.slope) :
    ∃ m r, (m, r) ∈ classes ∧ q % m = r % m := by
  unfold gateOk at ok
  rw [Bool.or_eq_true] at ok
  rcases ok with miss | pin
  · exfalso
    exact avoids_at (of_decide_eq_true miss) q hit
  · rw [List.any_eq_true] at pin
    obtain ⟨⟨m, r⟩, mem, hpin⟩ := pin
    refine ⟨m, r, mem, ?_⟩
    obtain ⟨sol, hslope, dvd⟩ := of_decide_eq_true hpin
    have h1 : a + s * q ≡ a + s * r [MOD g.form.slope] := by
      unfold Nat.ModEq
      rw [hit, sol]
    have h2 : s * q ≡ s * r [MOD g.form.slope] :=
      Nat.ModEq.add_left_cancel' a h1
    have h3 : q ≡ r [MOD g.form.slope / Nat.gcd g.form.slope s] :=
      Nat.ModEq.cancel_left_div_gcd hslope h2
    exact Nat.ModEq.of_dvd dvd h3

def lowCtx : List (ℕ × ℕ) := [(325931080833586, 633318697598976), (776254812793138, 1266637395197952), (299941636402, 309237645312), (882205272370, 927712935936), (26258243122, 38654705664), (26462211634, 77309411328), (2202218297650, 4947802324992), (10448939314, 19327352832), (3034084167730, 633318697598976)]
def footCtx : List (ℕ × ℕ × List (ℕ × ℕ)) := [(325931080833586, 633318697598976, []), (776254812793138, 1266637395197952, [(1594323, 1216219), (59049, 31160), (1594323, 1456281), (129140163, 90120798), (3486784401, 2088870399), (3486784401, 926608932), (3486784401, 1701449910)]), (299941636402, 309237645312, [(1594323, 1563198), (59049, 31207), (1594323, 1159859), (129140163, 95844701), (3486784401, 1554118805), (3486784401, 391857338), (3486784401, 1166698316)]), (882205272370, 927712935936, [(19683, 267)]), (26258243122, 38654705664, [(177147, 32980), (531441, 255082)]), (26462211634, 77309411328, [(177147, 3024), (531441, 114075)]), (2202218297650, 4947802324992, [(1594323, 1057771), (59049, 13547), (129140163, 75008028), (3486784401, 2555243175), (3486784401, 1392981708), (3486784401, 1005561219)]), (10448939314, 19327352832, [(1594323, 843138), (59049, 9931), (1594323, 767006), (129140163, 66484871), (3486784401, 799342010), (3486784401, 3123864944), (3486784401, 1574182988)]), (3034084167730, 633318697598976, [(177147, 43839)])]
def usedCtx : List (ℕ × ℕ) := [(325931080833586, 633318697598976), (776254812793138, 1266637395197952), (299941636402, 309237645312), (882205272370, 927712935936), (26258243122, 38654705664), (26462211634, 77309411328), (2202218297650, 4947802324992), (10448939314, 19327352832), (3034084167730, 633318697598976), (88049225103170482, 115422332637413376), (60909255384538546, 115422332637413376), (52714356103425970, 57711166318706688), (966573300209449906, 1385067991648960512), (22403777895237188530, 37396835774521933824), (9938165970396543922, 37396835774521933824), (18248573920290306994, 37396835774521933824), (27629170588594, 28179280429056), (14893023362482, 28179280429056), (10250124771250, 14089640214528), (250967755193266, 338151365148672), (4069434199505842, 9130086859014144), (1026071913167794, 9130086859014144), (3054980104059826, 9130086859014144), (383613517234, 28179280429056), (1311582768562, 7044820107264), (10144183012786, 21134460321792), (240545393074, 14089640214528), (9073145637298, 42268920643584), (299133745732018, 450868486864896), (103441481967538, 450868486864896), (3142516363813810, 5410421842378752), (107053786892133298, 146081389744226304), (58359990310724530, 146081389744226304), (42128724783588274, 146081389744226304), (931392093106, 1761205026816), (296219737522, 1761205026816), (423645577138, 880602513408), (10880595524530, 21134460321792), (130816483523506, 570630428688384), (511236769315762, 570630428688384), (257623245454258, 570630428688384), (42845773793403826, 173133498956120064)]
def edgeCtx : List (ℕ × ℕ × List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) := [(325931080833586, 633318697598976, []), (776254812793138, 1266637395197952, [(1594323, 1216219, 4710322, 3359232, 82411817266, 58773123072), (59049, 31160, 6018994, 3359232, 3900307762, 2176782336), (1594323, 1456281, 6111154, 3359232, 213841488178, 117546246144), (129140163, 90120798, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 2088870399, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 926608932, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1701449910, 783890866, 272097792, 92575943492914, 32134205039616)]), (299941636402, 309237645312, [(1594323, 1563198, 4710322, 3359232, 82411817266, 58773123072), (59049, 31207, 6018994, 3359232, 3900307762, 2176782336), (1594323, 1159859, 6111154, 3359232, 213841488178, 117546246144), (129140163, 95844701, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 1554118805, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 391857338, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1166698316, 783890866, 272097792, 92575943492914, 32134205039616)]), (882205272370, 927712935936, [(19683, 267, 6018994, 3359232, 3900307762, 2176782336)]), (26258243122, 38654705664, [(177147, 32980, 4226482, 3359232, 4108140082, 3265173504), (531441, 255082, 14529970, 10077696, 14123130418, 9795520512)]), (26462211634, 77309411328, [(177147, 3024, 4226482, 3359232, 4108140082, 3265173504), (531441, 114075, 14529970, 10077696, 14123130418, 9795520512)]), (2202218297650, 4947802324992, [(1594323, 1057771, 4710322, 3359232, 82411817266, 58773123072), (59049, 13547, 6018994, 3359232, 3900307762, 2176782336), (129140163, 75008028, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 2555243175, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 1392981708, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1005561219, 783890866, 272097792, 92575943492914, 32134205039616)]), (10448939314, 19327352832, [(1594323, 843138, 4710322, 3359232, 82411817266, 58773123072), (59049, 9931, 6018994, 3359232, 3900307762, 2176782336), (1594323, 767006, 6111154, 3359232, 213841488178, 117546246144), (129140163, 66484871, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 799342010, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 3123864944, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1574182988, 783890866, 272097792, 92575943492914, 32134205039616)]), (3034084167730, 633318697598976, [(177147, 43839, 15949234, 10077696, 10335100978, 6530347008)])]
def buyerCtx : List (ℕ × ℕ) := [(88049225103170482, 115422332637413376), (60909255384538546, 115422332637413376), (52714356103425970, 57711166318706688), (966573300209449906, 1385067991648960512), (22403777895237188530, 37396835774521933824), (9938165970396543922, 37396835774521933824), (18248573920290306994, 37396835774521933824), (27629170588594, 28179280429056), (14893023362482, 28179280429056), (10250124771250, 14089640214528), (250967755193266, 338151365148672), (4069434199505842, 9130086859014144), (1026071913167794, 9130086859014144), (3054980104059826, 9130086859014144), (383613517234, 28179280429056), (1311582768562, 7044820107264), (10144183012786, 21134460321792), (240545393074, 14089640214528), (9073145637298, 42268920643584), (299133745732018, 450868486864896), (103441481967538, 450868486864896), (3142516363813810, 5410421842378752), (107053786892133298, 146081389744226304), (58359990310724530, 146081389744226304), (42128724783588274, 146081389744226304), (931392093106, 1761205026816), (296219737522, 1761205026816), (423645577138, 880602513408), (10880595524530, 21134460321792), (130816483523506, 570630428688384), (511236769315762, 570630428688384), (257623245454258, 570630428688384), (42845773793403826, 173133498956120064)]

/-- Bundled miss certificates: every ExtraCheap gate misses every listed
crossed caller progression. -/
theorem known_ok {gs : List Gate} (h : Row314JointCheap.Known gs) :
    gs.all (fun g => lowCtx.all (fun p => gateOk p.1 p.2 [] g)) = true := by
  cases h <;> decide +kernel

theorem path_ok {rs : List Row314FootInterior.Receipt} (h : Row314JointInterior.PathData rs) :
    rs.all (fun r => lowCtx.all (fun p => gateOk p.1 p.2 [] r.gate)) = true := by
  cases h <;> decide +kernel

/-- Every Foot gate misses each listed caller or pins `q` to a listed ball. -/
theorem companion_ok {gs : List Gate} (h : Row314FootRank.CompanionBook gs) :
    gs.all (fun g => footCtx.all (fun p => gateOk p.1 p.2.1 p.2.2 g)) = true := by
  cases h <;> decide +kernel

/-- Every Used ticket gate misses each listed caller (FiveDonor) and each
listed buyer progression (CheapSix ticket clause). -/
theorem used_ok {rs : List Row314FootOne.Ticket} (h : Row314TwoFamilyIndependentOne.Used rs) :
    rs.all (fun r => usedCtx.all (fun p => gateOk p.1 p.2 [] r.gate)) = true := by
  cases h <;> decide +kernel

/-- CarrySix certificate: a gate meeting a listed caller pins `q` to a ball
and forces the buyer form `f` to be that ball's buyer form; and every
CarrySix gate misses every listed buyer progression. -/
theorem carry_ok {f : Form} {gs : List Gate} (h : Row314CarrySix.Book f gs) :
    gs.all (fun g =>
      (edgeCtx.all (fun p =>
        gateOk p.1 p.2.1 (p.2.2.map (fun x => (x.1, x.2.1))) g &&
        p.2.2.all (fun x =>
          decide (f = ⟨x.2.2.1, x.2.2.2.1⟩ ∧ g.form = ⟨x.2.2.2.2.1, x.2.2.2.2.2⟩) ||
          decide (Avoids (p.1 + p.2.1 * x.2.1) (p.2.1 * x.1)
            g.form.slope (g.form.constant % g.form.slope))))) &&
      buyerCtx.all (fun p => gateOk p.1 p.2 [] g)) = true := by
  cases h <;> decide +kernel


theorem not_low {a s q : ℕ} (ctx : (a, s) ∈ lowCtx) :
    ¬ Row314LocalizedFootprints.LowDonors (a + s * q) := by
  intro hit
  have h := Row314LocalizedFootprints.lowDonors_subset hit
  unfold Row314StratifiedFootprints.LowDonors at h
  rcases h with cheap | interior
  · unfold Row314JointCheap.ExtraCheap at cheap
    obtain ⟨gs, known, g, mem, hit⟩ := cheap
    have all := List.all_eq_true.mp (known_ok known) g mem
    have ok := List.all_eq_true.mp all (a, s) ctx
    obtain ⟨m, r, mem2, -⟩ := gate_hit ok hit
    cases mem2
  · unfold Row314JointInterior.Donors at interior
    obtain ⟨rs, path, r, mem, hit⟩ := interior
    have all := List.all_eq_true.mp (path_ok path) r mem
    have ok := List.all_eq_true.mp all (a, s) ctx
    obtain ⟨m, r', mem2, -⟩ := gate_hit ok hit
    cases mem2

theorem foot_pin {a s q : ℕ} {classes : List (ℕ × ℕ)}
    (ctx : (a, s, classes) ∈ footCtx)
    (hit : Row314FootRank.Foot (a + s * q)) :
    ∃ m r, (m, r) ∈ classes ∧ q % m = r % m := by
  unfold Row314FootRank.Foot at hit
  obtain ⟨gs, book, g, mem, hit⟩ := hit
  have all := List.all_eq_true.mp (companion_ok book) g mem
  have ok := List.all_eq_true.mp all (a, s, classes) ctx
  exact gate_hit ok hit

theorem not_used {a s q : ℕ} (ctx : (a, s) ∈ usedCtx)
    {rs : List Row314FootOne.Ticket} (used : Row314TwoFamilyIndependentOne.Used rs)
    {r : Row314FootOne.Ticket} (mem : r ∈ rs) {t : ℕ}
    (eq : a + s * q = value r.gate.form t) : False := by
  have all := List.all_eq_true.mp (used_ok used) r mem
  have ok := List.all_eq_true.mp all (a, s) ctx
  have hit : (a + s * q) % r.gate.form.slope = r.gate.form.constant % r.gate.form.slope := by
    rw [eq]; unfold value; exact Nat.add_mul_mod_self_left _ _ _
  obtain ⟨m, r', mem2, -⟩ := gate_hit ok hit
  cases mem2

theorem not_carry_gate {a s q : ℕ} (ctx : (a, s) ∈ buyerCtx)
    {f : Form} {gs : List Gate} (book : Row314CarrySix.Book f gs)
    {g : Gate} (mem : g ∈ gs) {t : ℕ}
    (eq : a + s * q = value g.form t) : False := by
  have all := List.all_eq_true.mp (carry_ok book) g mem
  rw [Bool.and_eq_true] at all
  have ok := List.all_eq_true.mp all.2 (a, s) ctx
  have hit : (a + s * q) % g.form.slope = g.form.constant % g.form.slope := by
    rw [eq]; unfold value; exact Nat.add_mul_mod_self_left _ _ _
  obtain ⟨m, r, mem2, -⟩ := gate_hit ok hit
  cases mem2


theorem six_false {b bs mod r fc fs gc gs t0 T B0 S c m z0 zu w q : ℕ}
    {balls : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hq : q = r + mod * w)
    (ectx : (b, bs, balls) ∈ edgeCtx)
    (ballmem : (mod, r, fc, fs, gc, gs) ∈ balls)
    (buyctx : (B0, S) ∈ buyerCtx) (usedctx : (B0, S) ∈ usedCtx)
    (h1 : b + bs * r = gc + gs * t0) (h2 : bs * mod = gs * T)
    (h3 : B0 = fc + fs * t0) (h4 : S = fs * T)
    (h5 : B0 = 946 + 4608 * (c + m * z0)) (h6 : S = 4608 * (m * zu))
    (hgs : 0 < gs) (hsix : ∀ x, Row314TwoFamilyLower.SixImages x → x ≠ B0 + S * w) (hsel : ∀ z, Row314SixWithoutFive.Selected (c + m * z))
    (six : Row314MiddleFootprints.SixDonor (b + bs * q)) : False := by
  unfold Row314MiddleFootprints.SixDonor Row314CarrySix.Edge at six
  obtain ⟨buyer, earlier, f, gs', book, g, gmem, t, hbuyer, hcaller⟩ := six
  have all := List.all_eq_true.mp (carry_ok book) g gmem
  rw [Bool.and_eq_true] at all
  have ectx' := List.all_eq_true.mp all.1 (b, bs, balls) ectx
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
      exact not_used usedctx used rmem eq
    · unfold Row314CarrySix.Edge at edge
      obtain ⟨f2, gs2, book2, g2, gmem2, t2, -, eq⟩ := edge
      rw [hbuy] at eq
      exact not_carry_gate buyctx book2 gmem2 eq
    · rw [hbuy] at siximages
      exact hsix _ siximages rfl
  · apply notsel
    have hidx : (buyer - 946) / 4608 = c + m * (z0 + zu * w) := by
      have hbuy2 : buyer = 946 + 4608 * (c + m * (z0 + zu * w)) := by
        rw [hbuy, h5, h6]; ring
      omega
    rw [hidx]
    exact hsel _


/-- Crossed caller cell 13 is never Kept at the Middle rank. -/
theorem not_kept_13 (q : ℕ) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨13, by decide⟩ q) := by
  have hB : Original54Crossed.B ⟨13, by decide⟩ q = 325931080833586 + 633318697598976 * q := rfl
  rw [hB]
  intro kept
  have hpar : 325931080833586 + 633318697598976 * q = Row314TariffBottom.parent (1131705141783 + 2199023255552 * q) := by
    unfold Row314TariffBottom.parent; omega
  rw [hpar] at kept
  have reason := Row314MiddleFootprints.kept_reason (h := 1131705141783 + 2199023255552 * q)
    (by omega) (by omega) kept
  rw [← hpar] at reason
  rcases reason with floor | ⟨middle, comp⟩
  · unfold Row314StratifiedPrice.Floor Row314StratifiedPrice.Image at floor
    rcases floor with low | ⟨t, eq, -⟩ | ⟨t, eq, -⟩
    · exact not_low (by decide) low
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
  · unfold Row314StratifiedPrice.Middle Row314StratifiedPrice.Image at middle
    rcases middle with foot | ⟨t, eq, -⟩
    · obtain ⟨m, r, mem, hqr⟩ := foot_pin (a := 325931080833586) (s := 633318697598976)
        (classes := []) (by decide) foot
      cases mem
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega

/-- Crossed caller cell 14 is never Kept at the Middle rank. -/
theorem not_kept_14 (q : ℕ) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨14, by decide⟩ q) := by
  have hB : Original54Crossed.B ⟨14, by decide⟩ q = 776254812793138 + 1266637395197952 * q := rfl
  rw [hB]
  intro kept
  have hpar : 776254812793138 + 1266637395197952 * q = Row314TariffBottom.parent (2695329211087 + 4398046511104 * q) := by
    unfold Row314TariffBottom.parent; omega
  rw [hpar] at kept
  have reason := Row314MiddleFootprints.kept_reason (h := 2695329211087 + 4398046511104 * q)
    (by omega) (by omega) kept
  rw [← hpar] at reason
  rcases reason with floor | ⟨middle, comp⟩
  · unfold Row314StratifiedPrice.Floor Row314StratifiedPrice.Image at floor
    rcases floor with low | ⟨t, eq, -⟩ | ⟨t, eq, -⟩
    · exact not_low (by decide) low
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
  · unfold Row314StratifiedPrice.Middle Row314StratifiedPrice.Image at middle
    rcases middle with foot | ⟨t, eq, -⟩
    · obtain ⟨m, r, mem, hqr⟩ := foot_pin (a := 776254812793138) (s := 1266637395197952)
        (classes := [(1594323, 1216219), (59049, 31160), (1594323, 1456281), (129140163, 90120798), (3486784401, 2088870399), (3486784401, 926608932), (3486784401, 1701449910)]) (by decide) foot
      simp only [List.mem_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
      rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases comp with six | five | images | legacy
        · exact six_false (b := 776254812793138) (bs := 1266637395197952) (mod := 1594323) (r := 1216219)
            (fc := 4710322) (fs := 3359232) (gc := 82411817266) (gs := 58773123072)
            (t0 := 26211117630) (T := 34359738368) (B0 := 88049225103170482) (S := 115422332637413376)
            (c := 293) (m := 729) (z0 := 26211117631) (zu := 34359738368)
            (w := q / 1594323) (balls := [(1594323, 1216219, 4710322, 3359232, 82411817266, 58773123072), (59049, 31160, 6018994, 3359232, 3900307762, 2176782336), (1594323, 1456281, 6111154, 3359232, 213841488178, 117546246144), (129140163, 90120798, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 2088870399, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 926608932, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1701449910, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of7
              (Row314SixWithoutFive.Part7.ray729_293 z)) six
        · unfold Row314MiddleOwnOne.FiveDonor at five
          obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
          exact not_used (by decide) used rmem eq
        · have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 776254812793138 + 1266637395197952 * q := by
            intro x hx; cases hx <;> omega
          exact gen _ images rfl
        · unfold Row314MiddleLegacy.Legacy at legacy
          obtain ⟨t, eq, -⟩ := legacy
          simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
      · rcases comp with six | five | images | legacy
        · exact six_false (b := 776254812793138) (bs := 1266637395197952) (mod := 59049) (r := 31160)
            (fc := 6018994) (fs := 3359232) (gc := 3900307762) (gs := 2176782336)
            (t0 := 18131899011) (T := 34359738368) (B0 := 60909255384538546) (S := 115422332637413376)
            (c := 577) (m := 729) (z0 := 18131899012) (zu := 34359738368)
            (w := q / 59049) (balls := [(1594323, 1216219, 4710322, 3359232, 82411817266, 58773123072), (59049, 31160, 6018994, 3359232, 3900307762, 2176782336), (1594323, 1456281, 6111154, 3359232, 213841488178, 117546246144), (129140163, 90120798, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 2088870399, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 926608932, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1701449910, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of10
              (Row314SixWithoutFive.Part10.ray729_577 z)) six
        · unfold Row314MiddleOwnOne.FiveDonor at five
          obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
          exact not_used (by decide) used rmem eq
        · have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 776254812793138 + 1266637395197952 * q := by
            intro x hx; cases hx <;> omega
          exact gen _ images rfl
        · unfold Row314MiddleLegacy.Legacy at legacy
          obtain ⟨t, eq, -⟩ := legacy
          simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
      · rcases comp with six | five | images | legacy
        · exact six_false (b := 776254812793138) (bs := 1266637395197952) (mod := 1594323) (r := 1456281)
            (fc := 6111154) (fs := 3359232) (gc := 213841488178) (gs := 117546246144)
            (t0 := 15692383288) (T := 17179869184) (B0 := 52714356103425970) (S := 57711166318706688)
            (c := 597) (m := 729) (z0 := 15692383289) (zu := 17179869184)
            (w := q / 1594323) (balls := [(1594323, 1216219, 4710322, 3359232, 82411817266, 58773123072), (59049, 31160, 6018994, 3359232, 3900307762, 2176782336), (1594323, 1456281, 6111154, 3359232, 213841488178, 117546246144), (129140163, 90120798, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 2088870399, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 926608932, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1701449910, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of11
              (Row314SixWithoutFive.Part11.ray729_597 z)) six
        · unfold Row314MiddleOwnOne.FiveDonor at five
          obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
          exact not_used (by decide) used rmem eq
        · have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 776254812793138 + 1266637395197952 * q := by
            intro x hx; cases hx <;> omega
          exact gen _ images rfl
        · unfold Row314MiddleLegacy.Legacy at legacy
          obtain ⟨t, eq, -⟩ := legacy
          simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
      · rcases comp with six | five | images | legacy
        · exact six_false (b := 776254812793138) (bs := 1266637395197952) (mod := 129140163) (r := 90120798)
            (fc := 19561906) (fs := 10077696) (gc := 2310221974834) (gs := 1190155742208)
            (t0 := 95912131125) (T := 137438953472) (B0 := 966573300209449906) (S := 1385067991648960512)
            (c := 2058) (m := 2187) (z0 := 95912131126) (zu := 137438953472)
            (w := q / 129140163) (balls := [(1594323, 1216219, 4710322, 3359232, 82411817266, 58773123072), (59049, 31160, 6018994, 3359232, 3900307762, 2176782336), (1594323, 1456281, 6111154, 3359232, 213841488178, 117546246144), (129140163, 90120798, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 2088870399, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 926608932, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1701449910, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of18
              (Row314SixWithoutFive.Part18.ray2187_2058 z)) six
        · unfold Row314MiddleOwnOne.FiveDonor at five
          obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
          exact not_used (by decide) used rmem eq
        · have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 776254812793138 + 1266637395197952 * q := by
            intro x hx; cases hx <;> omega
          exact gen _ images rfl
        · unfold Row314MiddleLegacy.Legacy at legacy
          obtain ⟨t, eq, -⟩ := legacy
          simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
      · rcases comp with six | five | images | legacy
        · exact six_false (b := 776254812793138) (bs := 1266637395197952) (mod := 3486784401) (r := 2088870399)
            (fc := 572259250) (fs := 272097792) (gc := 67582672906546) (gs := 32134205039616)
            (t0 := 82337227840) (T := 137438953472) (B0 := 22403777895237188530) (S := 37396835774521933824)
            (c := 6090) (m := 59049) (z0 := 82337227842) (zu := 137438953472)
            (w := q / 3486784401) (balls := [(1594323, 1216219, 4710322, 3359232, 82411817266, 58773123072), (59049, 31160, 6018994, 3359232, 3900307762, 2176782336), (1594323, 1456281, 6111154, 3359232, 213841488178, 117546246144), (129140163, 90120798, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 2088870399, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 926608932, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1701449910, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of31
              (Row314SixWithoutFive.Part31.ray59049_6090 z)) six
        · unfold Row314MiddleOwnOne.FiveDonor at five
          obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
          exact not_used (by decide) used rmem eq
        · have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 776254812793138 + 1266637395197952 * q := by
            intro x hx; cases hx <;> omega
          exact gen _ images rfl
        · unfold Row314MiddleLegacy.Legacy at legacy
          obtain ⟨t, eq, -⟩ := legacy
          simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
      · rcases comp with six | five | images | legacy
        · exact six_false (b := 776254812793138) (bs := 1266637395197952) (mod := 3486784401) (r := 926608932)
            (fc := 662958514) (fs := 272097792) (gc := 78294074586418) (gs := 32134205039616)
            (t0 := 36524243349) (T := 137438953472) (B0 := 9938165970396543922) (S := 37396835774521933824)
            (c := 25773) (m := 59049) (z0 := 36524243351) (zu := 137438953472)
            (w := q / 3486784401) (balls := [(1594323, 1216219, 4710322, 3359232, 82411817266, 58773123072), (59049, 31160, 6018994, 3359232, 3900307762, 2176782336), (1594323, 1456281, 6111154, 3359232, 213841488178, 117546246144), (129140163, 90120798, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 2088870399, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 926608932, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1701449910, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of33
              (Row314SixWithoutFive.Part33.ray59049_25773 z)) six
        · unfold Row314MiddleOwnOne.FiveDonor at five
          obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
          exact not_used (by decide) used rmem eq
        · have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 776254812793138 + 1266637395197952 * q := by
            intro x hx; cases hx <;> omega
          exact gen _ images rfl
        · unfold Row314MiddleLegacy.Legacy at legacy
          obtain ⟨t, eq, -⟩ := legacy
          simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
      · rcases comp with six | five | images | legacy
        · exact six_false (b := 776254812793138) (bs := 1266637395197952) (mod := 3486784401) (r := 1701449910)
            (fc := 783890866) (fs := 272097792) (gc := 92575943492914) (gs := 32134205039616)
            (t0 := 67066233009) (T := 137438953472) (B0 := 18248573920290306994) (S := 37396835774521933824)
            (c := 52017) (m := 59049) (z0 := 67066233011) (zu := 137438953472)
            (w := q / 3486784401) (balls := [(1594323, 1216219, 4710322, 3359232, 82411817266, 58773123072), (59049, 31160, 6018994, 3359232, 3900307762, 2176782336), (1594323, 1456281, 6111154, 3359232, 213841488178, 117546246144), (129140163, 90120798, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 2088870399, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 926608932, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1701449910, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of34
              (Row314SixWithoutFive.Part34.ray59049_52017 z)) six
        · unfold Row314MiddleOwnOne.FiveDonor at five
          obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
          exact not_used (by decide) used rmem eq
        · have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 776254812793138 + 1266637395197952 * q := by
            intro x hx; cases hx <;> omega
          exact gen _ images rfl
        · unfold Row314MiddleLegacy.Legacy at legacy
          obtain ⟨t, eq, -⟩ := legacy
          simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega

/-- Crossed caller cell 16 is never Kept at the Middle rank. -/
theorem not_kept_16 (q : ℕ) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨16, by decide⟩ q) := by
  have hB : Original54Crossed.B ⟨16, by decide⟩ q = 299941636402 + 309237645312 * q := rfl
  rw [hB]
  intro kept
  have hpar : 299941636402 + 309237645312 * q = Row314TariffBottom.parent (1041464015 + 1073741824 * q) := by
    unfold Row314TariffBottom.parent; omega
  rw [hpar] at kept
  have reason := Row314MiddleFootprints.kept_reason (h := 1041464015 + 1073741824 * q)
    (by omega) (by omega) kept
  rw [← hpar] at reason
  rcases reason with floor | ⟨middle, comp⟩
  · unfold Row314StratifiedPrice.Floor Row314StratifiedPrice.Image at floor
    rcases floor with low | ⟨t, eq, -⟩ | ⟨t, eq, -⟩
    · exact not_low (by decide) low
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
  · unfold Row314StratifiedPrice.Middle Row314StratifiedPrice.Image at middle
    rcases middle with foot | ⟨t, eq, -⟩
    · obtain ⟨m, r, mem, hqr⟩ := foot_pin (a := 299941636402) (s := 309237645312)
        (classes := [(1594323, 1563198), (59049, 31207), (1594323, 1159859), (129140163, 95844701), (3486784401, 1554118805), (3486784401, 391857338), (3486784401, 1166698316)]) (by decide) foot
      simp only [List.mem_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
      rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases comp with six | five | images | legacy
        · exact six_false (b := 299941636402) (bs := 309237645312) (mod := 1594323) (r := 1563198)
            (fc := 4710322) (fs := 3359232) (gc := 82411817266) (gs := 58773123072)
            (t0 := 8224846) (T := 8388608) (B0 := 27629170588594) (S := 28179280429056)
            (c := 293) (m := 729) (z0 := 8224847) (zu := 8388608)
            (w := q / 1594323) (balls := [(1594323, 1563198, 4710322, 3359232, 82411817266, 58773123072), (59049, 31207, 6018994, 3359232, 3900307762, 2176782336), (1594323, 1159859, 6111154, 3359232, 213841488178, 117546246144), (129140163, 95844701, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 1554118805, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 391857338, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1166698316, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of7
              (Row314SixWithoutFive.Part7.ray729_293 z)) six
        · unfold Row314MiddleOwnOne.FiveDonor at five
          obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
          exact not_used (by decide) used rmem eq
        · have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 299941636402 + 309237645312 * q := by
            intro x hx; cases hx <;> omega
          exact gen _ images rfl
        · unfold Row314MiddleLegacy.Legacy at legacy
          obtain ⟨t, eq, -⟩ := legacy
          simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
      · rcases comp with six | five | images | legacy
        · exact six_false (b := 299941636402) (bs := 309237645312) (mod := 59049) (r := 31207)
            (fc := 6018994) (fs := 3359232) (gc := 3900307762) (gs := 2176782336)
            (t0 := 4433459) (T := 8388608) (B0 := 14893023362482) (S := 28179280429056)
            (c := 577) (m := 729) (z0 := 4433460) (zu := 8388608)
            (w := q / 59049) (balls := [(1594323, 1563198, 4710322, 3359232, 82411817266, 58773123072), (59049, 31207, 6018994, 3359232, 3900307762, 2176782336), (1594323, 1159859, 6111154, 3359232, 213841488178, 117546246144), (129140163, 95844701, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 1554118805, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 391857338, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1166698316, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of10
              (Row314SixWithoutFive.Part10.ray729_577 z)) six
        · unfold Row314MiddleOwnOne.FiveDonor at five
          obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
          exact not_used (by decide) used rmem eq
        · have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 299941636402 + 309237645312 * q := by
            intro x hx; cases hx <;> omega
          exact gen _ images rfl
        · unfold Row314MiddleLegacy.Legacy at legacy
          obtain ⟨t, eq, -⟩ := legacy
          simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
      · rcases comp with six | five | images | legacy
        · exact six_false (b := 299941636402) (bs := 309237645312) (mod := 1594323) (r := 1159859)
            (fc := 6111154) (fs := 3359232) (gc := 213841488178) (gs := 117546246144)
            (t0 := 3051328) (T := 4194304) (B0 := 10250124771250) (S := 14089640214528)
            (c := 597) (m := 729) (z0 := 3051329) (zu := 4194304)
            (w := q / 1594323) (balls := [(1594323, 1563198, 4710322, 3359232, 82411817266, 58773123072), (59049, 31207, 6018994, 3359232, 3900307762, 2176782336), (1594323, 1159859, 6111154, 3359232, 213841488178, 117546246144), (129140163, 95844701, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 1554118805, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 391857338, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1166698316, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of11
              (Row314SixWithoutFive.Part11.ray729_597 z)) six
        · unfold Row314MiddleOwnOne.FiveDonor at five
          obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
          exact not_used (by decide) used rmem eq
        · have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 299941636402 + 309237645312 * q := by
            intro x hx; cases hx <;> omega
          exact gen _ images rfl
        · unfold Row314MiddleLegacy.Legacy at legacy
          obtain ⟨t, eq, -⟩ := legacy
          simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
      · rcases comp with six | five | images | legacy
        · exact six_false (b := 299941636402) (bs := 309237645312) (mod := 129140163) (r := 95844701)
            (fc := 19561906) (fs := 10077696) (gc := 2310221974834) (gs := 1190155742208)
            (t0 := 24903285) (T := 33554432) (B0 := 250967755193266) (S := 338151365148672)
            (c := 2058) (m := 2187) (z0 := 24903286) (zu := 33554432)
            (w := q / 129140163) (balls := [(1594323, 1563198, 4710322, 3359232, 82411817266, 58773123072), (59049, 31207, 6018994, 3359232, 3900307762, 2176782336), (1594323, 1159859, 6111154, 3359232, 213841488178, 117546246144), (129140163, 95844701, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 1554118805, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 391857338, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1166698316, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of18
              (Row314SixWithoutFive.Part18.ray2187_2058 z)) six
        · unfold Row314MiddleOwnOne.FiveDonor at five
          obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
          exact not_used (by decide) used rmem eq
        · have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 299941636402 + 309237645312 * q := by
            intro x hx; cases hx <;> omega
          exact gen _ images rfl
        · unfold Row314MiddleLegacy.Legacy at legacy
          obtain ⟨t, eq, -⟩ := legacy
          simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
      · rcases comp with six | five | images | legacy
        · exact six_false (b := 299941636402) (bs := 309237645312) (mod := 3486784401) (r := 1554118805)
            (fc := 572259250) (fs := 272097792) (gc := 67582672906546) (gs := 32134205039616)
            (t0 := 14955776) (T := 33554432) (B0 := 4069434199505842) (S := 9130086859014144)
            (c := 6090) (m := 59049) (z0 := 14955778) (zu := 33554432)
            (w := q / 3486784401) (balls := [(1594323, 1563198, 4710322, 3359232, 82411817266, 58773123072), (59049, 31207, 6018994, 3359232, 3900307762, 2176782336), (1594323, 1159859, 6111154, 3359232, 213841488178, 117546246144), (129140163, 95844701, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 1554118805, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 391857338, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1166698316, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of31
              (Row314SixWithoutFive.Part31.ray59049_6090 z)) six
        · unfold Row314MiddleOwnOne.FiveDonor at five
          obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
          exact not_used (by decide) used rmem eq
        · have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 299941636402 + 309237645312 * q := by
            intro x hx; cases hx <;> omega
          exact gen _ images rfl
        · unfold Row314MiddleLegacy.Legacy at legacy
          obtain ⟨t, eq, -⟩ := legacy
          simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
      · rcases comp with six | five | images | legacy
        · exact six_false (b := 299941636402) (bs := 309237645312) (mod := 3486784401) (r := 391857338)
            (fc := 662958514) (fs := 272097792) (gc := 78294074586418) (gs := 32134205039616)
            (t0 := 3770965) (T := 33554432) (B0 := 1026071913167794) (S := 9130086859014144)
            (c := 25773) (m := 59049) (z0 := 3770967) (zu := 33554432)
            (w := q / 3486784401) (balls := [(1594323, 1563198, 4710322, 3359232, 82411817266, 58773123072), (59049, 31207, 6018994, 3359232, 3900307762, 2176782336), (1594323, 1159859, 6111154, 3359232, 213841488178, 117546246144), (129140163, 95844701, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 1554118805, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 391857338, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1166698316, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of33
              (Row314SixWithoutFive.Part33.ray59049_25773 z)) six
        · unfold Row314MiddleOwnOne.FiveDonor at five
          obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
          exact not_used (by decide) used rmem eq
        · have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 299941636402 + 309237645312 * q := by
            intro x hx; cases hx <;> omega
          exact gen _ images rfl
        · unfold Row314MiddleLegacy.Legacy at legacy
          obtain ⟨t, eq, -⟩ := legacy
          simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
      · rcases comp with six | five | images | legacy
        · exact six_false (b := 299941636402) (bs := 309237645312) (mod := 3486784401) (r := 1166698316)
            (fc := 783890866) (fs := 272097792) (gc := 92575943492914) (gs := 32134205039616)
            (t0 := 11227505) (T := 33554432) (B0 := 3054980104059826) (S := 9130086859014144)
            (c := 52017) (m := 59049) (z0 := 11227507) (zu := 33554432)
            (w := q / 3486784401) (balls := [(1594323, 1563198, 4710322, 3359232, 82411817266, 58773123072), (59049, 31207, 6018994, 3359232, 3900307762, 2176782336), (1594323, 1159859, 6111154, 3359232, 213841488178, 117546246144), (129140163, 95844701, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 1554118805, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 391857338, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1166698316, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of34
              (Row314SixWithoutFive.Part34.ray59049_52017 z)) six
        · unfold Row314MiddleOwnOne.FiveDonor at five
          obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
          exact not_used (by decide) used rmem eq
        · have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 299941636402 + 309237645312 * q := by
            intro x hx; cases hx <;> omega
          exact gen _ images rfl
        · unfold Row314MiddleLegacy.Legacy at legacy
          obtain ⟨t, eq, -⟩ := legacy
          simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega

/-- Crossed caller cell 17 is never Kept at the Middle rank. -/
theorem not_kept_17 (q : ℕ) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨17, by decide⟩ q) := by
  have hB : Original54Crossed.B ⟨17, by decide⟩ q = 882205272370 + 927712935936 * q := rfl
  rw [hB]
  intro kept
  have hpar : 882205272370 + 927712935936 * q = Row314TariffBottom.parent (3063212751 + 3221225472 * q) := by
    unfold Row314TariffBottom.parent; omega
  rw [hpar] at kept
  have reason := Row314MiddleFootprints.kept_reason (h := 3063212751 + 3221225472 * q)
    (by omega) (by omega) kept
  rw [← hpar] at reason
  rcases reason with floor | ⟨middle, comp⟩
  · unfold Row314StratifiedPrice.Floor Row314StratifiedPrice.Image at floor
    rcases floor with low | ⟨t, eq, -⟩ | ⟨t, eq, -⟩
    · exact not_low (by decide) low
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
  · unfold Row314StratifiedPrice.Middle Row314StratifiedPrice.Image at middle
    rcases middle with foot | ⟨t, eq, -⟩
    · obtain ⟨m, r, mem, hqr⟩ := foot_pin (a := 882205272370) (s := 927712935936)
        (classes := [(19683, 267)]) (by decide) foot
      simp only [List.mem_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
      rcases mem with ⟨rfl, rfl⟩
      · rcases comp with six | five | images | legacy
        · exact six_false (b := 882205272370) (bs := 927712935936) (mod := 19683) (r := 267)
            (fc := 6018994) (fs := 3359232) (gc := 3900307762) (gs := 2176782336)
            (t0 := 114195) (T := 8388608) (B0 := 383613517234) (S := 28179280429056)
            (c := 577) (m := 729) (z0 := 114196) (zu := 8388608)
            (w := q / 19683) (balls := [(19683, 267, 6018994, 3359232, 3900307762, 2176782336)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of10
              (Row314SixWithoutFive.Part10.ray729_577 z)) six
        · unfold Row314MiddleOwnOne.FiveDonor at five
          obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
          exact not_used (by decide) used rmem eq
        · have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 882205272370 + 927712935936 * q := by
            intro x hx; cases hx <;> omega
          exact gen _ images rfl
        · unfold Row314MiddleLegacy.Legacy at legacy
          obtain ⟨t, eq, -⟩ := legacy
          simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega

/-- Crossed caller cell 21 is never Kept at the Middle rank. -/
theorem not_kept_21 (q : ℕ) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨21, by decide⟩ q) := by
  have hB : Original54Crossed.B ⟨21, by decide⟩ q = 26258243122 + 38654705664 * q := rfl
  rw [hB]
  intro kept
  have hpar : 26258243122 + 38654705664 * q = Row314TariffBottom.parent (91174455 + 134217728 * q) := by
    unfold Row314TariffBottom.parent; omega
  rw [hpar] at kept
  have reason := Row314MiddleFootprints.kept_reason (h := 91174455 + 134217728 * q)
    (by omega) (by omega) kept
  rw [← hpar] at reason
  rcases reason with floor | ⟨middle, comp⟩
  · unfold Row314StratifiedPrice.Floor Row314StratifiedPrice.Image at floor
    rcases floor with low | ⟨t, eq, -⟩ | ⟨t, eq, -⟩
    · exact not_low (by decide) low
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
  · unfold Row314StratifiedPrice.Middle Row314StratifiedPrice.Image at middle
    rcases middle with foot | ⟨t, eq, -⟩
    · obtain ⟨m, r, mem, hqr⟩ := foot_pin (a := 26258243122) (s := 38654705664)
        (classes := [(177147, 32980), (531441, 255082)]) (by decide) foot
      simp only [List.mem_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
      rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases comp with six | five | images | legacy
        · exact six_false (b := 26258243122) (bs := 38654705664) (mod := 177147) (r := 32980)
            (fc := 4226482) (fs := 3359232) (gc := 4108140082) (gs := 3265173504)
            (t0 := 390440) (T := 2097152) (B0 := 1311582768562) (S := 7044820107264)
            (c := 188) (m := 729) (z0 := 390441) (zu := 2097152)
            (w := q / 177147) (balls := [(177147, 32980, 4226482, 3359232, 4108140082, 3265173504), (531441, 255082, 14529970, 10077696, 14123130418, 9795520512)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of5
              (Row314SixWithoutFive.Part5.ray729_188 z)) six
        · unfold Row314MiddleOwnOne.FiveDonor at five
          obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
          exact not_used (by decide) used rmem eq
        · have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 26258243122 + 38654705664 * q := by
            intro x hx; cases hx <;> omega
          exact gen _ images rfl
        · unfold Row314MiddleLegacy.Legacy at legacy
          obtain ⟨t, eq, -⟩ := legacy
          simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
      · rcases comp with six | five | images | legacy
        · exact six_false (b := 26258243122) (bs := 38654705664) (mod := 531441) (r := 255082)
            (fc := 14529970) (fs := 10077696) (gc := 14123130418) (gs := 9795520512)
            (t0 := 1006596) (T := 2097152) (B0 := 10144183012786) (S := 21134460321792)
            (c := 966) (m := 2187) (z0 := 1006597) (zu := 2097152)
            (w := q / 531441) (balls := [(177147, 32980, 4226482, 3359232, 4108140082, 3265173504), (531441, 255082, 14529970, 10077696, 14123130418, 9795520512)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of15
              (Row314SixWithoutFive.Part15.ray2187_966 z)) six
        · unfold Row314MiddleOwnOne.FiveDonor at five
          obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
          exact not_used (by decide) used rmem eq
        · have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 26258243122 + 38654705664 * q := by
            intro x hx; cases hx <;> omega
          exact gen _ images rfl
        · unfold Row314MiddleLegacy.Legacy at legacy
          obtain ⟨t, eq, -⟩ := legacy
          simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega

/-- Crossed caller cell 23 is never Kept at the Middle rank. -/
theorem not_kept_23 (q : ℕ) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨23, by decide⟩ q) := by
  have hB : Original54Crossed.B ⟨23, by decide⟩ q = 26462211634 + 77309411328 * q := rfl
  rw [hB]
  intro kept
  have hpar : 26462211634 + 77309411328 * q = Row314TariffBottom.parent (91882679 + 268435456 * q) := by
    unfold Row314TariffBottom.parent; omega
  rw [hpar] at kept
  have reason := Row314MiddleFootprints.kept_reason (h := 91882679 + 268435456 * q)
    (by omega) (by omega) kept
  rw [← hpar] at reason
  rcases reason with floor | ⟨middle, comp⟩
  · unfold Row314StratifiedPrice.Floor Row314StratifiedPrice.Image at floor
    rcases floor with low | ⟨t, eq, -⟩ | ⟨t, eq, -⟩
    · exact not_low (by decide) low
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
  · unfold Row314StratifiedPrice.Middle Row314StratifiedPrice.Image at middle
    rcases middle with foot | ⟨t, eq, -⟩
    · obtain ⟨m, r, mem, hqr⟩ := foot_pin (a := 26462211634) (s := 77309411328)
        (classes := [(177147, 3024), (531441, 114075)]) (by decide) foot
      simp only [List.mem_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
      rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases comp with six | five | images | legacy
        · exact six_false (b := 26462211634) (bs := 77309411328) (mod := 177147) (r := 3024)
            (fc := 4226482) (fs := 3359232) (gc := 4108140082) (gs := 3265173504)
            (t0 := 71606) (T := 4194304) (B0 := 240545393074) (S := 14089640214528)
            (c := 188) (m := 729) (z0 := 71607) (zu := 4194304)
            (w := q / 177147) (balls := [(177147, 3024, 4226482, 3359232, 4108140082, 3265173504), (531441, 114075, 14529970, 10077696, 14123130418, 9795520512)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of5
              (Row314SixWithoutFive.Part5.ray729_188 z)) six
        · unfold Row314MiddleOwnOne.FiveDonor at five
          obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
          exact not_used (by decide) used rmem eq
        · have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 26462211634 + 77309411328 * q := by
            intro x hx; cases hx <;> omega
          exact gen _ images rfl
        · unfold Row314MiddleLegacy.Legacy at legacy
          obtain ⟨t, eq, -⟩ := legacy
          simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
      · rcases comp with six | five | images | legacy
        · exact six_false (b := 26462211634) (bs := 77309411328) (mod := 531441) (r := 114075)
            (fc := 14529970) (fs := 10077696) (gc := 14123130418) (gs := 9795520512)
            (t0 := 900318) (T := 4194304) (B0 := 9073145637298) (S := 42268920643584)
            (c := 966) (m := 2187) (z0 := 900319) (zu := 4194304)
            (w := q / 531441) (balls := [(177147, 3024, 4226482, 3359232, 4108140082, 3265173504), (531441, 114075, 14529970, 10077696, 14123130418, 9795520512)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of15
              (Row314SixWithoutFive.Part15.ray2187_966 z)) six
        · unfold Row314MiddleOwnOne.FiveDonor at five
          obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
          exact not_used (by decide) used rmem eq
        · have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 26462211634 + 77309411328 * q := by
            intro x hx; cases hx <;> omega
          exact gen _ images rfl
        · unfold Row314MiddleLegacy.Legacy at legacy
          obtain ⟨t, eq, -⟩ := legacy
          simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega

/-- Crossed caller cell 24 is never Kept at the Middle rank. -/
theorem not_kept_24 (q : ℕ) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨24, by decide⟩ q) := by
  have hB : Original54Crossed.B ⟨24, by decide⟩ q = 2202218297650 + 4947802324992 * q := rfl
  rw [hB]
  intro kept
  have hpar : 2202218297650 + 4947802324992 * q = Row314TariffBottom.parent (7646591311 + 17179869184 * q) := by
    unfold Row314TariffBottom.parent; omega
  rw [hpar] at kept
  have reason := Row314MiddleFootprints.kept_reason (h := 7646591311 + 17179869184 * q)
    (by omega) (by omega) kept
  rw [← hpar] at reason
  rcases reason with floor | ⟨middle, comp⟩
  · unfold Row314StratifiedPrice.Floor Row314StratifiedPrice.Image at floor
    rcases floor with low | ⟨t, eq, -⟩ | ⟨t, eq, -⟩
    · exact not_low (by decide) low
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
  · unfold Row314StratifiedPrice.Middle Row314StratifiedPrice.Image at middle
    rcases middle with foot | ⟨t, eq, -⟩
    · obtain ⟨m, r, mem, hqr⟩ := foot_pin (a := 2202218297650) (s := 4947802324992)
        (classes := [(1594323, 1057771), (59049, 13547), (129140163, 75008028), (3486784401, 2555243175), (3486784401, 1392981708), (3486784401, 1005561219)]) (by decide) foot
      simp only [List.mem_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
      rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases comp with six | five | images | legacy
        · exact six_false (b := 2202218297650) (bs := 4947802324992) (mod := 1594323) (r := 1057771)
            (fc := 4710322) (fs := 3359232) (gc := 82411817266) (gs := 58773123072)
            (t0 := 89048253) (T := 134217728) (B0 := 299133745732018) (S := 450868486864896)
            (c := 293) (m := 729) (z0 := 89048254) (zu := 134217728)
            (w := q / 1594323) (balls := [(1594323, 1057771, 4710322, 3359232, 82411817266, 58773123072), (59049, 13547, 6018994, 3359232, 3900307762, 2176782336), (129140163, 75008028, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 2555243175, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 1392981708, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1005561219, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of7
              (Row314SixWithoutFive.Part7.ray729_293 z)) six
        · unfold Row314MiddleOwnOne.FiveDonor at five
          obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
          exact not_used (by decide) used rmem eq
        · have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 2202218297650 + 4947802324992 * q := by
            intro x hx; cases hx <;> omega
          exact gen _ images rfl
        · unfold Row314MiddleLegacy.Legacy at legacy
          obtain ⟨t, eq, -⟩ := legacy
          simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
      · rcases comp with six | five | images | legacy
        · exact six_false (b := 2202218297650) (bs := 4947802324992) (mod := 59049) (r := 13547)
            (fc := 6018994) (fs := 3359232) (gc := 3900307762) (gs := 2176782336)
            (t0 := 30793192) (T := 134217728) (B0 := 103441481967538) (S := 450868486864896)
            (c := 577) (m := 729) (z0 := 30793193) (zu := 134217728)
            (w := q / 59049) (balls := [(1594323, 1057771, 4710322, 3359232, 82411817266, 58773123072), (59049, 13547, 6018994, 3359232, 3900307762, 2176782336), (129140163, 75008028, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 2555243175, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 1392981708, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1005561219, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of10
              (Row314SixWithoutFive.Part10.ray729_577 z)) six
        · unfold Row314MiddleOwnOne.FiveDonor at five
          obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
          exact not_used (by decide) used rmem eq
        · have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 2202218297650 + 4947802324992 * q := by
            intro x hx; cases hx <;> omega
          exact gen _ images rfl
        · unfold Row314MiddleLegacy.Legacy at legacy
          obtain ⟨t, eq, -⟩ := legacy
          simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
      · rcases comp with six | five | images | legacy
        · exact six_false (b := 2202218297650) (bs := 4947802324992) (mod := 129140163) (r := 75008028)
            (fc := 19561906) (fs := 10077696) (gc := 2310221974834) (gs := 1190155742208)
            (t0 := 311828849) (T := 536870912) (B0 := 3142516363813810) (S := 5410421842378752)
            (c := 2058) (m := 2187) (z0 := 311828850) (zu := 536870912)
            (w := q / 129140163) (balls := [(1594323, 1057771, 4710322, 3359232, 82411817266, 58773123072), (59049, 13547, 6018994, 3359232, 3900307762, 2176782336), (129140163, 75008028, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 2555243175, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 1392981708, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1005561219, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of18
              (Row314SixWithoutFive.Part18.ray2187_2058 z)) six
        · unfold Row314MiddleOwnOne.FiveDonor at five
          obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
          exact not_used (by decide) used rmem eq
        · have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 2202218297650 + 4947802324992 * q := by
            intro x hx; cases hx <;> omega
          exact gen _ images rfl
        · unfold Row314MiddleLegacy.Legacy at legacy
          obtain ⟨t, eq, -⟩ := legacy
          simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
      · rcases comp with six | five | images | legacy
        · exact six_false (b := 2202218297650) (bs := 4947802324992) (mod := 3486784401) (r := 2555243175)
            (fc := 572259250) (fs := 272097792) (gc := 67582672906546) (gs := 32134205039616)
            (t0 := 393438644) (T := 536870912) (B0 := 107053786892133298) (S := 146081389744226304)
            (c := 6090) (m := 59049) (z0 := 393438646) (zu := 536870912)
            (w := q / 3486784401) (balls := [(1594323, 1057771, 4710322, 3359232, 82411817266, 58773123072), (59049, 13547, 6018994, 3359232, 3900307762, 2176782336), (129140163, 75008028, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 2555243175, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 1392981708, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1005561219, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of31
              (Row314SixWithoutFive.Part31.ray59049_6090 z)) six
        · unfold Row314MiddleOwnOne.FiveDonor at five
          obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
          exact not_used (by decide) used rmem eq
        · have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 2202218297650 + 4947802324992 * q := by
            intro x hx; cases hx <;> omega
          exact gen _ images rfl
        · unfold Row314MiddleLegacy.Legacy at legacy
          obtain ⟨t, eq, -⟩ := legacy
          simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
      · rcases comp with six | five | images | legacy
        · exact six_false (b := 2202218297650) (bs := 4947802324992) (mod := 3486784401) (r := 1392981708)
            (fc := 662958514) (fs := 272097792) (gc := 78294074586418) (gs := 32134205039616)
            (t0 := 214481673) (T := 536870912) (B0 := 58359990310724530) (S := 146081389744226304)
            (c := 25773) (m := 59049) (z0 := 214481675) (zu := 536870912)
            (w := q / 3486784401) (balls := [(1594323, 1057771, 4710322, 3359232, 82411817266, 58773123072), (59049, 13547, 6018994, 3359232, 3900307762, 2176782336), (129140163, 75008028, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 2555243175, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 1392981708, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1005561219, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of33
              (Row314SixWithoutFive.Part33.ray59049_25773 z)) six
        · unfold Row314MiddleOwnOne.FiveDonor at five
          obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
          exact not_used (by decide) used rmem eq
        · have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 2202218297650 + 4947802324992 * q := by
            intro x hx; cases hx <;> omega
          exact gen _ images rfl
        · unfold Row314MiddleLegacy.Legacy at legacy
          obtain ⟨t, eq, -⟩ := legacy
          simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
      · rcases comp with six | five | images | legacy
        · exact six_false (b := 2202218297650) (bs := 4947802324992) (mod := 3486784401) (r := 1005561219)
            (fc := 783890866) (fs := 272097792) (gc := 92575943492914) (gs := 32134205039616)
            (t0 := 154829349) (T := 536870912) (B0 := 42128724783588274) (S := 146081389744226304)
            (c := 52017) (m := 59049) (z0 := 154829351) (zu := 536870912)
            (w := q / 3486784401) (balls := [(1594323, 1057771, 4710322, 3359232, 82411817266, 58773123072), (59049, 13547, 6018994, 3359232, 3900307762, 2176782336), (129140163, 75008028, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 2555243175, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 1392981708, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1005561219, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of34
              (Row314SixWithoutFive.Part34.ray59049_52017 z)) six
        · unfold Row314MiddleOwnOne.FiveDonor at five
          obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
          exact not_used (by decide) used rmem eq
        · have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 2202218297650 + 4947802324992 * q := by
            intro x hx; cases hx <;> omega
          exact gen _ images rfl
        · unfold Row314MiddleLegacy.Legacy at legacy
          obtain ⟨t, eq, -⟩ := legacy
          simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega

/-- Crossed caller cell 30 is never Kept at the Middle rank. -/
theorem not_kept_30 (q : ℕ) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨30, by decide⟩ q) := by
  have hB : Original54Crossed.B ⟨30, by decide⟩ q = 10448939314 + 19327352832 * q := rfl
  rw [hB]
  intro kept
  have hpar : 10448939314 + 19327352832 * q = Row314TariffBottom.parent (36281039 + 67108864 * q) := by
    unfold Row314TariffBottom.parent; omega
  rw [hpar] at kept
  have reason := Row314MiddleFootprints.kept_reason (h := 36281039 + 67108864 * q)
    (by omega) (by omega) kept
  rw [← hpar] at reason
  rcases reason with floor | ⟨middle, comp⟩
  · unfold Row314StratifiedPrice.Floor Row314StratifiedPrice.Image at floor
    rcases floor with low | ⟨t, eq, -⟩ | ⟨t, eq, -⟩
    · exact not_low (by decide) low
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
  · unfold Row314StratifiedPrice.Middle Row314StratifiedPrice.Image at middle
    rcases middle with foot | ⟨t, eq, -⟩
    · obtain ⟨m, r, mem, hqr⟩ := foot_pin (a := 10448939314) (s := 19327352832)
        (classes := [(1594323, 843138), (59049, 9931), (1594323, 767006), (129140163, 66484871), (3486784401, 799342010), (3486784401, 3123864944), (3486784401, 1574182988)]) (by decide) foot
      simp only [List.mem_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
      rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases comp with six | five | images | legacy
        · exact six_false (b := 10448939314) (bs := 19327352832) (mod := 1594323) (r := 843138)
            (fc := 4710322) (fs := 3359232) (gc := 82411817266) (gs := 58773123072)
            (t0 := 277262) (T := 524288) (B0 := 931392093106) (S := 1761205026816)
            (c := 293) (m := 729) (z0 := 277263) (zu := 524288)
            (w := q / 1594323) (balls := [(1594323, 843138, 4710322, 3359232, 82411817266, 58773123072), (59049, 9931, 6018994, 3359232, 3900307762, 2176782336), (1594323, 767006, 6111154, 3359232, 213841488178, 117546246144), (129140163, 66484871, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 799342010, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 3123864944, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1574182988, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of7
              (Row314SixWithoutFive.Part7.ray729_293 z)) six
        · unfold Row314MiddleOwnOne.FiveDonor at five
          obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
          exact not_used (by decide) used rmem eq
        · have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 10448939314 + 19327352832 * q := by
            intro x hx; cases hx <;> omega
          exact gen _ images rfl
        · unfold Row314MiddleLegacy.Legacy at legacy
          obtain ⟨t, eq, -⟩ := legacy
          simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
      · rcases comp with six | five | images | legacy
        · exact six_false (b := 10448939314) (bs := 19327352832) (mod := 59049) (r := 9931)
            (fc := 6018994) (fs := 3359232) (gc := 3900307762) (gs := 2176782336)
            (t0 := 88179) (T := 524288) (B0 := 296219737522) (S := 1761205026816)
            (c := 577) (m := 729) (z0 := 88180) (zu := 524288)
            (w := q / 59049) (balls := [(1594323, 843138, 4710322, 3359232, 82411817266, 58773123072), (59049, 9931, 6018994, 3359232, 3900307762, 2176782336), (1594323, 767006, 6111154, 3359232, 213841488178, 117546246144), (129140163, 66484871, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 799342010, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 3123864944, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1574182988, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of10
              (Row314SixWithoutFive.Part10.ray729_577 z)) six
        · unfold Row314MiddleOwnOne.FiveDonor at five
          obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
          exact not_used (by decide) used rmem eq
        · have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 10448939314 + 19327352832 * q := by
            intro x hx; cases hx <;> omega
          exact gen _ images rfl
        · unfold Row314MiddleLegacy.Legacy at legacy
          obtain ⟨t, eq, -⟩ := legacy
          simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
      · rcases comp with six | five | images | legacy
        · exact six_false (b := 10448939314) (bs := 19327352832) (mod := 1594323) (r := 767006)
            (fc := 6111154) (fs := 3359232) (gc := 213841488178) (gs := 117546246144)
            (t0 := 126112) (T := 262144) (B0 := 423645577138) (S := 880602513408)
            (c := 597) (m := 729) (z0 := 126113) (zu := 262144)
            (w := q / 1594323) (balls := [(1594323, 843138, 4710322, 3359232, 82411817266, 58773123072), (59049, 9931, 6018994, 3359232, 3900307762, 2176782336), (1594323, 767006, 6111154, 3359232, 213841488178, 117546246144), (129140163, 66484871, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 799342010, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 3123864944, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1574182988, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of11
              (Row314SixWithoutFive.Part11.ray729_597 z)) six
        · unfold Row314MiddleOwnOne.FiveDonor at five
          obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
          exact not_used (by decide) used rmem eq
        · have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 10448939314 + 19327352832 * q := by
            intro x hx; cases hx <;> omega
          exact gen _ images rfl
        · unfold Row314MiddleLegacy.Legacy at legacy
          obtain ⟨t, eq, -⟩ := legacy
          simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
      · rcases comp with six | five | images | legacy
        · exact six_false (b := 10448939314) (bs := 19327352832) (mod := 129140163) (r := 66484871)
            (fc := 19561906) (fs := 10077696) (gc := 2310221974834) (gs := 1190155742208)
            (t0 := 1079669) (T := 2097152) (B0 := 10880595524530) (S := 21134460321792)
            (c := 2058) (m := 2187) (z0 := 1079670) (zu := 2097152)
            (w := q / 129140163) (balls := [(1594323, 843138, 4710322, 3359232, 82411817266, 58773123072), (59049, 9931, 6018994, 3359232, 3900307762, 2176782336), (1594323, 767006, 6111154, 3359232, 213841488178, 117546246144), (129140163, 66484871, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 799342010, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 3123864944, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1574182988, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of18
              (Row314SixWithoutFive.Part18.ray2187_2058 z)) six
        · unfold Row314MiddleOwnOne.FiveDonor at five
          obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
          exact not_used (by decide) used rmem eq
        · have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 10448939314 + 19327352832 * q := by
            intro x hx; cases hx <;> omega
          exact gen _ images rfl
        · unfold Row314MiddleLegacy.Legacy at legacy
          obtain ⟨t, eq, -⟩ := legacy
          simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
      · rcases comp with six | five | images | legacy
        · exact six_false (b := 10448939314) (bs := 19327352832) (mod := 3486784401) (r := 799342010)
            (fc := 572259250) (fs := 272097792) (gc := 67582672906546) (gs := 32134205039616)
            (t0 := 480768) (T := 2097152) (B0 := 130816483523506) (S := 570630428688384)
            (c := 6090) (m := 59049) (z0 := 480770) (zu := 2097152)
            (w := q / 3486784401) (balls := [(1594323, 843138, 4710322, 3359232, 82411817266, 58773123072), (59049, 9931, 6018994, 3359232, 3900307762, 2176782336), (1594323, 767006, 6111154, 3359232, 213841488178, 117546246144), (129140163, 66484871, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 799342010, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 3123864944, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1574182988, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of31
              (Row314SixWithoutFive.Part31.ray59049_6090 z)) six
        · unfold Row314MiddleOwnOne.FiveDonor at five
          obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
          exact not_used (by decide) used rmem eq
        · have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 10448939314 + 19327352832 * q := by
            intro x hx; cases hx <;> omega
          exact gen _ images rfl
        · unfold Row314MiddleLegacy.Legacy at legacy
          obtain ⟨t, eq, -⟩ := legacy
          simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
      · rcases comp with six | five | images | legacy
        · exact six_false (b := 10448939314) (bs := 19327352832) (mod := 3486784401) (r := 3123864944)
            (fc := 662958514) (fs := 272097792) (gc := 78294074586418) (gs := 32134205039616)
            (t0 := 1878869) (T := 2097152) (B0 := 511236769315762) (S := 570630428688384)
            (c := 25773) (m := 59049) (z0 := 1878871) (zu := 2097152)
            (w := q / 3486784401) (balls := [(1594323, 843138, 4710322, 3359232, 82411817266, 58773123072), (59049, 9931, 6018994, 3359232, 3900307762, 2176782336), (1594323, 767006, 6111154, 3359232, 213841488178, 117546246144), (129140163, 66484871, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 799342010, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 3123864944, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1574182988, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of33
              (Row314SixWithoutFive.Part33.ray59049_25773 z)) six
        · unfold Row314MiddleOwnOne.FiveDonor at five
          obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
          exact not_used (by decide) used rmem eq
        · have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 10448939314 + 19327352832 * q := by
            intro x hx; cases hx <;> omega
          exact gen _ images rfl
        · unfold Row314MiddleLegacy.Legacy at legacy
          obtain ⟨t, eq, -⟩ := legacy
          simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
      · rcases comp with six | five | images | legacy
        · exact six_false (b := 10448939314) (bs := 19327352832) (mod := 3486784401) (r := 1574182988)
            (fc := 783890866) (fs := 272097792) (gc := 92575943492914) (gs := 32134205039616)
            (t0 := 946801) (T := 2097152) (B0 := 257623245454258) (S := 570630428688384)
            (c := 52017) (m := 59049) (z0 := 946803) (zu := 2097152)
            (w := q / 3486784401) (balls := [(1594323, 843138, 4710322, 3359232, 82411817266, 58773123072), (59049, 9931, 6018994, 3359232, 3900307762, 2176782336), (1594323, 767006, 6111154, 3359232, 213841488178, 117546246144), (129140163, 66484871, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 799342010, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 3123864944, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1574182988, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of34
              (Row314SixWithoutFive.Part34.ray59049_52017 z)) six
        · unfold Row314MiddleOwnOne.FiveDonor at five
          obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
          exact not_used (by decide) used rmem eq
        · have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 10448939314 + 19327352832 * q := by
            intro x hx; cases hx <;> omega
          exact gen _ images rfl
        · unfold Row314MiddleLegacy.Legacy at legacy
          obtain ⟨t, eq, -⟩ := legacy
          simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega

/-- Crossed caller cell 35 is never Kept at the Middle rank. -/
theorem not_kept_35 (q : ℕ) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨35, by decide⟩ q) := by
  have hB : Original54Crossed.B ⟨35, by decide⟩ q = 3034084167730 + 633318697598976 * q := rfl
  rw [hB]
  intro kept
  have hpar : 3034084167730 + 633318697598976 * q = Row314TariffBottom.parent (10535014471 + 2199023255552 * q) := by
    unfold Row314TariffBottom.parent; omega
  rw [hpar] at kept
  have reason := Row314MiddleFootprints.kept_reason (h := 10535014471 + 2199023255552 * q)
    (by omega) (by omega) kept
  rw [← hpar] at reason
  rcases reason with floor | ⟨middle, comp⟩
  · unfold Row314StratifiedPrice.Floor Row314StratifiedPrice.Image at floor
    rcases floor with low | ⟨t, eq, -⟩ | ⟨t, eq, -⟩
    · exact not_low (by decide) low
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
  · unfold Row314StratifiedPrice.Middle Row314StratifiedPrice.Image at middle
    rcases middle with foot | ⟨t, eq, -⟩
    · obtain ⟨m, r, mem, hqr⟩ := foot_pin (a := 3034084167730) (s := 633318697598976)
        (classes := [(177147, 43839)]) (by decide) foot
      simp only [List.mem_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
      rcases mem with ⟨rfl, rfl⟩
      · rcases comp with six | five | images | legacy
        · exact six_false (b := 3034084167730) (bs := 633318697598976) (mod := 177147) (r := 43839)
            (fc := 15949234) (fs := 10077696) (gc := 10335100978) (gs := 6530347008)
            (t0 := 4251544577) (T := 17179869184) (B0 := 42845773793403826) (S := 173133498956120064)
            (c := 1274) (m := 2187) (z0 := 4251544578) (zu := 17179869184)
            (w := q / 177147) (balls := [(177147, 43839, 15949234, 10077696, 10335100978, 6530347008)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of16
              (Row314SixWithoutFive.Part16.ray2187_1274 z)) six
        · unfold Row314MiddleOwnOne.FiveDonor at five
          obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
          exact not_used (by decide) used rmem eq
        · have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 3034084167730 + 633318697598976 * q := by
            intro x hx; cases hx <;> omega
          exact gen _ images rfl
        · unfold Row314MiddleLegacy.Legacy at legacy
          obtain ⟨t, eq, -⟩ := legacy
          simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega

end CollatzConjecture.Row314CrossedH2Kept
