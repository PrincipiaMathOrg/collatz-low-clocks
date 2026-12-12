import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints
import Collatz.Community.Ledger.Row314ConditionalInteriorCore
import Collatz.Community.Ledger.Row314CrossedH2NeverKept

namespace CollatzConjecture.ShieldBuyerEmpty
open ThreeHeightSixGateCertificates (Form Gate value Avoids)
open Row314CrossedH2Kept (gateOk gate_hit)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 70000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 4096

def buyerCtx : List (ℕ × ℕ) := [(42382923218578, 555540484174327166857541421306305525957800230912), (42382923218578, 37281690798949074132148054616811559883950485435442003968), (784463833304532013973877476294301049524247888710694420114, 1006605651571625001567997474653912116866663106756934107136), (1692348673798515104056453185636613384795041498902306307730, 3019816954714875004703992423961736350599989320270802321408), (2059671832209318277250076117406984460954452174570060594834, 3019816954714875004703992423961736350599989320270802321408), (4720447081391161937056154969334453281497609195334627835538, 27178352592433875042335931815655627155399903882437220892672)]
def callerCtx : List (ℕ × ℕ) := [(10900957618, 142885926999569744562124851159029199063220224), (10900957618, 9588912242528054046334376187451532891962573414465536), (4304328303454222298896447057856247185318232585518213554, 5523213451696159130688600683972082945770442286732148736), (1031762642157302303951503237699505188108545343028383666, 1841071150565386376896200227990694315256814095577382912), (279045786680122376636363171929344708422422350870641074, 409126922347863639310266717331265403390403132350529536), (1438941344731340325272414256770142746989059349286580658, 8284820177544238696032901025958124418655663430098223104)]
def edgeCtx : List (ℕ × ℕ × List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) := [(42382923218578, 555540484174327166857541421306305525957800230912, [(1, 0, 3609010, 3359232, 14031830674, 13060694016)]), (42382923218578, 37281690798949074132148054616811559883950485435442003968, [(1, 0, 3609010, 3359232, 14031830674, 13060694016)]), (784463833304532013973877476294301049524247888710694420114, 1006605651571625001567997474653912116866663106756934107136, [(1, 0, 34187698, 30233088, 6230707858, 5509980288)]), (1692348673798515104056453185636613384795041498902306307730, 3019816954714875004703992423961736350599989320270802321408, [(1, 0, 13184434, 10077696, 21625767442, 16529940864)]), (2059671832209318277250076117406984460954452174570060594834, 3019816954714875004703992423961736350599989320270802321408, [(1, 0, 2056114, 1119744, 15176431954, 8264970432)]), (4720447081391161937056154969334453281497609195334627835538, 27178352592433875042335931815655627155399903882437220892672, [(1, 0, 150115762, 90699264, 492454744210, 297538935552)])]

theorem registered_ok {f : Form} {rs : List Row314FootInterior.Receipt}
    (h : Row314ConditionalInterior.Registered f rs) :
    rs.all (fun r => buyerCtx.all (fun p => gateOk p.1 p.2 [] r.gate)) = true := by
  cases h <;> decide +kernel

theorem used_ok {rs : List Row314FootOne.Ticket}
    (h : Row314TwoFamilyIndependentOne.Used rs) :
    rs.all (fun r => callerCtx.all (fun p => gateOk p.1 p.2 [] r.gate)) = true := by
  cases h <;> decide +kernel

theorem carry_ok {f : Form} {gs : List Gate} (h : Row314CarrySix.Book f gs) :
    gs.all (fun g =>
      (edgeCtx.all (fun p =>
        gateOk p.1 p.2.1 (p.2.2.map (fun x => (x.1, x.2.1))) g &&
        p.2.2.all (fun x =>
          decide (f = ⟨x.2.2.1, x.2.2.2.1⟩ ∧ g.form = ⟨x.2.2.2.2.1, x.2.2.2.2.2⟩) ||
          decide (Avoids (p.1 + p.2.1 * x.2.1) (p.2.1 * x.1)
            g.form.slope (g.form.constant % g.form.slope))))) &&
      callerCtx.all (fun p => gateOk p.1 p.2 [] g)) = true := by
  cases h <;> decide +kernel

theorem not_direct (t : ℕ) :
    ¬ Row314RepriceLower.DirectImages (65170 + 147456 * t) := by
  intro h
  generalize heq : 65170 + 147456 * t = x at h
  cases h <;> omega

theorem not_siximages {a s q : ℕ} (ctx : (a, s) ∈ callerCtx) :
    ¬ Row314TwoFamilyLower.SixImages (a + s * q) := by
  intro h
  generalize heq : a + s * q = x at h
  cases h <;> simp [callerCtx] at ctx <;> rcases ctx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

theorem not_used {a s q : ℕ} (ctx : (a, s) ∈ callerCtx)
    {rs : List Row314FootOne.Ticket} (used : Row314TwoFamilyIndependentOne.Used rs)
    {r : Row314FootOne.Ticket} (mem : r ∈ rs) {t : ℕ}
    (eq : a + s * q = value r.gate.form t) : False := by
  have all := List.all_eq_true.mp (used_ok used) r mem
  have ok := List.all_eq_true.mp all (a, s) ctx
  have hit : (a + s * q) % r.gate.form.slope = r.gate.form.constant % r.gate.form.slope := by
    rw [eq]; unfold value; exact Nat.add_mul_mod_self_left _ _ _
  obtain ⟨m, r', mem2, -⟩ := gate_hit ok hit
  cases mem2

theorem not_carry_caller {a s q : ℕ} (ctx : (a, s) ∈ callerCtx)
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

theorem shield_false {A S B0 Sc fc fs gc gs tau0 T q : ℕ}
    (ectx : (A, S, [(1, 0, fc, fs, gc, gs)]) ∈ edgeCtx)
    (bctx : (A, S) ∈ buyerCtx) (cctx : (B0, Sc) ∈ callerCtx)
    (h1 : A = gc + gs * tau0) (h2 : S = gs * T)
    (h3 : B0 = fc + fs * tau0) (h4 : Sc = fs * T) (hgs : 0 < gs)
    (hdir : ¬ Row314RepriceLower.DirectImages (A + S * q)) :
    ¬ Shield (A + S * q) := by
  intro h
  generalize heq : A + S * q = x at h
  cases h with
  | seed old clause =>
    rw [← heq] at clause
    rcases clause with direct | ⟨b, cheap, edge⟩
    · exact hdir direct
    · obtain ⟨f, gs', book, g, gmem, t, hb, hc⟩ := edge
      have all := List.all_eq_true.mp (carry_ok book) g gmem
      rw [Bool.and_eq_true] at all
      have ectx' := List.all_eq_true.mp all.1 (A, S, [(1, 0, fc, fs, gc, gs)]) ectx
      rw [Bool.and_eq_true] at ectx'
      have hforce := List.all_eq_true.mp ectx'.2 (1, 0, fc, fs, gc, gs) (by simp)
      rw [Bool.or_eq_true] at hforce
      have hfg : f = ⟨fc, fs⟩ ∧ g.form = ⟨gc, gs⟩ := by
        rcases hforce with hfeq | hmiss
        · exact of_decide_eq_true hfeq
        · exfalso
          have hhit : (A + S * q) % g.form.slope =
              g.form.constant % g.form.slope := by
            rw [hc]; unfold value; exact Nat.add_mul_mod_self_left _ _ _
          have hmiss' : Avoids (A + S * 0) (S * 1) g.form.slope
              (g.form.constant % g.form.slope) := of_decide_eq_true hmiss
          simp at hmiss'
          exact avoids_at hmiss' q hhit
      have ht : t = tau0 + T * q := by
        rw [hfg.2] at hc
        change A + S * q = gc + gs * t at hc
        have key : gc + gs * t = gc + gs * (tau0 + T * q) := by
          rw [← hc, h1, h2]; ring
        exact Nat.eq_of_mul_eq_mul_left hgs (Nat.add_left_cancel key)
      have hbuy : b = B0 + Sc * q := by
        rw [hfg.1, ht] at hb
        change b = fc + fs * (tau0 + T * q) at hb
        rw [hb, h3, h4]; ring
      unfold CheapSix at cheap
      rcases cheap with ticket | ⟨-, a, edge2⟩ | siximages
      · obtain ⟨-, rs, used, r', rmem, t', eq⟩ := ticket
        rw [hbuy] at eq
        exact not_used cctx used rmem eq
      · obtain ⟨f2, gs2, book2, g2, gmem2, t2, -, eq⟩ := edge2
        rw [hbuy] at eq
        exact not_carry_caller cctx book2 gmem2 eq
      · rw [hbuy] at siximages
        exact not_siximages cctx siximages
  | next _ trans =>
    obtain ⟨-, f, rs, reg, r, rmem, t, -, hc⟩ := trans
    rw [← heq] at hc
    have all := List.all_eq_true.mp (registered_ok reg) r rmem
    have ok := List.all_eq_true.mp all (A, S) bctx
    have hit : (A + S * q) % r.gate.form.slope =
        r.gate.form.constant % r.gate.form.slope := by
      rw [hc]; unfold value; exact Nat.add_mul_mod_self_left _ _ _
    obtain ⟨m, r', mem2, -⟩ := gate_hit ok hit
    cases mem2


theorem shield_receiver (w : ℕ) : ¬ Shield (65170 + 147456 * (287427593 + 2^124 * 3^11 * w)) := by
  have heq : 65170 + 147456 * (287427593 + 2^124 * 3^11 * w) = 42382923218578 + 555540484174327166857541421306305525957800230912 * w := by ring
  rw [heq]
  apply shield_false (A := 42382923218578) (S := 555540484174327166857541421306305525957800230912) (B0 := 10900957618) (Sc := 142885926999569744562124851159029199063220224)
    (fc := 3609010) (fs := 3359232) (gc := 14031830674) (gs := 13060694016) (tau0 := 3244) (T := 42535295865117307932921825928971026432) (q := w)
  · simp [edgeCtx]
  · simp [buyerCtx]
  · simp [callerCtx]
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · have h := not_direct (287427593 + 2^124 * 3^11 * w)
    rwa [heq] at h

theorem shield_tower0 (z : ℕ) : ¬ Shield (65170 + 147456 * (287427593 + 2^150 * (0 + 3^11 * z))) := by
  have heq : 65170 + 147456 * (287427593 + 2^150 * (0 + 3^11 * z)) = 42382923218578 + 37281690798949074132148054616811559883950485435442003968 * z := by ring
  rw [heq]
  apply shield_false (A := 42382923218578) (S := 37281690798949074132148054616811559883950485435442003968) (B0 := 10900957618) (Sc := 9588912242528054046334376187451532891962573414465536)
    (fc := 3609010) (fs := 3359232) (gc := 14031830674) (gs := 13060694016) (tau0 := 3244) (T := 2854495385411919762116571938898990272765493248) (q := z)
  · simp [edgeCtx]
  · simp [buyerCtx]
  · simp [callerCtx]
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · have h := not_direct (287427593 + 2^150 * (0 + 3^11 * z))
    rwa [heq] at h

theorem shield_tower1 (z : ℕ) : ¬ Shield (65170 + 147456 * (287427593 + 2^150 * (3727444 + 3^14 * z))) := by
  have heq : 65170 + 147456 * (287427593 + 2^150 * (3727444 + 3^14 * z)) = 784463833304532013973877476294301049524247888710694420114 + 1006605651571625001567997474653912116866663106756934107136 * z := by ring
  rw [heq]
  apply shield_false (A := 784463833304532013973877476294301049524247888710694420114) (S := 1006605651571625001567997474653912116866663106756934107136) (B0 := 4304328303454222298896447057856247185318232585518213554) (Sc := 5523213451696159130688600683972082945770442286732148736)
    (fc := 34187698) (fs := 30233088) (gc := 6230707858) (gs := 5509980288) (tau0 := 142371440967400428923980476551262219238677590112) (T := 182687704666362864775460604089535377456991567872) (q := z)
  · simp [edgeCtx]
  · simp [buyerCtx]
  · simp [callerCtx]
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · have h := not_direct (287427593 + 2^150 * (3727444 + 3^14 * z))
    rwa [heq] at h

theorem shield_tower2 (z : ℕ) : ¬ Shield (65170 + 147456 * (287427593 + 2^150 * (8041333 + 3^15 * z))) := by
  have heq : 65170 + 147456 * (287427593 + 2^150 * (8041333 + 3^15 * z)) = 1692348673798515104056453185636613384795041498902306307730 + 3019816954714875004703992423961736350599989320270802321408 * z := by ring
  rw [heq]
  apply shield_false (A := 1692348673798515104056453185636613384795041498902306307730) (S := 3019816954714875004703992423961736350599989320270802321408) (B0 := 1031762642157302303951503237699505188108545343028383666) (Sc := 1841071150565386376896200227990694315256814095577382912)
    (fc := 13184434) (fs := 10077696) (gc := 21625767442) (gs := 16529940864) (tau0 := 102380806303077836834084222990999647946171956667) (T := 182687704666362864775460604089535377456991567872) (q := z)
  · simp [edgeCtx]
  · simp [buyerCtx]
  · simp [callerCtx]
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · have h := not_direct (287427593 + 2^150 * (8041333 + 3^15 * z))
    rwa [heq] at h

theorem shield_tower3 (z : ℕ) : ¬ Shield (65170 + 147456 * (287427593 + 2^150 * (9786699 + 3^15 * z))) := by
  have heq : 65170 + 147456 * (287427593 + 2^150 * (9786699 + 3^15 * z)) = 2059671832209318277250076117406984460954452174570060594834 + 3019816954714875004703992423961736350599989320270802321408 * z := by ring
  rw [heq]
  apply shield_false (A := 2059671832209318277250076117406984460954452174570060594834) (S := 3019816954714875004703992423961736350599989320270802321408) (B0 := 279045786680122376636363171929344708422422350870641074) (Sc := 409126922347863639310266717331265403390403132350529536)
    (fc := 2056114) (fs := 1119744) (gc := 15176431954) (gs := 8264970432) (tau0 := 249204984960957483707314503966392950908799110215) (T := 365375409332725729550921208179070754913983135744) (q := z)
  · simp [edgeCtx]
  · simp [buyerCtx]
  · simp [callerCtx]
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · have h := not_direct (287427593 + 2^150 * (9786699 + 3^15 * z))
    rwa [heq] at h

theorem shield_tower4 (z : ℕ) : ¬ Shield (65170 + 147456 * (287427593 + 2^150 * (22429590 + 3^17 * z))) := by
  have heq : 65170 + 147456 * (287427593 + 2^150 * (22429590 + 3^17 * z)) = 4720447081391161937056154969334453281497609195334627835538 + 27178352592433875042335931815655627155399903882437220892672 * z := by ring
  rw [heq]
  apply shield_false (A := 4720447081391161937056154969334453281497609195334627835538) (S := 27178352592433875042335931815655627155399903882437220892672) (B0 := 1438941344731340325272414256770142746989059349286580658) (Sc := 8284820177544238696032901025958124418655663430098223104)
    (fc := 150115762) (fs := 90699264) (gc := 492454744210) (gs := 297538935552) (tau0 := 15864972672009117133215262438845620037104814314) (T := 91343852333181432387730302044767688728495783936) (q := z)
  · simp [edgeCtx]
  · simp [buyerCtx]
  · simp [callerCtx]
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · have h := not_direct (287427593 + 2^150 * (22429590 + 3^17 * z))
    rwa [heq] at h

#print axioms shield_receiver
#print axioms shield_tower0
#print axioms shield_tower4

end CollatzConjecture.ShieldBuyerEmpty
