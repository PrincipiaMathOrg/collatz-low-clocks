-- Row314TowerBallShieldExit (part lean-e892e238ad68, piece (c)).
-- For the five h = -1 tower balls (k >= 43, data of mali n-cc230d0d92), B' = 512 g - 366 is not a
-- DirectImages ray point, is the end of no ConditionalInterior.Transition, and the only CarrySix.Edge
-- into it comes from the book b729_54 caller form 3609010+3359232t at the gate 14031830674+13060694016t.
-- Correction: four more books (b2187_674, b243_203, b6561_858, b19683_12894) also have an Edge into B',
-- each on one ball. So the callers are five families; all five are ≡ 946 mod 4608 and none is CheapSix.
import Collatz.Community.Ledger.Row314TowerBallNotFoot
import Collatz.Community.Ledger.Row314CarrySixShield
import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints

namespace CollatzConjecture.Row314TowerBallShieldExit
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314TowerTwoHelperEmpty (Q3 NN InClass)
open Row314TowerBallNotFoot (balls gBalls)

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- Candidate class of `z` with `A + 2^e z ≡ C (mod Q3 S)`; verified, never trusted. -/
def solP (A e S C : ℕ) : ℕ :=
  ((C % Q3 S + Q3 S - A % Q3 S) % Q3 S * (((Q3 S + 1) / 2)^e % Q3 S)) % Q3 S

/-- Negative test for one congruence `C mod S` against `A + M z`, `z` in a class of `T`. -/
def checkP (A M e : ℕ) (T : List (ℕ × ℕ)) (C S : ℕ) : Bool :=
  decide (A % Nat.gcd S M ≠ C % Nat.gcd S M) ||
    (decide (0 < Q3 S ∧ S % Q3 S = 0 ∧ (A + M * solP A e S C) % Q3 S = C % Q3 S) &&
      T.all (fun x => decide (x.1 < 3^x.2 ∧
        solP A e S C % Nat.gcd (NN S M) (3^x.2) ≠ x.1 % Nat.gcd (NN S M) (3^x.2))))

theorem soundP {A M e : ℕ} {T : List (ℕ × ℕ)} {C S : ℕ} (ok : checkP A M e T C S = true) (z : ℕ)
    (cls : InClass T z) : (A + M*z) % S ≠ C % S := by
  intro eq
  unfold checkP at ok
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
  rcases ok with bad | ⟨⟨qpos, qdvd, hr⟩, hl⟩
  · apply bad
    have gS : Nat.gcd S M ∣ S := Nat.gcd_dvd_left _ _
    have gM : Nat.gcd S M ∣ M := Nat.gcd_dvd_right _ _
    have h1 : (A + M*z) % Nat.gcd S M = C % Nat.gcd S M := by
      rw [← Nat.mod_mod_of_dvd (A + M*z) gS, eq, Nat.mod_mod_of_dvd _ gS]
    obtain ⟨k, hk⟩ := gM
    have hm : M*z = Nat.gcd S M * (k*z) := by rw [← Nat.mul_assoc, ← hk]
    have h2 : (A + M*z) % Nat.gcd S M = A % Nat.gcd S M := by
      rw [hm, Nat.add_mul_mod_self_left]
    rw [h2] at h1
    exact h1
  · obtain ⟨x, mem, hx⟩ := cls
    have hx' := of_decide_eq_true (List.all_eq_true.mp hl x mem)
    obtain ⟨xlt, sep⟩ := hx'
    apply sep
    have dS : Q3 S ∣ S := Nat.dvd_of_mod_eq_zero qdvd
    have e1 : (A + M*z) % Q3 S = C % Q3 S := by
      rw [← Nat.mod_mod_of_dvd (A + M*z) dS, eq, Nat.mod_mod_of_dvd _ dS]
    have e2 : A + M*z ≡ A + M*solP A e S C [MOD Q3 S] := e1.trans hr.symm
    have e4 := Nat.ModEq.cancel_left_div_gcd qpos (Nat.ModEq.add_left_cancel' A e2)
    have e5 : z ≡ solP A e S C [MOD Nat.gcd (NN S M) (3^x.2)] :=
      Nat.ModEq.of_dvd (Nat.gcd_dvd_left _ _) e4
    have e6 : z ≡ x.1 [MOD Nat.gcd (NN S M) (3^x.2)] := by
      have : z ≡ x.1 [MOD 3^x.2] := by
        unfold Nat.ModEq; rw [hx, Nat.mod_eq_of_lt xlt]
      exact Nat.ModEq.of_dvd (Nat.gcd_dvd_right _ _) this
    exact e5.symm.trans e6

/-- `B' = 512·2^43 (z+1) − 366 = A1 + M1 z`. -/
abbrev A1 : ℕ := 4503599627370130
abbrev M1 : ℕ := 4503599627370496

/-- The 44 rays of `Row314RepriceLower.DirectImages`. -/
def rays : List (ℕ × ℕ) :=
  [(169400530, 143327232),
   (217176274, 143327232),
   (301156498, 254803968),
   (386091154, 254803968),
   (5086988434, 4831838208),
   (5144340754, 2579890176),
   (23149533394, 11609505792),
   (41154726034, 20639121408),
   (94931992018, 77309411328),
   (136744552594, 77309411328),
   (154156157074, 77309411328),
   (161728380370, 154618822656),
   (173067324562, 97844723712),
   (200822465746, 173946175488),
   (280554874066, 173946175488),
   (357017716882, 309237645312),
   (498764220562, 309237645312),
   (1112012375698, 660451885056),
   (1387729143442, 1174136684544),
   (1451960903314, 1391569403904),
   (1471344879250, 1391569403904),
   (1625963701906, 1391569403904),
   (1761198548626, 1391569403904),
   (1779108038290, 1174136684544),
   (1779342873490, 1391569403904),
   (2089820169874, 1391569403904),
   (2225055016594, 1391569403904),
   (2379673839250, 1391569403904),
   (2399057815186, 1391569403904),
   (5004055690642, 2972033482752),
   (6005282197906, 4696546738176),
   (6244781145490, 5283615080448),
   (6728384849554, 4174708211712),
   (7346860140178, 4174708211712),
   (7482094986898, 4174708211712),
   (8005986172306, 5283615080448),
   (8100570277522, 4174708211712),
   (8896099005586, 5283615080448),
   (11101833147538, 9393093476352),
   (14232864306322, 9393093476352),
   (27023769890578, 21134460321792),
   (189640977565330, 95105071448064),
   (853384399043986, 427972821516288),
   (1517127820522642, 760840571584512)]

theorem rays_cover (c : ℕ) (h : Row314RepriceLower.DirectImages c) :
    ∃ p ∈ rays, c % p.2 = p.1 % p.2 := by
  cases h <;> exact ⟨(_, _), by decide +kernel, Nat.add_mul_mod_self_left _ _ _⟩

theorem rays_avoid : rays.all (fun p => checkP A1 M1 52 balls p.1 p.2) = true := by
  decide +kernel

theorem not_direct_z (z : ℕ) (cls : InClass balls z) :
    ¬ Row314RepriceLower.DirectImages (A1 + M1*z) := by
  intro h
  obtain ⟨p, mem, eq⟩ := rays_cover _ h
  exact soundP (List.all_eq_true.mp rays_avoid p mem) z cls eq

theorem registered_avoid : ∀ f rs, Row314ConditionalInterior.Registered f rs →
    rs.all (fun r => checkP A1 M1 52 balls r.gate.form.constant r.gate.form.slope) = true := by
  intro f rs h
  cases h <;> decide +kernel

theorem no_transition_z (z : ℕ) (cls : InClass balls z) (a : ℕ) :
    ¬ Row314ConditionalInterior.Transition a (A1 + M1*z) := by
  rintro ⟨_, f, rs, reg, r, mem, t, _, ec⟩
  apply soundP (List.all_eq_true.mp (registered_avoid f rs reg) r mem) z cls
  rw [ec]
  unfold value
  exact Nat.add_mul_mod_self_left _ _ _

/-- The five (caller form, gate) pairs that reach `B'`; every other CarrySix gate misses it. -/
def specials : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((3609010, 3359232), (14031830674, 13060694016)),
   ((13184434, 10077696), (21625767442, 16529940864)),
   ((2056114, 1119744), (15176431954, 8264970432)),
   ((34187698, 30233088), (6230707858, 5509980288)),
   ((150115762, 90699264), (492454744210, 297538935552))]

def special (f : Form) (g : Gate) : Bool :=
  specials.any (fun p => p.1.1 == f.constant && p.1.2 == f.slope &&
    p.2.1 == g.form.constant && p.2.2 == g.form.slope)

theorem edge_books : ∀ f gs, Row314CarrySix.Book f gs →
    gs.all (fun g => special f g || checkP A1 M1 52 balls g.form.constant g.form.slope) = true := by
  intro f gs b
  cases b <;> decide +kernel

theorem edge_form_z (z : ℕ) (cls : InClass balls z) {b : ℕ} (e : Row314CarrySix.Edge b (A1 + M1*z)) :
    ∃ p ∈ specials, ∃ t, b = p.1.1+p.1.2*t ∧ A1 + M1*z = p.2.1+p.2.2*t := by
  obtain ⟨f, gs, book, g, mem, t, eb, ec⟩ := e
  have ok := List.all_eq_true.mp (edge_books f gs book) g mem
  simp only [Bool.or_eq_true] at ok
  rcases ok with sp | miss
  · simp only [special, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at sp
    obtain ⟨p, pm, ⟨⟨c1, s1⟩, c2⟩, s2⟩ := sp
    refine ⟨p, pm, t, ?_, ?_⟩
    · rw [eb]; unfold value; rw [c1, s1]
    · rw [ec]; unfold value; rw [c2, s2]
  · exfalso
    apply soundP miss z cls
    rw [ec]
    unfold value
    exact Nat.add_mul_mod_self_left _ _ _

/-! ## Back to `g = 2^k u` -/

private theorem class_shift (z : ℕ) (hg : InClass gBalls (2^43*(z+1))) : InClass balls z := by
  obtain ⟨x, mem, hx⟩ := hg
  have pairs : ∀ x ∈ gBalls, ∃ y ∈ balls, y.2 = x.2 ∧ y.1 < 3^y.2 ∧
      (2^43*(y.1+1)) % 3^x.2 = x.1 ∧ Nat.gcd (3^x.2) (2^43) = 1 := by decide +kernel
  obtain ⟨y, ymem, e2, ylt, ey, cop⟩ := pairs x mem
  refine ⟨y, ymem, ?_⟩
  have m1 : 2^43*(z+1) ≡ 2^43*(y.1+1) [MOD 3^x.2] := by
    unfold Nat.ModEq; rw [hx, ey]
  have m2 := Nat.ModEq.cancel_left_div_gcd (pow_pos (by decide) _) m1
  rw [cop, Nat.div_one] at m2
  have m3 : z ≡ y.1 [MOD 3^x.2] := Nat.ModEq.add_right_cancel' 1 m2
  unfold Nat.ModEq at m3
  rw [← e2] at m3
  rw [m3, Nat.mod_eq_of_lt ylt]

private theorem chart {k u : ℕ} (hk : 43 ≤ k) (hu : 0 < u) :
    ∃ z, 2^k*u = 2^43*(z+1) ∧ 512*(2^k*u) - 366 = A1 + M1*z := by
  have hp : 2^k*u = 2^43*(2^(k-43)*u) := by
    rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_cancel' hk]
  have pos : 0 < 2^(k-43)*u := Nat.mul_pos (pow_pos (by decide) _) hu
  obtain ⟨v, hv⟩ : ∃ v, 2^(k-43)*u = v + 1 := ⟨2^(k-43)*u - 1, by omega⟩
  refine ⟨v, ?_, ?_⟩
  · rw [hp, hv]
  · rw [hp, hv, show (2:ℕ)^43 = 8796093022208 by norm_num]
    simp only [A1, M1]
    omega

/-- (c) `B'` is not a DirectImages point. -/
theorem not_direct {k u : ℕ} (hk : 43 ≤ k) (hu : 0 < u) (hg : InClass gBalls (2^k*u)) :
    ¬ Row314RepriceLower.DirectImages (512*(2^k*u) - 366) := by
  obtain ⟨z, eg, ec⟩ := chart hk hu
  rw [eg] at hg
  rw [ec]
  exact not_direct_z z (class_shift z hg)

/-- (c) No interior Transition ends at `B'`. -/
theorem no_transition {k u : ℕ} (hk : 43 ≤ k) (hu : 0 < u) (hg : InClass gBalls (2^k*u)) (a : ℕ) :
    ¬ Row314ConditionalInterior.Transition a (512*(2^k*u) - 366) := by
  obtain ⟨z, eg, ec⟩ := chart hk hu
  rw [eg] at hg
  rw [ec]
  exact no_transition_z z (class_shift z hg) a

/-- (c) Every CarrySix.Edge into `B'` comes from one of the five special caller forms at the same t. -/
theorem edge_form {k u : ℕ} (hk : 43 ≤ k) (hu : 0 < u) (hg : InClass gBalls (2^k*u)) {b : ℕ}
    (e : Row314CarrySix.Edge b (512*(2^k*u) - 366)) :
    ∃ p ∈ specials, ∃ t, b = p.1.1+p.1.2*t ∧ 512*(2^k*u) - 366 = p.2.1+p.2.2*t := by
  obtain ⟨z, eg, ec⟩ := chart hk hu
  rw [eg] at hg
  rw [ec] at e ⊢
  exact edge_form_z z (class_shift z hg) e

/-- (c) For any label R: `B'` is in the actual Shield R only through R at a special caller. -/
theorem shield_caller {R : ℕ → Prop} {k u : ℕ} (hk : 43 ≤ k) (hu : 0 < u)
    (hg : InClass gBalls (2^k*u)) (hit : Row314CarrySixShield.Shield R (512*(2^k*u) - 366)) :
    ∃ p ∈ specials, ∃ t, R (p.1.1+p.1.2*t) ∧ 512*(2^k*u) - 366 = p.2.1+p.2.2*t := by
  generalize hB : 512*(2^k*u) - 366 = B at hit ⊢
  cases hit with
  | seed _ how =>
    rcases how with d | ⟨b, hb, e⟩
    · rw [← hB] at d
      exact absurd d (not_direct hk hu hg)
    · rw [← hB] at e
      obtain ⟨p, pm, t, rfl, et⟩ := edge_form hk hu hg e
      exact ⟨p, pm, t, hb, by rw [← hB]; exact et⟩
  | next _ step =>
    rw [← hB] at step
    exact absurd step (no_transition hk hu hg _)

/-- (c) So `¬ Shield R B'` as soon as R fails at every special caller reaching `B'`. -/
theorem not_shield {R : ℕ → Prop} {k u : ℕ} (hk : 43 ≤ k) (hu : 0 < u)
    (hg : InClass gBalls (2^k*u))
    (off : ∀ p ∈ specials, ∀ t, 512*(2^k*u) - 366 = p.2.1+p.2.2*t → ¬ R (p.1.1+p.1.2*t)) :
    ¬ Row314CarrySixShield.Shield R (512*(2^k*u) - 366) := by
  intro hit
  obtain ⟨p, pm, t, hR, et⟩ := shield_caller hk hu hg hit
  exact off p pm t et hR

/-! ## The special callers are not CheapSix

Each special pair reaches `B'` on exactly one ball; there its callers are `b ≡ b0 mod Mb` for one of five
pairs below (all ≡ 946 mod 4608). Every catalogue misses each of them already modulo `gcd(S, Mb)`. -/

def callers : List (ℕ × ℕ) :=
  [(1307535825147334066, 1846757322198614016),
   (325191699039197188018, 354577405862133891072),
   (66294118344704031154, 78794979080474198016),
   (601999189301474847154, 1063732217586401673216),
   (1253875925004458062258, 1595598326379602509824)]

def Caller (b : ℕ) : Prop := ∃ q ∈ callers, b % q.2 = q.1

theorem gcd_miss {b C S b0 Mb : ℕ} (hb : b % Mb = b0)
    (ok : decide (b0 % Nat.gcd S Mb ≠ C % Nat.gcd S Mb) = true) : b % S ≠ C % S := by
  have bad := of_decide_eq_true ok
  intro eq
  apply bad
  have gS : Nat.gcd S Mb ∣ S := Nat.gcd_dvd_left _ _
  have gM : Nat.gcd S Mb ∣ Mb := Nat.gcd_dvd_right _ _
  rw [← hb, Nat.mod_mod_of_dvd b gM, ← Nat.mod_mod_of_dvd b gS, eq, Nat.mod_mod_of_dvd _ gS]

def missB (C S : ℕ) : Bool :=
  callers.all (fun q => decide (q.1 % Nat.gcd S q.2 ≠ C % Nat.gcd S q.2))

theorem miss_of {b C S : ℕ} (hb : Caller b) (ok : missB C S = true) : b % S ≠ C % S := by
  obtain ⟨q, qm, hq⟩ := hb
  exact gcd_miss hq (List.all_eq_true.mp ok q qm)

theorem used_miss : ∀ rs, Row314TwoFamilyIndependentOne.Used rs →
    rs.all (fun r => missB r.gate.form.constant r.gate.form.slope) = true := by
  intro rs h
  cases h <;> decide +kernel

theorem book_miss : ∀ f gs, Row314CarrySix.Book f gs →
    gs.all (fun g => missB g.form.constant g.form.slope) = true := by
  intro f gs b
  cases b <;> decide +kernel

def sixRays : List (ℕ × ℕ) :=
  [(123919282, 63700992), (146867122, 75497472), (363106738, 339738624), (610846642, 362797056), (1601921458, 1207959552), (2316852658, 1811939328), (3604323250, 2717908992), (3672876466, 2717908992), (4593941938, 3623878656), (6107508658, 3057647616), (6436764082, 4831838208), (7422300082, 5804752896), (10042519474, 6879707136), (14119604146, 9663676416)]

theorem images_cover (c : ℕ) (h : Row314TwoFamilyLower.SixImages c) :
    ∃ p ∈ sixRays, c % p.2 = p.1 % p.2 := by
  cases h <;> exact ⟨(_, _), by decide +kernel, Nat.add_mul_mod_self_left _ _ _⟩

theorem images_miss : sixRays.all (fun p => missB p.1 p.2) = true := by
  decide +kernel

/-- No `Caller` is CheapSix. -/
theorem not_cheap {b : ℕ} (hb : Caller b) : ¬ Row314TwoFamilyIndependentFootprints.CheapSix b := by
  intro h
  unfold Row314TwoFamilyIndependentFootprints.CheapSix Row314TwoFamilyIndependentOne.SixDonor
    Row314CarrySix.Edge at h
  rcases h with (⟨_, rs, used, r, mem, t, eq⟩ | ⟨_, a, f, gs, book, g, mem, t, _, eq⟩ | img)
  · apply miss_of hb (List.all_eq_true.mp (used_miss rs used) r mem)
    rw [eq]; unfold value; exact Nat.add_mul_mod_self_left _ _ _
  · apply miss_of hb (List.all_eq_true.mp (book_miss f gs book) g mem)
    rw [eq]; unfold value; exact Nat.add_mul_mod_self_left _ _ _
  · obtain ⟨p, mem, eq⟩ := images_cover _ img
    exact miss_of hb (List.all_eq_true.mp images_miss p mem) eq

/-- On the balls, every special caller reaching `B'` is a `Caller` (each pair hits exactly one ball). -/
theorem caller_form (z : ℕ) (cls : InClass balls z) (p : (ℕ × ℕ) × (ℕ × ℕ)) (pm : p ∈ specials) (t : ℕ)
    (et : A1 + M1*z = p.2.1+p.2.2*t) : Caller (p.1.1+p.1.2*t) := by
  obtain ⟨x, mem, hx⟩ := cls
  simp only [specials, balls, List.mem_cons, List.mem_nil_iff, or_false] at pm mem
  simp only [Caller, callers, List.mem_cons, List.mem_nil_iff, or_false, exists_eq_or_imp,
    exists_eq_left]
  simp only [A1, M1] at et
  rcases pm with rfl | rfl | rfl | rfl | rfl <;> rcases mem with rfl | rfl | rfl | rfl | rfl <;>
    norm_num at hx et ⊢ <;>
    first
    | (exfalso; omega)
    | (refine Or.inl ?_; omega)
    | (refine Or.inr (Or.inl ?_); omega)
    | (refine Or.inr (Or.inr (Or.inl ?_)); omega)
    | (refine Or.inr (Or.inr (Or.inr (Or.inl ?_))); omega)
    | (refine Or.inr (Or.inr (Or.inr (Or.inr ?_))); omega)

/-- (c) `¬ Shield B'` for the actual Shield of the current rank. -/
theorem not_shield_cheap {k u : ℕ} (hk : 43 ≤ k) (hu : 0 < u) (hg : InClass gBalls (2^k*u)) :
    ¬ Row314TwoFamilyIndependentFootprints.Shield (512*(2^k*u) - 366) := by
  apply not_shield hk hu hg
  intro p pm t et
  obtain ⟨z, eg, ec⟩ := chart hk hu
  rw [eg] at hg
  rw [ec] at et
  exact not_cheap (caller_form z (class_shift z hg) p pm t et)

#print axioms not_direct
#print axioms no_transition
#print axioms edge_form
#print axioms shield_caller
#print axioms not_shield
#print axioms not_cheap
#print axioms caller_form
#print axioms not_shield_cheap
end CollatzConjecture.Row314TowerBallShieldExit
