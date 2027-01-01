import Collatz.Community.Ledger.Row314Floor127HelperNeverFloor

/-!
# The Floor127 class-1 residue class is never Floor, and its modulus is sharp

`Row314Floor127HelperNeverFloor.not_floor` shows that the class-1 Floor127 helper
`helper v = e0 + 297·2^1154·v` is never `Floor LowDonors`. Its proof uses only the
residue of `helper v`. This file isolates that residue and proves it is optimal
among moduli `2^a·3^b`.

* `not_floor_of_mod`: every `b` with `b ≡ 1024708402 (mod 2^29·27)` fails
  `Floor LowDonors b`. The 665 congruence-only donor classes, the 127 ray and the
  `Image` ray all miss the class modulo the gcd. Of the 485 Paired gates only
  `⟨24366898, 2^21·9⟩` of `book729_212` survives. It forces `t ≡ 53 (mod 768)`,
  so the caller value is `22797010 + 2^14·3^9·u`, which lies in none of the
  10542 Foot gate classes.
* `helper_mod29`: every helper lies in that class, so `not_floor` is a corollary.
* `floor_witness_two`: the coarser class `1024708402 mod 2^28·27` contains the
  `Floor` value `60903929401138`, which is `Called` through `book729_212` with
  its Foot caller in `b729_652`. So `2^29` cannot be lowered to `2^28`.
* `floor_witness_three`: the class of the helper modulo `2^1154·9` (the helper's
  whole 2-adic period, but only `9` of its `27`) contains a `Floor` value on the
  127 ray, with its Foot point in `b729_54`. So `27` cannot be lowered to `9`,
  however much 2-adic information is kept.

Any replacement class-1 helper therefore has to leave the class `1024708402 mod 2^29·27`.
-/

namespace CollatzConjecture.Row314Floor127ResidueNeverFloor
open Row314Floor127Class1CalledHelper (helper e0 C0)
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314Floor127HelperNeverFloor (sf sg)

set_option exponentiation.threshold 4096
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

/-- The sharp obstruction modulus `2^29·27`. -/
def M : ℕ := 2 ^ 29 * 27

/-- The obstructed residue. -/
def R : ℕ := 1024708402

/-- Every helper value lies in the obstructed class. -/
theorem helper_mod29 (v : ℕ) : helper v % M = R := by
  have h := Row314Floor127HelperNeverFloor.helper_mod2 v
  have hd : M ∣ Row314Floor127HelperNeverFloor.M2 := by
    unfold M Row314Floor127HelperNeverFloor.M2; norm_num
  rw [← Nat.mod_mod_of_dvd (helper v) hd, h]
  unfold R Row314Floor127HelperNotFloor.R M; norm_num

theorem miss {b c s : ℕ} (hM : b % M = R) (hb : b % s = c % s)
    (hne : c % Nat.gcd s M ≠ R % Nat.gcd s M) : False := by
  apply hne
  rw [← Nat.mod_mod_of_dvd c (Nat.gcd_dvd_left s M), ← hb,
    Nat.mod_mod_of_dvd b (Nat.gcd_dvd_left s M), ← hM,
    Nat.mod_mod_of_dvd b (Nat.gcd_dvd_right s M)]

theorem not_ray {b : ℕ} (hb : b % M = R) (t : ℕ) :
    b ≠ Row314StratifiedPrice.parent (127 + 288 * t) := by
  intro h
  rw [h] at hb
  simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent, M, R] at hb
  omega

theorem not_image_ray {b : ℕ} (hb : b % M = R) (t : ℕ) :
    b ≠ Row314StratifiedPrice.parent (1007 + 1728 * t) := by
  intro h
  rw [h] at hb
  simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent, M, R] at hb
  omega

theorem not_direct {b : ℕ} (hb : b % M = R) : ¬ Row314DirectSupport.Donors b := by
  intro hit
  cases hit <;> simp only [M, R] at hb <;> omega

theorem virtual_free {gs : List Gate} {a d b : ℕ}
    (chk : ∀ g ∈ gs, (g.form.constant + g.form.slope * a) % Nat.gcd (g.form.slope * d) M ≠
      R % Nat.gcd (g.form.slope * d) M) (hb : b % M = R) :
    ¬ ∃ g ∈ gs, ∃ t, b = value g.form (a + d * t) := by
  rintro ⟨g, mem, t, h⟩
  refine miss hb (s := g.form.slope * d) (c := g.form.constant + g.form.slope * a) ?_ (chk g mem)
  rw [h]
  unfold value
  have : g.form.constant + g.form.slope * (a + d * t) =
      (g.form.constant + g.form.slope * a) + g.form.slope * d * t := by ring
  rw [this, Nat.add_mul_mod_self_left]

theorem not_virtual {b : ℕ} (hb : b % M = R) : ¬ Row314VirtualLocalRays.Donors b := by
  rintro ⟨gs, a, d, used, g, mem, t, h⟩
  cases used <;> exact virtual_free (by decide +kernel) hb ⟨g, mem, t, h⟩

theorem interior_free {rs : List Row314FootInterior.Receipt} {b : ℕ}
    (chk : ∀ r ∈ rs, r.gate.form.constant % Nat.gcd r.gate.form.slope M ≠
      R % Nat.gcd r.gate.form.slope M) (hb : b % M = R) :
    ¬ ∃ r ∈ rs, b % r.gate.form.slope = r.gate.form.constant % r.gate.form.slope := by
  rintro ⟨r, mem, h⟩
  exact miss hb h (chk r mem)

theorem not_interior {b : ℕ} (hb : b % M = R) : ¬ Row314JointInterior.Donors b := by
  rintro ⟨rs, tag, hit⟩
  cases tag <;> exact interior_free (by decide +kernel) hb hit

/-- **Gate scan at `2^29·27`.** Every Paired gate is the survivor or misses `R`. -/
theorem gate_scan : ∀ f gs, Row314FootCallerCheap.Paired f gs → ∀ g ∈ gs,
    (f = sf ∧ g.form = sg) ∨
      g.form.constant % Nat.gcd g.form.slope M ≠ R % Nat.gcd g.form.slope M := by
  intro f gs hp
  cases hp <;> decide +kernel

/-- The survivor's caller progression `22797010 + 2^14·3^9·u` meets no Foot gate. -/
theorem foot_scan : ∀ g ∈ Row314ExceptionalFloorHull.footGates,
    22797010 % Nat.gcd 322486272 g.slope ≠ g.constant % Nat.gcd 322486272 g.slope := by
  decide +kernel

theorem not_foot_line (u : ℕ) : ¬ Row314FootRank.Foot (22797010 + 322486272 * u) := by
  intro hit
  obtain ⟨g, mem, cong⟩ := Row314ExceptionalFloorHull.foot_mem hit
  exact Row314ExceptionalFloorHull.congr_obstruction cong (foot_scan g mem)

theorem survivor_free {b t : ℕ} (hb : b % M = R) (heq : b = value sg t) :
    ¬ Row314FootRank.Foot (value sf t) := by
  rw [heq] at hb
  simp only [value, sg, M, R] at hb
  have ht : t % 768 = 53 := by omega
  have hsplit : value sf t = 22797010 + 322486272 * (t / 768) := by
    have := Nat.div_add_mod t 768
    simp only [value, sf]
    omega
  rw [hsplit]
  exact not_foot_line _

theorem not_called {b : ℕ} (hb : b % M = R) : ¬ Row314FootCallerCheap.Called b := by
  rintro ⟨f, gs, hp, g, hg, t, hfoot, heq⟩
  rcases gate_scan f gs hp g hg with ⟨rfl, hgf⟩ | hne
  · rw [hgf] at heq
    exact survivor_free hb heq hfoot
  · refine miss hb (s := g.form.slope) (c := g.form.constant) ?_ hne
    rw [heq]
    unfold value
    exact Nat.add_mul_mod_self_left _ _ _

theorem not_lowDonors {b : ℕ} (hb : b % M = R) : ¬ Row314LocalizedFootprints.LowDonors b := by
  rintro (called | inside | direct | virtual)
  · exact not_called hb called
  · exact not_interior hb inside
  · exact not_direct hb direct
  · exact not_virtual hb virtual

/-- **The residue class is never Floor.** -/
theorem not_floor_of_mod {b : ℕ} (hb : b % M = R) :
    ¬ Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors b := by
  rintro (low | ⟨t, h, -⟩ | ⟨t, h, -⟩)
  · exact not_lowDonors hb low
  · exact not_ray hb t h
  · exact not_image_ray hb t h

/-- The helper corollary, recovered from the residue alone. -/
theorem helper_not_floor (v : ℕ) :
    ¬ Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors (helper v) :=
  not_floor_of_mod (helper_mod29 v)

/-- **Sharpness in the power of 2.** The class `R mod 2^28·27` contains a `Floor` value. -/
theorem floor_witness_two : ∃ b, b % (2 ^ 28 * 27) = R ∧
    Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors b := by
  refine ⟨60903929401138, by unfold R; norm_num, Or.inl (Or.inl ?_)⟩
  obtain ⟨g, hg, hform⟩ : ∃ g ∈ Row314JointCheap.book729_212, g.form = sg := by
    decide +kernel
  refine ⟨sf, _, Row314FootCallerCheap.Paired.of729_212, g, hg, 3226805, ?_, ?_⟩
  · exact ⟨_, Row314FootRank.CompanionBook.of729_652, by decide +kernel⟩
  · rw [hform]; simp only [value, sg]

/-- **Sharpness in the power of 3.** Modulo `2^1154·9` every helper is congruent to a
`Floor` value on the 127 ray: keeping the whole 2-adic period but only `9` of the
`27` loses the obstruction. -/
theorem floor_witness_three : ∃ b, (∀ v, b % (2 ^ 1154 * 9) = helper v % (2 ^ 1154 * 9)) ∧
    Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors b := by
  refine ⟨Row314StratifiedPrice.parent (127 + 288 * 8014697589028211476115868449011337975763589470519756743074511635745015329151969565700868852134677248615838591652628227593872333476011007256717673940877005250693870269865473330282486841911351001035758020321361037492409367524737284242948243818405533865019794058817650128986219505385135109652684151344537876822490016555034749027225081105619926865482704), ?_, Or.inr (Or.inl ⟨8014697589028211476115868449011337975763589470519756743074511635745015329151969565700868852134677248615838591652628227593872333476011007256717673940877005250693870269865473330282486841911351001035758020321361037492409367524737284242948243818405533865019794058817650128986219505385135109652684151344537876822490016555034749027225081105619926865482704, rfl, ?_⟩)⟩
  · intro v
    have h : helper v = e0 + 2 ^ 1154 * 9 * (33 * v) := by unfold helper; ring
    rw [h, Nat.add_mul_mod_self_left]
    unfold e0 C0
    simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent]
    norm_num
  · exact ⟨_, Row314FootRank.CompanionBook.of729_54, by decide +kernel⟩

end CollatzConjecture.Row314Floor127ResidueNeverFloor
