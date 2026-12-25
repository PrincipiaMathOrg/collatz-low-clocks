import Collatz.Community.Ledger.Row314B15ShieldTrap

/-! Guarded B15, the full Shield half off t%32 ∈ {23,26,28}.

For B(t)=6582034+18874368t, `Row314TwoFamilyIndependentFootprints.Shield (B t)` fails whenever
t%32 ∉ {23,26,28}.  A gcd residue test (`Row314B15ShieldTrap.of_avoid`) shows that no
DirectImages ray and no Registered (Transition) receipt meets the B15 line, and that exactly
nine carry gates of `Row314CarrySix.Book` do (n-fd6de1f00f, cell 14, zero-based indices):
* b729_629[20], b6561_2747[21], b59049_9819[3], b59049_29502[3], b59049_49185[3] force
  t%32 = 26, 28, 23, 23, 23 by congruence alone;
* b243_7[10], b2187_674[6], b243_203[4], b6561_858[12] force the carry source onto one
  progression each, and these four progressions meet no gate of the CheapSix catalogues
  (Used tickets, carry gates, SixImages). -/

namespace CollatzConjecture.Row314B15ShieldOff
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open Row314B15ShieldTrap (avoid of_avoid)

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

/-- The four source progressions forced by the odd-modulus carries on the whole tile. -/
def cleanLines : List (ℕ × ℕ) := [(1428826546, 2293235712), (131003077042, 165112971264), (15585533362, 36691771392), (120029313970, 495338913792)]

def cleanOK (f : Form) : Bool := cleanLines.all fun p => avoid p.1 p.2 f

theorem used_clean : ∀ rs, Row314TwoFamilyIndependentOne.Used rs →
    (rs.all fun r => cleanOK r.gate.form) = true := by
  intro rs h; cases h <;> decide +kernel

theorem book_clean : ∀ f gs, Row314CarrySix.Book f gs → (gs.all fun g => cleanOK g.form) = true := by
  intro f gs h; cases h <;> decide +kernel

theorem of_clean {f : Form} (h : cleanOK f = true) {p} (hp : p ∈ cleanLines) (s q : ℕ) :
    value f s ≠ p.1 + p.2*q :=
  of_avoid (List.all_eq_true.mp h p hp) s q

/-- No CheapSix helper on the four forced source progressions, at any parameter. -/
theorem cheap_clean (p : ℕ × ℕ) (hp : p ∈ cleanLines) (q : ℕ) : ¬ CheapSix (p.1 + p.2*q) := by
  generalize hc : p.1 + p.2*q = c
  rintro (⟨_, rs, hu, r, hr, s, he⟩ | ⟨_, a, f, gs, hb, g, hg, s, _, he⟩ | hi)
  · subst hc
    exact of_clean (List.all_eq_true.mp (used_clean rs hu) r hr) hp s q he.symm
  · subst hc
    exact of_clean (List.all_eq_true.mp (book_clean f gs hb) g hg) hp s q he.symm
  · simp only [cleanLines, List.mem_cons, List.not_mem_nil, or_false] at hp
    cases hi <;> rcases hp with rfl|rfl|rfl|rfl <;> dsimp only at hc <;> omega

/-- The nine (source, carry gate) pairs that meet the B15 line. -/
def exc (f g : Form) : Bool :=
  (f.constant == 1152946 && (f.slope == 1119744 && (g.constant == 5042987794 && g.slope == 4897760256))) ||
  ((f.constant == 6258610 && (f.slope == 3359232 && (g.constant == 182295228178 && g.slope == 97844723712))) ||
  ((f.constant == 13184434 && (f.slope == 10077696 && (g.constant == 21625767442 && g.slope == 16529940864))) ||
  ((f.constant == 42892210 && (f.slope == 30233088 && (g.constant == 370170687250 && g.slope == 260919263232))) ||
  ((f.constant == 2056114 && (f.slope == 1119744 && (g.constant == 15176431954 && g.slope == 8264970432))) ||
  ((f.constant == 34187698 && (f.slope == 30233088 && (g.constant == 6230707858 && g.slope == 5509980288))) ||
  ((f.constant == 589442482 && (f.slope == 272097792 && (g.constant == 274700106493714 && g.slope == 126806761930752))) ||
  ((f.constant == 680141746 && (f.slope == 272097792 && (g.constant == 316969027137298 && g.slope == 126806761930752))) ||
  ((f.constant == 770841010 && (f.slope == 272097792 && (g.constant == 359237947780882 && g.slope == 126806761930752)))))))))))

def shieldOK (f g : Form) : Bool := avoid 6582034 18874368 g || exc f g

theorem book_target : ∀ f gs, Row314CarrySix.Book f gs →
    (gs.all fun g => shieldOK f g.form) = true := by
  intro f gs h; cases h <;> decide +kernel

theorem reg_target : ∀ f rs, Row314ConditionalInterior.Registered f rs →
    (rs.all fun r => avoid 6582034 18874368 r.gate.form) = true := by
  intro f rs h; cases h <;> decide +kernel

theorem no_direct (t : ℕ) : ¬ Row314RepriceLower.DirectImages (6582034 + 18874368*t) := by
  intro h
  generalize he : 6582034 + 18874368*t = c at h
  cases h <;> omega

theorem no_transition (t b : ℕ) : ¬ Row314ConditionalInterior.Transition b (6582034 + 18874368*t) := by
  rintro ⟨_, f, rs, hr, r, hrs, s, _, hc⟩
  exact of_avoid (List.all_eq_true.mp (reg_target f rs hr) r hrs) s t hc.symm

theorem no_edge (t : ℕ) (h23 : t % 32 ≠ 23) (h26 : t % 32 ≠ 26) (h28 : t % 32 ≠ 28)
    {b : ℕ} (cheap : CheapSix b) : ¬ Row314CarrySix.Edge b (6582034 + 18874368*t) := by
  rintro ⟨f, gs, hb, g, hg, s, hbs, hc⟩
  have ok := List.all_eq_true.mp (book_target f gs hb) g hg
  simp only [shieldOK, Bool.or_eq_true] at ok
  rcases ok with ok | ok
  · exact of_avoid ok s t hc.symm
  simp only [exc, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  rcases ok with ⟨h1, h2, h3, h4⟩|⟨h1, h2, h3, h4⟩|⟨h1, h2, h3, h4⟩|⟨h1, h2, h3, h4⟩|⟨h1, h2, h3, h4⟩|⟨h1, h2, h3, h4⟩|⟨h1, h2, h3, h4⟩|⟨h1, h2, h3, h4⟩|⟨h1, h2, h3, h4⟩
  · -- b243_7[10]: source forced onto 1428826546+2293235712*q
    simp only [value, h1, h2, h3, h4] at hbs hc
    have hb : b = 1428826546 + 2293235712*(s/2048) := by omega
    subst hb
    exact cheap_clean (1428826546, 2293235712) (by simp [cleanLines]) _ cheap
  · -- b729_629[20]: forces t ≡ 4474 mod 5184, so t%32 = 26
    simp only [value, h3, h4] at hc
    omega
  · -- b2187_674[6]: source forced onto 131003077042+165112971264*q
    simp only [value, h1, h2, h3, h4] at hbs hc
    have hb : b = 131003077042 + 165112971264*(s/16384) := by omega
    subst hb
    exact cheap_clean (131003077042, 165112971264) (by simp [cleanLines]) _ cheap
  · -- b6561_2747[21]: forces t ≡ 5788 mod 13824, so t%32 = 28
    simp only [value, h3, h4] at hc
    omega
  · -- b243_203[4]: source forced onto 15585533362+36691771392*q
    simp only [value, h1, h2, h3, h4] at hbs hc
    have hb : b = 15585533362 + 36691771392*(s/32768) := by omega
    subst hb
    exact cheap_clean (15585533362, 36691771392) (by simp [cleanLines]) _ cheap
  · -- b6561_858[12]: source forced onto 120029313970+495338913792*q
    simp only [value, h1, h2, h3, h4] at hbs hc
    have hb : b = 120029313970 + 495338913792*(s/16384) := by omega
    subst hb
    exact cheap_clean (120029313970, 495338913792) (by simp [cleanLines]) _ cheap
  · -- b59049_9819[3]: forces t ≡ 1117207 mod 6718464, so t%32 = 23
    simp only [value, h3, h4] at hc
    omega
  · -- b59049_29502[3]: forces t ≡ 3356695 mod 6718464, so t%32 = 23
    simp only [value, h3, h4] at hc
    omega
  · -- b59049_49185[3]: forces t ≡ 5596183 mod 6718464, so t%32 = 23
    simp only [value, h3, h4] at hc
    omega

/-- **Shield half of Guarded B15.** For t%32 ∉ {23,26,28}, the parent
B(t)=6582034+18874368t is not `Shield`, so the Residual branch of the original Callback
(Tight needs `Shield (parent h)`) is unavailable there. -/
theorem no_shield_off (t : ℕ) (h23 : t % 32 ≠ 23) (h26 : t % 32 ≠ 26) (h28 : t % 32 ≠ 28) :
    ¬ Shield (6582034 + 18874368*t) := by
  intro h
  generalize he : 6582034 + 18874368*t = c at h
  cases h with
  | seed _ src =>
    subst he
    rcases src with d | ⟨b, cheap, edge⟩
    · exact no_direct t d
    · exact no_edge t h23 h26 h28 cheap edge
  | next _ tr =>
    subst he
    exact no_transition t _ tr

#print axioms cheap_clean
#print axioms no_shield_off
end CollatzConjecture.Row314B15ShieldOff
