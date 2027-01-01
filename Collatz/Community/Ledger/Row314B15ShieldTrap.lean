import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints

/-! Guarded B15, Shield side on the trap branch.

For B(t)=6582034+18874368t and t%16=15 (this contains the whole permanent dyadic cut of
n-4c0878b833), `Row314TwoFamilyIndependentFootprints.Shield (B t)` fails.  Writing t=15+16k,
B t = 289697554+301989888k.  A gcd residue test shows that no DirectImages ray, no Registered
(Transition) receipt and no carry gate of `Row314CarrySix.Book` meets this line, except four
carry gates (b243_7[10], b2187_674[6], b243_203[4], b6561_858[12], zero based).  For each of
those the carry equation forces the source parameter into one class mod a power of two, and
the resulting source line meets no gate of the CheapSix catalogues (Used tickets, carry
gates, SixImages).  The remaining five B15 carries of n-fd6de1f00f lie on t%32 in
{23,26,28} and do not meet t%16=15 at all. -/

namespace CollatzConjecture.Row314B15ShieldTrap
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

/-- `true` when the progression `f` cannot meet `A + S*k`: residues differ mod gcd(slope, S). -/
def avoid (A S : ℕ) (f : Form) : Bool :=
  f.constant % Nat.gcd f.slope S != A % Nat.gcd f.slope S

theorem of_avoid {A S : ℕ} {f : Form} (h : avoid A S f = true) (s k : ℕ) :
    value f s ≠ A + S*k := by
  intro e
  have hne : f.constant % Nat.gcd f.slope S ≠ A % Nat.gcd f.slope S := by
    simpa [avoid] using h
  obtain ⟨u, hu⟩ := Nat.gcd_dvd_left f.slope S
  obtain ⟨v, hv⟩ := Nat.gcd_dvd_right f.slope S
  generalize Nat.gcd f.slope S = d at hne hu hv
  have h1 : value f s = f.constant + d*(u*s) := by unfold value; rw [hu]; ring
  have h2 : A + S*k = A + d*(v*k) := by rw [hv]; ring
  rw [h1, h2] at e
  apply hne
  have := congrArg (· % d) e
  simpa [Nat.add_mul_mod_self_left] using this

/-- The four source lines forced by the exceptional carries. -/
def cleanLines : List (ℕ × ℕ) := [(35827362226, 36691771392), (2112358732210, 2641807540224), (235736161714, 587068342272), (5073418451890, 7925422620672)]

def cleanOK (f : Form) : Bool := cleanLines.all fun p => avoid p.1 p.2 f

theorem used_clean : ∀ rs, Row314TwoFamilyIndependentOne.Used rs →
    (rs.all fun r => cleanOK r.gate.form) = true := by
  intro rs h; cases h <;> decide +kernel

theorem book_clean : ∀ f gs, Row314CarrySix.Book f gs → (gs.all fun g => cleanOK g.form) = true := by
  intro f gs h; cases h <;> decide +kernel

theorem of_clean {f : Form} (h : cleanOK f = true) {p} (hp : p ∈ cleanLines) (s q : ℕ) :
    value f s ≠ p.1 + p.2*q :=
  of_avoid (List.all_eq_true.mp h p hp) s q

/-- No CheapSix helper on the four forced source lines, at any parameter. -/
theorem cheap_clean (p : ℕ × ℕ) (hp : p ∈ cleanLines) (q : ℕ) : ¬ CheapSix (p.1 + p.2*q) := by
  generalize hc : p.1 + p.2*q = c
  rintro (⟨_, rs, hu, r, hr, s, he⟩ | ⟨_, a, f, gs, hb, g, hg, s, _, he⟩ | hi)
  · subst hc
    exact of_clean (List.all_eq_true.mp (used_clean rs hu) r hr) hp s q he.symm
  · subst hc
    exact of_clean (List.all_eq_true.mp (book_clean f gs hb) g hg) hp s q he.symm
  · simp only [cleanLines, List.mem_cons, List.not_mem_nil, or_false] at hp
    cases hi <;> rcases hp with rfl|rfl|rfl|rfl <;> dsimp only at hc <;> omega

/-- The exceptional (source, carry gate) pairs. -/
def exc (f g : Form) : Bool :=
  (f.constant == 1152946 && f.slope == 1119744 && g.constant == 5042987794 && g.slope == 4897760256) ||
  (f.constant == 13184434 && f.slope == 10077696 && g.constant == 21625767442 && g.slope == 16529940864) ||
  (f.constant == 2056114 && f.slope == 1119744 && g.constant == 15176431954 && g.slope == 8264970432) ||
  (f.constant == 34187698 && f.slope == 30233088 && g.constant == 6230707858 && g.slope == 5509980288)

def shieldOK (f g : Form) : Bool := avoid 289697554 301989888 g || exc f g

theorem book_target : ∀ f gs, Row314CarrySix.Book f gs →
    (gs.all fun g => shieldOK f g.form) = true := by
  intro f gs h; cases h <;> decide +kernel

theorem reg_target : ∀ f rs, Row314ConditionalInterior.Registered f rs →
    (rs.all fun r => avoid 289697554 301989888 r.gate.form) = true := by
  intro f rs h; cases h <;> decide +kernel

theorem no_direct (k : ℕ) : ¬ Row314RepriceLower.DirectImages (289697554 + 301989888*k) := by
  intro h
  generalize he : 289697554 + 301989888*k = c at h
  cases h <;> omega

theorem no_transition (k b : ℕ) : ¬ Row314ConditionalInterior.Transition b (289697554 + 301989888*k) := by
  rintro ⟨_, f, rs, hr, r, hrs, s, _, hc⟩
  exact of_avoid (List.all_eq_true.mp (reg_target f rs hr) r hrs) s k hc.symm

theorem no_edge (k : ℕ) {b : ℕ} (cheap : CheapSix b) :
    ¬ Row314CarrySix.Edge b (289697554 + 301989888*k) := by
  rintro ⟨f, gs, hb, g, hg, s, hbs, hc⟩
  have ok := List.all_eq_true.mp (book_target f gs hb) g hg
  simp only [shieldOK, Bool.or_eq_true] at ok
  rcases ok with ok | ok
  · exact of_avoid ok s k hc.symm
  simp only [exc, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  rcases ok with ((⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · -- b243_7[10]: source line 35827362226+36691771392*q
    simp only [value, h1, h2, h3, h4] at hbs hc
    have hb : b = 35827362226 + 36691771392*(s/32768) := by omega
    subst hb
    exact cheap_clean (35827362226, 36691771392) (by simp [cleanLines]) _ cheap
  · -- b2187_674[6]: source line 2112358732210+2641807540224*q
    simp only [value, h1, h2, h3, h4] at hbs hc
    have hb : b = 2112358732210 + 2641807540224*(s/262144) := by omega
    subst hb
    exact cheap_clean (2112358732210, 2641807540224) (by simp [cleanLines]) _ cheap
  · -- b243_203[4]: source line 235736161714+587068342272*q
    simp only [value, h1, h2, h3, h4] at hbs hc
    have hb : b = 235736161714 + 587068342272*(s/524288) := by omega
    subst hb
    exact cheap_clean (235736161714, 587068342272) (by simp [cleanLines]) _ cheap
  · -- b6561_858[12]: source line 5073418451890+7925422620672*q
    simp only [value, h1, h2, h3, h4] at hbs hc
    have hb : b = 5073418451890 + 7925422620672*(s/262144) := by omega
    subst hb
    exact cheap_clean (5073418451890, 7925422620672) (by simp [cleanLines]) _ cheap

theorem no_shield_line (k : ℕ) : ¬ Shield (289697554 + 301989888*k) := by
  intro h
  generalize he : 289697554 + 301989888*k = c at h
  cases h with
  | seed _ src =>
    subst he
    rcases src with d | ⟨b, cheap, edge⟩
    · exact no_direct k d
    · exact no_edge k cheap edge
  | next _ tr =>
    subst he
    exact no_transition k _ tr

/-- **Shield half on the trap branch.** On tile B15, for t ≡ 15 (mod 16), the parent
B(t)=6582034+18874368t is not `Shield`, so the Residual branch of the original Callback
(which needs `Shield (parent h)` by Tight) is unavailable there. -/
theorem no_shield (t : ℕ) (ht : t % 16 = 15) : ¬ Shield (6582034 + 18874368*t) := by
  have e : 6582034 + 18874368*t = 289697554 + 301989888*(t/16) := by omega
  rw [e]
  exact no_shield_line _

#print axioms cheap_clean
#print axioms no_shield
end CollatzConjecture.Row314B15ShieldTrap
