import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints

/-!
# Guarded B15: no Shield off the classes 23, 26, 28 mod 32

`B t = 6582034 + 18874368 t` (tile (2,15)).  This extends `Row314B15ShieldTrap.no_shield`
(t ≡ 15 mod 16) to every `t` with `t % 32 ∉ {23, 26, 28}`, using the same method on the whole
line instead of the trap sub-line:

* no `DirectImages` ray and no `Transition` receipt meets the line (gcd residue test);
* of the carry gates of `Row314CarrySix.Book`, only nine meet it (n-fd6de1f00f, cell 14):
  five force `t % 32 ∈ {23, 26, 28}` and four force the carry source onto one of four fixed
  lines, none of which meets a CheapSix gate (Used tickets, carry gates, SixImages).
-/

namespace CollatzConjecture.GuardedB15ShieldOff
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

/-- `true` when `value f s` never equals `A + S k`: residues differ mod `gcd slope S`. -/
def miss (A S : ℕ) (f : Form) : Bool :=
  f.constant % Nat.gcd f.slope S != A % Nat.gcd f.slope S

theorem of_miss {A S : ℕ} {f : Form} (h : miss A S f = true) (s k : ℕ) :
    value f s ≠ A + S*k := by
  intro e
  have bad : f.constant % Nat.gcd f.slope S ≠ A % Nat.gcd f.slope S := by simpa [miss] using h
  have m1 : f.slope % Nat.gcd f.slope S = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _)
  have m2 : S % Nat.gcd f.slope S = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _)
  have same := congrArg (· % Nat.gcd f.slope S) e
  apply bad
  simpa [value, Nat.add_mod, Nat.mul_mod, m1, m2] using same

/-- The four carry-source lines forced on the whole B15 line. -/
def srcLines : List (ℕ × ℕ) :=
  [(1428826546, 2293235712), (131003077042, 165112971264), (15585533362, 36691771392),
    (120029313970, 495338913792)]

def srcOK (f : Form) : Bool := srcLines.all fun p => miss p.1 p.2 f

theorem used_src : ∀ rs, Row314TwoFamilyIndependentOne.Used rs →
    (rs.all fun r => srcOK r.gate.form) = true := by
  intro rs h; cases h <;> decide +kernel

theorem book_src : ∀ f gs, Row314CarrySix.Book f gs → (gs.all fun g => srcOK g.form) = true := by
  intro f gs h; cases h <;> decide +kernel

theorem of_src {f : Form} (h : srcOK f = true) {p} (hp : p ∈ srcLines) (s q : ℕ) :
    value f s ≠ p.1 + p.2*q :=
  of_miss (List.all_eq_true.mp h p hp) s q

/-- No CheapSix helper on the four forced source lines. -/
theorem cheap_src (p : ℕ × ℕ) (hp : p ∈ srcLines) (q : ℕ) : ¬ CheapSix (p.1 + p.2*q) := by
  generalize hc : p.1 + p.2*q = c
  rintro (⟨_, rs, hu, r, hr, s, he⟩ | ⟨_, a, f, gs, hb, g, hg, s, _, he⟩ | hi)
  · subst hc
    exact of_src (List.all_eq_true.mp (used_src rs hu) r hr) hp s q he.symm
  · subst hc
    exact of_src (List.all_eq_true.mp (book_src f gs hb) g hg) hp s q he.symm
  · simp only [srcLines, List.mem_cons, List.not_mem_nil, or_false] at hp
    cases hi <;> rcases hp with rfl|rfl|rfl|rfl <;> dsimp only at hc <;> omega

/-- The nine (source form, carry gate) pairs meeting the B15 line. -/
def excs : List (Form × Form) :=
  [(⟨1152946,1119744⟩, ⟨5042987794,4897760256⟩),
   (⟨13184434,10077696⟩, ⟨21625767442,16529940864⟩),
   (⟨2056114,1119744⟩, ⟨15176431954,8264970432⟩),
   (⟨34187698,30233088⟩, ⟨6230707858,5509980288⟩),
   (⟨6258610,3359232⟩, ⟨182295228178,97844723712⟩),
   (⟨42892210,30233088⟩, ⟨370170687250,260919263232⟩),
   (⟨589442482,272097792⟩, ⟨274700106493714,126806761930752⟩),
   (⟨680141746,272097792⟩, ⟨316969027137298,126806761930752⟩),
   (⟨770841010,272097792⟩, ⟨359237947780882,126806761930752⟩)]

def lineOK (f g : Form) : Bool :=
  miss 6582034 18874368 g || excs.any fun p => p.1 == f && p.2 == g

theorem book_line : ∀ f gs, Row314CarrySix.Book f gs →
    (gs.all fun g => lineOK f g.form) = true := by
  intro f gs h; cases h <;> decide +kernel

theorem reg_line : ∀ f rs, Row314ConditionalInterior.Registered f rs →
    (rs.all fun r => miss 6582034 18874368 r.gate.form) = true := by
  intro f rs h; cases h <;> decide +kernel

theorem no_direct (t : ℕ) : ¬ Row314RepriceLower.DirectImages (6582034 + 18874368*t) := by
  intro h
  generalize he : 6582034 + 18874368*t = c at h
  cases h <;> omega

theorem no_transition (t b : ℕ) :
    ¬ Row314ConditionalInterior.Transition b (6582034 + 18874368*t) := by
  rintro ⟨_, f, rs, hr, r, hrs, s, _, hc⟩
  exact of_miss (List.all_eq_true.mp (reg_line f rs hr) r hrs) s t hc.symm

private theorem src_mem0 : ((1428826546:ℕ), (2293235712:ℕ)) ∈ srcLines := by simp [srcLines]
private theorem src_mem1 : ((131003077042:ℕ), (165112971264:ℕ)) ∈ srcLines := by simp [srcLines]
private theorem src_mem2 : ((15585533362:ℕ), (36691771392:ℕ)) ∈ srcLines := by simp [srcLines]
private theorem src_mem3 : ((120029313970:ℕ), (495338913792:ℕ)) ∈ srcLines := by simp [srcLines]

theorem no_edge (t : ℕ) (h23 : t % 32 ≠ 23) (h26 : t % 32 ≠ 26) (h28 : t % 32 ≠ 28)
    {b : ℕ} (cheap : CheapSix b) : ¬ Row314CarrySix.Edge b (6582034 + 18874368*t) := by
  rintro ⟨f, gs, hb, g, hg, s, hbs, hc⟩
  have ok := List.all_eq_true.mp (book_line f gs hb) g hg
  simp only [lineOK, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  rcases ok with ok | ⟨p, mem, e1, e2⟩
  · exact of_miss ok s t hc.symm
  simp only [excs, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [← e1] at hbs <;> rw [← e2] at hc <;>
    simp only [value] at hbs hc
  · have e : b = 1428826546 + 2293235712*(s/2048) := by omega
    exact cheap_src _ src_mem0 _ (e ▸ cheap)
  · have e : b = 131003077042 + 165112971264*(s/16384) := by omega
    exact cheap_src _ src_mem1 _ (e ▸ cheap)
  · have e : b = 15585533362 + 36691771392*(s/32768) := by omega
    exact cheap_src _ src_mem2 _ (e ▸ cheap)
  · have e : b = 120029313970 + 495338913792*(s/16384) := by omega
    exact cheap_src _ src_mem3 _ (e ▸ cheap)
  all_goals omega

/-- **Shield half, Guarded B15.** For `t % 32 ∉ {23, 26, 28}` the tile line
`B t = 6582034 + 18874368 t` is not `Shield`. -/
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

#print axioms no_shield_off
end CollatzConjecture.GuardedB15ShieldOff
