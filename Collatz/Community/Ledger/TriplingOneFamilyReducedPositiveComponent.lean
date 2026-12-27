import Mathlib.Tactic

/-!
Reduced ordinary-word arithmetic for the mixed seed x(f)=4*2^r*f-1,
with dyadic f=0 and ternary f=17.  This does not import a price predicate.
The mixed-fork/first-contact framework is due to the existing
TriplingMixedFork and TriplingPositiveGermComparison development; the
integer-boundary and affordable-anchor interface below is explicit.
-/
namespace CollatzConjecture.OneFamilyReducedPositiveComponent

def oddStep (x : ℚ) : ℚ := (3*x+1)/2
def invOdd (x : ℚ) : ℚ := (2*x-1)/3
def twice (x : ℚ) : ℚ := 2*x

def rise : ℕ → ℚ → ℚ
  | 0, x => x
  | n+1, x => oddStep (rise n x)

/-- `true` is D (doubling), `false` is I (the odd inverse). -/
def undo : List Bool → ℚ → ℚ
  | [], x => x
  | b::w, x => undo w (if b then twice x else invOdd x)

theorem undo_mono (w : List Bool) {x y : ℚ} (h : x≤y) : undo w x≤undo w y := by
  induction w generalizing x y with
  | nil => exact h
  | cons b w ih =>
    cases b <;> simp only [undo, Bool.false_eq_true, ↓reduceIte]
    · apply ih; dsimp [invOdd]; linarith
    · apply ih; dsimp [twice]; linarith

theorem inv_rise (j : ℕ) (x : ℚ) : invOdd (rise (j+1) x)=rise j x := by
  simp only [rise, oddStep, invOdd]; ring

theorem twice_rise (j : ℕ) (x : ℚ) :
    rise j (3*x+1) ≤ twice (rise (j+1) x) := by
  induction j with
  | zero => dsimp [rise, twice, oddStep]; linarith
  | succ j ih =>
    simp only [rise, oddStep, twice] at ih ⊢
    linarith

/-- At the denominator-clearing boundary the all-I word is minimal; any D
raises the anchor from x to at least 3x+1. -/
theorem boundary_bounds (w : List Bool) {x : ℚ} (hx : 0≤x) :
    x ≤ undo w (rise w.length x) ∧
      (true∈w → 3*x+1 ≤ undo w (rise w.length x)) := by
  induction w generalizing x with
  | nil => simp [undo, rise]
  | cons b w ih =>
    cases b
    · simpa only [List.length_cons, undo, Bool.false_eq_true, ↓reduceIte,
        inv_rise, List.mem_cons, Bool.true_eq_false, false_or] using ih hx
    · have ha : 0≤3*x+1 := by linarith
      have low := (ih ha).1
      have mono := undo_mono w (twice_rise w.length x)
      have bound : 3*x+1 ≤ undo w (twice (rise (w.length+1) x)) := low.trans mono
      simp only [List.length_cons, undo, ↓reduceIte]
      exact ⟨by linarith, fun _ => bound⟩

theorem no_double_exact (w : List Bool) (x : ℚ) (hd : true∉w) :
    undo w (rise w.length x)=x := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have hn : true∉w := fun h => hd (List.mem_cons_of_mem _ h)
    cases b
    · simpa only [List.length_cons, undo, Bool.false_eq_true, ↓reduceIte, inv_rise]
        using ih hn
    · exact False.elim (hd (by simp))

def inverseFactor : List Bool → ℚ
  | [] => 1
  | b::w => (if b then 2 else 2/3)*inverseFactor w

theorem inverse_factor_bound (w : List Bool) :
    (2/3:ℚ)^w.length ≤ inverseFactor w := by
  induction w with
  | nil => simp [inverseFactor]
  | cons b w ih =>
    have hp : (0:ℚ)≤(2/3:ℚ)^w.length := by positivity
    cases b <;> simp only [inverseFactor, List.length_cons, pow_succ,
      Bool.false_eq_true, ↓reduceIte]
    · linarith
    · linarith

/-- Fewer inverse letters than forward odd letters leave slope at least 6
in the original f coordinate, at every nonnegative tower scale. -/
theorem surplus_slope (r j : ℕ) (w : List Bool) (short : w.length<j) :
    (6:ℚ) ≤ 4*2^r*(3/2)^j*inverseFactor w := by
  obtain ⟨d,hd⟩ : ∃ d, j=w.length+(d+1) := ⟨j-w.length-1,by omega⟩
  have fb := inverse_factor_bound w
  have mono := mul_le_mul_of_nonneg_left fb (by positivity : (0:ℚ)≤4*2^r*(3/2)^j)
  have cancel : (3/2:ℚ)^w.length*(2/3:ℚ)^w.length=1 := by
    rw [←mul_pow]; norm_num
  have eq : 4*(2:ℚ)^r*(3/2)^j*(2/3)^w.length = 4*2^r*(3/2)^(d+1) := by
    rw [hd,pow_add]
    calc
      (4:ℚ)*2^r*((3/2)^w.length*(3/2)^(d+1))*(2/3)^w.length =
          ((4:ℚ)*2^r*(3/2)^(d+1))*((3/2)^w.length*(2/3)^w.length) := by ring
      _ = _ := by rw [cancel]; ring
  have rp : (1:ℚ)≤2^r := one_le_pow₀ (by norm_num)
  have dp : (3/2:ℚ)≤(3/2)^(d+1) := calc
    (3/2:ℚ)=(3/2)^1 := by ring
    _≤_ := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [eq] at mono
  nlinarith

def shortcut (n : ℕ) : ℕ := if n%2=0 then n/2 else (3*n+1)/2
def orbit : ℕ → ℕ → ℕ
  | 0, n => n
  | j+1, n => orbit j (shortcut n)

def smallOrbit : List ℕ := [1,2,4,8]
def orbit89 : List ℕ := [89,134,67,101,152,76,38,19,29,44,22,11,17,26,13,20,10,5,8,4,2,1]
def tail89 : List ℕ := [101,152,76,38,19,29,44,22,11,17,26,13,20,10,5,8,4,2,1]

private theorem closed_small : ∀ n∈smallOrbit, shortcut n∈smallOrbit := by decide +kernel
private theorem closed89 : ∀ n∈orbit89, shortcut n∈orbit89 := by decide +kernel
private theorem closed_tail : ∀ n∈tail89, shortcut n∈tail89 := by decide +kernel

theorem orbit_mem {L : List ℕ} (closed : ∀ n∈L, shortcut n∈L)
    (j : ℕ) {n : ℕ} (hn : n∈L) : orbit j n∈L := by
  induction j generalizing n with
  | zero => exact hn
  | succ j ih => exact ih (closed n hn)

theorem offered_orbit_bound {g j : ℕ} (hg : g=1 ∨ g=8 ∨ g=89) : orbit j g≤152 := by
  rcases hg with rfl|rfl|rfl
  · have h := orbit_mem closed_small j (by decide : 1∈smallOrbit)
    have hs : ∀ n∈smallOrbit, n≤152 := by decide +kernel
    exact hs _ h
  · have h := orbit_mem closed_small j (by decide : 8∈smallOrbit)
    have hs : ∀ n∈smallOrbit, n≤152 := by decide +kernel
    exact hs _ h
  · have h := orbit_mem closed89 j (by decide : 89∈orbit89)
    have hs : ∀ n∈orbit89, n≤152 := by decide +kernel
    exact hs _ h

theorem offered_orbit_ne_135 {g j : ℕ} (hg : g=1 ∨ g=8 ∨ g=89) : orbit j g≠135 := by
  rcases hg with rfl|rfl|rfl
  · exact fun e => (by decide : 135∉smallOrbit) (e ▸ orbit_mem closed_small j (by decide : 1∈smallOrbit))
  · exact fun e => (by decide : 135∉smallOrbit) (e ▸ orbit_mem closed_small j (by decide : 8∈smallOrbit))
  · exact fun e => (by decide : 135∉orbit89) (e ▸ orbit_mem closed89 j (by decide : 89∈orbit89))

theorem orbit89_eq67_iff (j : ℕ) : orbit j 89=67 ↔ j=2 := by
  cases j with
  | zero => norm_num [orbit]
  | succ j =>
    cases j with
    | zero => norm_num [orbit, shortcut]
    | succ j =>
      cases j with
      | zero => norm_num [orbit, shortcut]
      | succ j =>
        have h := orbit_mem closed_tail j (by decide : 101∈tail89)
        have ne : orbit j 101≠67 := fun e => (by decide : 67∉tail89) (e ▸ h)
        simpa [orbit, shortcut] using ne

theorem offered_hit67 {g j : ℕ} (hg : g=1 ∨ g=8 ∨ g=89)
    (hit : orbit j g=67) : g=89 ∧ j=2 := by
  rcases hg with rfl|rfl|rfl
  · have h := orbit_mem closed_small j (by decide : 1∈smallOrbit)
    exact False.elim ((by decide : 67∉smallOrbit) (hit ▸ h))
  · have h := orbit_mem closed_small j (by decide : 8∈smallOrbit)
    exact False.elim ((by decide : 67∉smallOrbit) (hit ▸ h))
  · exact ⟨rfl, (orbit89_eq67_iff j).mp hit⟩

/-- The reduced contact theorem. The integer boundary and later orbit are the
explicit bridge premises supplied by the ordinary mixed-germ model. -/
theorem unique_reduced_contact (r : ℕ) (w : List Bool) {b g j : ℕ}
    (integer_boundary : (b:ℚ)=undo w (rise w.length (68*2^r-1)))
    (later : orbit j g=b) (gate : g=1 ∨ g=8 ∨ g=89) :
    r=0 ∧ true∉w ∧ b=67 ∧ g=89 ∧ j=2 := by
  have powpos : (1:ℚ)≤2^r := one_le_pow₀ (by norm_num)
  have anchorpos : (0:ℚ)≤68*2^r-1 := by linarith
  have bounds := boundary_bounds w anchorpos
  rw [←integer_boundary] at bounds
  have cap : b≤152 := later ▸ offered_orbit_bound gate
  have capQ : (b:ℚ)≤152 := by exact_mod_cast cap
  have noD : true∉w := by intro hd; have h := bounds.2 hd; nlinarith
  have equal : (b:ℚ)=68*2^r-1 := integer_boundary.trans (no_double_exact w _ noD)
  have rsmall : r≤1 := by
    by_contra! h
    have hp : (4:ℚ)≤2^r := calc
      (4:ℚ)=2^2 := by norm_num
      _≤2^r := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  have rz : r=0 := by
    rcases (show r=0 ∨ r=1 by omega) with h|h
    · exact h
    · have be : b=135 := by rw [h] at equal; norm_num at equal; exact_mod_cast equal
      exact False.elim (offered_orbit_ne_135 gate (later.trans be))
  have be : b=67 := by rw [rz] at equal; norm_num at equal; exact_mod_cast equal
  obtain ⟨ge,je⟩ := offered_hit67 gate (later.trans be)
  exact ⟨rz,noD,be,ge,je⟩

theorem surviving_gate_is_original (f : ℚ) :
    invOdd (twice (4*f-1))=9*((16*f-2)/27)-1 := by
  dsimp [invOdd, twice]; ring

theorem two_inverse_letters (b c : Bool) :
    undo [b,c] 67=89 ↔ b=true ∧ c=false := by
  cases b <;> cases c <;> norm_num [undo, twice, invOdd]

theorem literal_A (x : ℚ) : invOdd (twice (twice (oddStep x)))=4*x+1 := by
  dsimp [invOdd, twice, oddStep]; ring

theorem literal_J (x : ℚ) : invOdd ((oddStep x)/2/2)=(x-1)/4 := by
  dsimp [invOdd, oddStep]; ring

#print axioms boundary_bounds
#print axioms surplus_slope
#print axioms unique_reduced_contact
#print axioms surviving_gate_is_original
end CollatzConjecture.OneFamilyReducedPositiveComponent
