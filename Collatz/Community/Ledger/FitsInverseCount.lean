import Collatz.Community.Ledger.SparseCylinderFitsCount
import Collatz.Ledger.SignedShortcutClock

/-!
# Counting direct contacts by inverse odd depth

For arbitrary starts, at least ℓ odd departures and at most b even
departures give at most (ℓ+b choose ℓ) endpoint residues modulo 3^ℓ.
The recursion reads a shortcut word backwards until the ℓ-th odd
departure. At depth zero it forgets all earlier departures.
-/

namespace CollatzConjecture.FitsInverseCount

open Function SparseCylinderFitsCount

set_option maxHeartbeats 700000

private theorem odds_last (j y : ℕ) :
    shortcutOddCount (j+1) y =
      shortcutOddCount j y + if Even (shortcutStep^[j] y) then 0 else 1 := by
  rw [shortcutOddCount_add]
  simp [shortcutOddCount]

private theorem halve_mod (l : ℕ) :
    ∃ f : ℕ → ℕ, ∀ x a : ℕ, a ≡ 2*x [MOD 3^(l+1)] → f a = x % 3^(l+1) := by
  have ht : 1 < (3 : ℕ)^(l+1) := Nat.one_lt_pow (by omega) (by decide)
  have cop := (show Nat.Coprime 2 3 by decide).pow_right (l+1)
  obtain ⟨u, _, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop ht
  have eq : u*2 ≡ 1 [MOD 3^(l+1)] := by
    unfold Nat.ModEq
    rw [Nat.mul_comm u, hu, Nat.mod_eq_of_lt ht]
  refine ⟨fun a => u*a % 3^(l+1), ?_⟩
  intro x a ha
  have w := ha.mul_left u
  rw [← Nat.mul_assoc] at w
  have v := w.trans (eq.mul_right x)
  rw [one_mul] at v
  exact v

private theorem scale_mod {m : ℕ} (hm : 0 < m) (q a c : ℕ) :
    m*a ≡ m*c [MOD m*q] ↔ a ≡ c [MOD q] := by
  unfold Nat.ModEq
  rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
  exact ⟨Nat.eq_of_mul_eq_mul_left hm, congrArg (m * ·)⟩

def Covers (l b : ℕ) : Prop :=
  ∃ A : Finset ℕ, A.card ≤ (l+b).choose l ∧
    ∀ j y, l ≤ shortcutOddCount j y → j ≤ shortcutOddCount j y + b →
      shortcutStep^[j] y % 3^l ∈ A

private theorem cover_step (l b : ℕ) (odd : Covers l b)
    (even : ∃ E : Finset ℕ, E.card ≤ (l+b).choose (l+1) ∧
      ∀ j y, l+1 ≤ shortcutOddCount j y → j+1 ≤ shortcutOddCount j y + b →
        shortcutStep^[j] y % 3^(l+1) ∈ E) :
    Covers (l+1) b := by
  obtain ⟨A, sizeA, memA⟩ := odd
  obtain ⟨E, sizeE, memE⟩ := even
  obtain ⟨f, hf⟩ := halve_mod l
  let g := fun x => f (3*x+1)
  refine ⟨A.image g ∪ E.image f, ?_, ?_⟩
  · calc
      _ ≤ (A.image g).card + (E.image f).card := Finset.card_union_le _ _
      _ ≤ A.card + E.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ (l+b).choose l + (l+b).choose (l+1) := Nat.add_le_add sizeA sizeE
      _ = _ := by rw [show l+1+b = l+b+1 by omega, Nat.choose_succ_succ]
  intro j y hi hb
  cases j with
  | zero => simp [shortcutOddCount] at hi
  | succ j =>
    let x := shortcutStep^[j] y
    rw [odds_last] at hi hb
    rw [iterate_succ_apply']
    change shortcutStep x % 3^(l+1) ∈ _
    by_cases h : Even x
    · rw [ite_eq_left h] at hi hb
      apply Finset.mem_union.mpr
      right
      refine Finset.mem_image.mpr ⟨x % 3^(l+1), memE j y (by omega) (by omega), ?_⟩
      have eq : 2*shortcutStep x = x := by
        rw [shortcutStep, ite_eq_left h]
        rw [Nat.even_iff] at h
        omega
      apply hf (shortcutStep x)
      rw [eq]
      exact Nat.mod_mod _ _
    · rw [ite_eq_right h] at hi hb
      apply Finset.mem_union.mpr
      left
      refine Finset.mem_image.mpr ⟨x % 3^l, memA j y (by omega) (by omega), ?_⟩
      have eq : 2*shortcutStep x = 3*x+1 := by
        rw [shortcutStep, ite_eq_right h]
        rw [Nat.even_iff] at h
        omega
      apply hf (shortcutStep x)
      rw [eq]
      have hs : 3*(x % 3^l) ≡ 3*x [MOD 3^(l+1)] := by
        rw [pow_succ', scale_mod (by decide : 0 < (3 : ℕ))]
        exact Nat.mod_mod _ _
      exact hs.add_right 1

/-- All possible endpoint residues, with no bound on the number of earlier odds. -/
theorem endpoint_cover (l b : ℕ) : Covers l b := by
  induction l generalizing b with
  | zero =>
    refine ⟨{0}, by simp, ?_⟩
    intro j y _ _
    simp [Nat.mod_one]
  | succ l ih =>
    induction b with
    | zero =>
      apply cover_step l 0 (ih 0)
      refine ⟨∅, by simp, ?_⟩
      intro j y _ hb
      have := shortcutOddCount_le j y
      omega
    | succ b prev =>
      apply cover_step l (b+1) (ih (b+1))
      obtain ⟨E, hE, mem⟩ := prev
      refine ⟨E, by rw [show l+(b+1) = l+1+b by omega]; exact hE, ?_⟩
      intro j y hi hb
      exact mem j y hi (by omega)

/-- Removing the fixed five ternary digits of the target recovers exactly the cell. -/
theorem target_mod_iff (d a c : ℕ) :
    972*a+67 ≡ 972*c+67 [MOD 3^(d+5)] ↔ a ≡ c [MOD 3^d] := by
  have step : 3^(d+5) = 243 * (3 : ℕ)^d := by rw [pow_add, Nat.mul_comm]; rfl
  rw [step, show 972*a+67 = 67+243*(4*a) by omega,
    show 972*c+67 = 67+243*(4*c) by omega]
  constructor
  · intro h
    have h' := Nat.ModEq.add_left_cancel' 67 h
    have v := (scale_mod (by decide : 0 < 243) (3^d) (4*a) (4*c)).mp h'
    exact Nat.ModEq.cancel_left_of_coprime
      ((by decide : Nat.Coprime 3 4).pow_left d) v
  · intro h
    exact ((scale_mod (by decide : 0 < 243) (3^d) (4*a) (4*c)).mpr (h.mul_left 4)).add_left 67

private theorem word_mod {j x y : ℕ}
    (same : ∀ i < j, Even (shortcutStep^[i] x) ↔ Even (shortcutStep^[i] y)) :
    shortcutStep^[j] x ≡ shortcutStep^[j] y [MOD 3^shortcutOddCount j x] := by
  induction j with
  | zero => simp [shortcutOddCount, Nat.ModEq, Nat.mod_one]
  | succ j ih =>
    have prior := ih (fun i h => same i (by omega))
    have last := same j (by omega)
    rw [odds_last, iterate_succ_apply', iterate_succ_apply']
    by_cases h : Even (shortcutStep^[j] x)
    · have h' := last.mp h
      have double (v : ℕ) (hv : Even v) : 2*shortcutStep v = v := by
        rw [shortcutStep, ite_eq_left hv]
        rw [Nat.even_iff] at hv
        omega
      rw [ite_eq_left h, Nat.add_zero]
      apply Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 2).pow_left _)
      rw [double _ h, double _ h']
      exact prior
    · have h' : ¬ Even (shortcutStep^[j] y) := fun hy => h (last.mpr hy)
      have double (v : ℕ) (hv : ¬ Even v) : 2*shortcutStep v = 3*v+1 := by
        rw [shortcutStep, ite_eq_right hv]
        rw [Nat.even_iff] at hv
        omega
      rw [ite_eq_right h]
      apply Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 2).pow_left _)
      rw [double _ h, double _ h', pow_succ']
      exact ((scale_mod (by decide : 0 < 3) _ _ _).mpr prior).add_right 1

/-- A single legal inverse prefix through d+5 odd inversions, represented
by the forward parities of its two realizations, fixes at most one cell. -/
theorem inverse_word_cell {d k k' j x y : ℕ}
    (left : shortcutStep^[j] x = 972*k+67) (right : shortcutStep^[j] y = 972*k'+67)
    (same : ∀ i < j, Even (shortcutStep^[i] x) ↔ Even (shortcutStep^[i] y))
    (many : d+5 ≤ shortcutOddCount j x) :
    k ≡ k' [MOD 3^d] := by
  have eq := word_mod same
  rw [left, right] at eq
  have div := Nat.pow_dvd_pow 3 many
  apply (target_mod_iff d k k').mp
  unfold Nat.ModEq at eq ⊢
  rw [← Nat.mod_mod_of_dvd (972*k+67) div, eq, Nat.mod_mod_of_dvd _ div]

/-- The exact direct price test of n-7d66d7a19f. -/
def PriceTest : Prop :=
  ∀ {N k j y : ℕ}, Fits N k → shortcutStep^[j] y = 972*k+67 →
    shortcutOddCount j y ≤ N+5 →
    (196609*y ≤ 10+144*k ↔ 5308443*2^j ≤ 4*shortcutSlope j y)

private theorem height {N k j y : ℕ} (fit : Fits N k)
    (depth : shortcutOddCount j y ≤ N+5) :
    (4*shortcutSlope j y+3)*shortcutSlope j y < 972*k+67 := by
  let s := shortcutSlope j y
  have pos : 0 < s := shortcutSlope_pos j y
  have sm : s ≤ 2^(2*(N+5)) := by
    unfold s
    rw [shortcutSlope_eq_three_pow, pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) depth).trans
      (Nat.pow_le_pow_left (by decide) _)
  have sq : 8*(s*s) ≤ 17+243*k := by
    calc
      _ ≤ 2^3 * (2^(2*(N+5))*2^(2*(N+5))) :=
        Nat.mul_le_mul_left 8 (Nat.mul_le_mul sm sm)
      _ = 2^(3+(2*(N+5)+2*(N+5))) := by rw [← pow_add, ← pow_add]
      _ ≤ 2^(4*N+100) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := fit.2.1
  calc
    _ ≤ 8*s*s := Nat.mul_le_mul_right s (show 4*s+3 ≤ 8*s by omega)
    _ = 8*(s*s) := Nat.mul_assoc _ _ _
    _ ≤ 17+243*k := sq
    _ < _ := by omega

private theorem lower_bound {j y m : ℕ} (hit : shortcutStep^[j] y = m) :
    2^j*m ≤ shortcutSlope j y*y + 2^j*shortcutSlope j y := by
  let s := shortcutSlope j y
  let r := 2^j
  have quo : m / s = y / r := by rw [← hit]; exact shortcutIterate_div_slope j y
  have dm := Nat.mod_add_div m s
  rw [quo] at dm
  calc
    _ = r*(m%s) + s*(r*(y/r)) := by
      change r*m = _
      calc
        _ = r*(m%s + s*(y/r)) := congrArg (r * ·) dm.symm
        _ = _ := by ring
    _ ≤ r*s + s*y := Nat.add_le_add
      (Nat.mul_le_mul_left r (Nat.mod_lt m (shortcutSlope_pos j y)).le)
      (Nat.mul_le_mul_left s (Nat.mul_div_le y r))
    _ = _ := Nat.add_comm _ _

private theorem compare_fee {s r m B y : ℕ} (sp : 0<s) (eq : 27*B = 4*m+2)
    (large : (4*s+3)*s < m) (lo : r*m ≤ s*y + r*s) (hi : s*y ≤ r*m) :
    196609*y ≤ B ↔ 5308443*r ≤ 4*s := by
  constructor
  · intro paid
    have cross : 5308443*r*m ≤ s*(4*m+2) + 5308443*r*s := by
      rw [← eq]
      calc
        _ = 5308443*(r*m) := Nat.mul_assoc _ _ _
        _ ≤ 5308443*(s*y + r*s) := Nat.mul_le_mul_left _ lo
        _ = s*(27*(196609*y)) + 5308443*r*s := by ring
        _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left s (Nat.mul_le_mul_left 27 paid)) le_rfl
    by_contra hn
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show 4*s+1 ≤ 5308443*r by omega)
    have us : u*s ≤ u*m :=
      Nat.mul_le_mul_left u ((Nat.le_mul_of_pos_left s (by omega : 0 < 4*s+3)).trans large.le)
    rw [hu] at cross
    nlinarith only [cross, us, large]
  · intro fee
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 27*s by positivity)
    have fee' := Nat.mul_le_mul_right m fee
    have hi' := Nat.mul_le_mul_left 5308443 hi
    have eq' := congrArg (s * ·) eq
    nlinarith only [fee', hi', eq', sp]

theorem exact_price : PriceTest := by
  intro N k j y fit hit depth
  have hi := shortcutSlope_mul_le_shortcutIterate j y
  rw [hit] at hi
  exact compare_fee (shortcutSlope_pos j y) (by omega) (height fit depth)
    (lower_bound hit) hi

/-- The prescribed integer ceiling on doubling cost works at every earlier depth. -/
theorem clock_bound {N k j y b : ℕ} (fit : Fits N k)
    (hit : shortcutStep^[j] y = 972*k+67) (cash : 196609*y ≤ 10+144*k)
    (depth : shortcutOddCount j y ≤ N+5) (cap : 3^(N+5) ≤ 2^(N+5+b)) :
    j ≤ shortcutOddCount j y + b := by
  have fee := (exact_price fit hit depth).mp cash
  rw [shortcutSlope_eq_three_pow] at fee
  let i := shortcutOddCount j y
  have le : 2^j ≤ 3^i := by unfold i; omega
  have eq : i + (N+5-i) = N+5 := by unfold i; omega
  have bound : 2^(j+(N+5-i)) ≤ 2^(N+5+b) := by
    calc
      _ = 2^j * 2^(N+5-i) := pow_add _ _ _
      _ ≤ 3^i * 3^(N+5-i) := Nat.mul_le_mul le (Nat.pow_le_pow_left (by decide) _)
      _ = 3^(N+5) := by rw [← pow_add, eq]
      _ ≤ _ := cap
  by_contra hn
  have lt : N+5+b < j+(N+5-i) := by unfold i; omega
  exact (Nat.not_lt_of_ge bound) (Nat.pow_lt_pow_right (by decide) lt)

/-- A residue in C(1,11) having an actual Fits lift with a paid,
strictly deeper contact, capped only on odd departures. -/
def Deep (N d a : ℕ) : Prop :=
  a % 3^11 = 1 ∧ ∃ k j y : ℕ, k % 3^d = a ∧ Fits N k ∧ 0 < y ∧
    shortcutStep^[j] y = 972*k+67 ∧ 196609*y ≤ 10+144*k ∧
    d+5 < shortcutOddCount j y ∧ shortcutOddCount j y ≤ N+5

noncomputable def deepCells (N d : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (3^d)).filter (Deep N d)

private theorem mem_cell {a N d : ℕ} (h : a ∈ deepCells N d) : a < 3^d ∧ Deep N d a := by
  classical
  simpa only [deepCells, Finset.mem_filter, Finset.mem_range] using h

/-- The finite projection obstruction of n-ddcc7e23d5.
No uniform time bound on all inverse words is assumed. -/
theorem deep_card {N d b : ℕ} (cap : 3^(N+5) ≤ 2^(N+5+b)) :
    (deepCells N d).card ≤ (d+5+b).choose (d+5) := by
  classical
  obtain ⟨A, size, mem⟩ := endpoint_cover (d+5) b
  apply le_trans _ size
  refine Finset.card_le_card_of_injOn (fun a => (972*a+67) % 3^(d+5)) ?_ ?_
  · intro a ha
    obtain ⟨_, _, k, j, y, residue, fit, _, hit, cash, lo, hi⟩ :=
      mem_cell (show a ∈ deepCells N d from ha)
    have hm := mem j y lo.le (clock_bound fit hit cash hi cap)
    have ac : a ≡ k [MOD 3^d] := by rw [← residue]; exact Nat.mod_mod _ _
    have eq := (target_mod_iff d a k).mpr ac
    unfold Nat.ModEq at eq
    rw [hit, ← eq] at hm
    exact hm
  · intro a ha c hc h
    have al := (mem_cell (show a ∈ deepCells N d from ha)).1
    have cl := (mem_cell (show c ∈ deepCells N d from hc)).1
    have eq := (target_mod_iff d a c).mp h
    unfold Nat.ModEq at eq
    rwa [Nat.mod_eq_of_lt al, Nat.mod_eq_of_lt cl] at eq

private theorem parity_add (i j r q : ℕ) (hi : i < j) :
    Even (shortcutStep^[i] (r + 2^j*q)) ↔ Even (shortcutStep^[i] r) := by
  obtain ⟨u, hu⟩ := Nat.pow_dvd_pow 2 (show i+1 ≤ j from hi)
  rw [show 2^j*q = 2^i*(2*(u*q)) by rw [hu, pow_succ]; ring,
    shortcutIterate_add_pow,
    show shortcutSlope i r * (2 * (u*q)) = 2*(shortcutSlope i r*(u*q)) by ring,
    Nat.even_iff, Nat.even_iff]
  omega

/-- Transfer the actual word to any positive target with the right ternary digits.
The parity at every departure is retained, as well as the total odd count. -/
theorem transfer_word {j y m m' : ℕ} (hit : shortcutStep^[j] y = m)
    (addr : m ≡ m' [MOD shortcutSlope j y]) (pos : 0 < m') :
    ∃ z, 0 < z ∧ shortcutStep^[j] z = m' ∧
      shortcutOddCount j z = shortcutOddCount j y ∧
      ∀ i < j, (Even (shortcutStep^[i] z) ↔ Even (shortcutStep^[i] y)) := by
  let r := y % 2^j
  let s := shortcutSlope j y
  have rep : r + 2^j*(y/2^j) = y := Nat.mod_add_div _ _
  have sr : shortcutSlope j r = s := by
    have h := shortcutSlope_add_pow j r (y/2^j)
    rw [rep] at h
    exact h.symm
  have quo : m / s = y / 2^j := by rw [← hit]; exact shortcutIterate_div_slope j y
  have rem : shortcutStep^[j] r = m % s := by
    have h := shortcutIterate_add_pow j r (y/2^j)
    rw [rep, hit, sr, ← quo] at h
    exact Nat.add_right_cancel (h.symm.trans (Nat.mod_add_div m s).symm)
  let z := r + 2^j*(m'/s)
  have hit' : shortcutStep^[j] z = m' := by
    have eq : m % s = m' % s := addr
    unfold z
    rw [shortcutIterate_add_pow, sr, rem, eq, Nat.mod_add_div]
  refine ⟨z, ?_, hit', ?_, ?_⟩
  · have zero (n : ℕ) : shortcutStep^[n] 0 = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply, show shortcutStep 0 = 0 by decide, ih]
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, zero] at hit'
    omega
  · have hs : shortcutSlope j z = shortcutSlope j y :=
      (shortcutSlope_add_pow j r (m'/s)).trans sr
    rw [shortcutSlope_eq_three_pow, shortcutSlope_eq_three_pow] at hs
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · exact (Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < (3 : ℕ)) h)) hs
    · exact (Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < (3 : ℕ)) h)) hs.symm
  · intro i hi
    have p := parity_add i j r (y/2^j) hi
    rw [rep] at p
    exact (parity_add i j r (m'/s) hi).trans p.symm

/-- Every Fits lift in the cell inherits the same paid word at shallow depth. -/
theorem shallow_all {N d k k' j y : ℕ}
    (hd : d ≤ N) (fit : Fits N k) (lift : Fits N k') (address : k ≡ k' [MOD 3^d])
    (hit : shortcutStep^[j] y = 972*k+67) (cash : 196609*y ≤ 10+144*k)
    (shallow : shortcutOddCount j y ≤ d+5) :
    ∃ z, 0 < z ∧ shortcutStep^[j] z = 972*k'+67 ∧ 196609*z ≤ 10+144*k' ∧
      shortcutOddCount j z = shortcutOddCount j y ∧
      ∀ i < j, (Even (shortcutStep^[i] z) ↔ Even (shortcutStep^[i] y)) := by
  have fee := (exact_price fit hit (by omega)).mp cash
  have wide := (target_mod_iff d k k').mpr address
  have div : shortcutSlope j y ∣ 3^(d+5) := by
    rw [shortcutSlope_eq_three_pow]
    exact Nat.pow_dvd_pow 3 shallow
  have addr : 972*k+67 ≡ 972*k'+67 [MOD shortcutSlope j y] := by
    unfold Nat.ModEq at wide ⊢
    rw [← Nat.mod_mod_of_dvd (972*k+67) div, wide, Nat.mod_mod_of_dvd _ div]
  obtain ⟨z, zp, hit', same, parity⟩ := transfer_word hit addr (by omega)
  refine ⟨z, zp, hit', ?_, same, parity⟩
  apply (exact_price lift hit' (by omega)).mpr
  rw [shortcutSlope_eq_three_pow, same, ← shortcutSlope_eq_three_pow]
  exact fee

#print axioms inverse_word_cell
#print axioms exact_price
#print axioms endpoint_cover
#print axioms target_mod_iff
#print axioms deep_card
#print axioms transfer_word
#print axioms shallow_all
end CollatzConjecture.FitsInverseCount
