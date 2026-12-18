import Collatz.Community.Ledger.FitsInverseCount
import Collatz.Ledger.SignedShortcutClock
import Collatz.Community.Ledger.SparseReverseClock
import Collatz.Community.Ledger.OneFamilyStepBridge
import Collatz.Community.Ledger.OneFamilyResidual

/-!
# Shifted inverse words on size-restricted Fits lifts

Read a list from the target towards a predecessor, false = D, true = I.
In the shifted coordinate x+1, D sends z to 2z−1 and I sends z to 2z/3.
The sole terminal congruence suffices for every intermediate I to be legal.
No cap on the number of odd departures is needed for price sufficiency.
-/

namespace CollatzConjecture.FitsShiftedInverse

open Function SparseReverseBlocks OneFamilyChainEndToEnd

/-- Integer subtractand after clearing the final denominator 3^(count true). -/
def shift : List Bool → ℕ
  | [] => 0
  | false :: w => 2^w.length + shift w
  | true :: w => 3 * shift w

/-- Legal inverse traversal from m to y. An I is only allowed at 3v+2. -/
def Legal : List Bool → ℕ → ℕ → Prop
  | [], m, y => y = m
  | false :: w, m, y => Legal w (2*m) y
  | true :: w, m, y => ∃ v, m = 3*v+2 ∧ Legal w (2*v+1) y

theorem shift_append (p q : List Bool) :
    shift (p ++ q) = 2^q.length * shift p + 3^(p.count true) * shift q := by
  induction p with
  | nil => simp [shift]
  | cons a p ih =>
    cases a <;> simp [shift, ih, pow_add, pow_succ] <;> ring

private theorem all_I (n : ℕ) : shift (List.replicate n true) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, shift, ih]

/-- Insert a single D with s odd inversions left after it. -/
theorem movable_D (p : List Bool) (a s : ℕ) :
    shift (p ++ List.replicate a true ++ false :: List.replicate s true) =
      2^(a+s+1) * shift p + 3^(p.count true + a) * 2^s := by
  rw [shift_append, shift_append]
  simp [shift, all_I, pow_add, pow_succ]
  ring

/-- The exact terminal affine identity in the shifted coordinate. -/
theorem affine {w : List Bool} {m y : ℕ} (h : Legal w m y) :
    2^w.length * (m+1) = shift w + 3^(w.count true) * (y+1) := by
  induction w generalizing m with
  | nil => simp [Legal] at h; simp [shift, h]
  | cons a w ih =>
    cases a
    · change Legal w (2*m) y at h
      simp [shift, pow_succ]
      nlinarith only [ih h]
    · obtain ⟨v, rfl, hv⟩ := h
      simp [shift, pow_succ]
      nlinarith only [ih hv]

private theorem realize {w : List Bool} {m : ℕ}
    (congr : 2^w.length * (m+1) ≡ shift w [MOD 3^(w.count true)]) :
    ∃ y, Legal w m y := by
  induction w generalizing m with
  | nil => exact ⟨m, rfl⟩
  | cons a w ih =>
    cases a
    · simp [shift, pow_succ] at congr
      rw [show 2^w.length * 2 * (m+1) =
        2^w.length + 2^w.length * (2*m+1) by ring] at congr
      exact ih (Nat.ModEq.add_left_cancel' _ congr)
    · simp [shift, pow_succ'] at congr
      have hd : 3 ∣ (2*2^w.length)*(m+1) :=
        (congr.of_dvd (dvd_mul_right 3 _)).dvd_iff (dvd_refl 3) |>.mpr (dvd_mul_right 3 _)
      have cp : Nat.Coprime 3 (2*2^w.length) := by
        rw [← pow_succ']
        exact (show Nat.Coprime 3 2 by decide).pow_right _
      have hm : 3 ∣ m+1 := cp.dvd_of_dvd_mul_left hd
      obtain ⟨v, hv⟩ : ∃ v, m = 3*v+2 := ⟨m/3, by omega⟩
      subst m
      rw [show 2*2^w.length*(3*v+2+1) = 3*(2^w.length*(2*v+1+1)) by ring] at congr
      obtain ⟨y, hy⟩ := ih (Nat.ModEq.mul_left_cancel' (by decide : (3 : ℕ) ≠ 0) congr)
      exact ⟨y, v, rfl, hy⟩

/-- One modular condition gives precisely the legal words, including positivity
of intermediate states whenever the target is positive. -/
theorem congr_iff (w : List Bool) (m : ℕ) :
    2^w.length * (m+1) ≡ shift w [MOD 3^(w.count true)] ↔ ∃ y, Legal w m y := by
  refine ⟨realize, ?_⟩
  rintro ⟨y, hy⟩
  unfold Nat.ModEq
  rw [affine hy, Nat.add_mul_mod_self_left]

theorem numerator_iff (w : List Bool) (m : ℕ) :
    (3 : ℤ)^(w.count true) ∣ 2^w.length * ((m : ℤ)+1) - shift w ↔
      ∃ y, Legal w m y := by
  rw [← congr_iff, Nat.ModEq.comm, Nat.modEq_iff_dvd]
  push_cast
  rfl

theorem orbit {w : List Bool} {m y : ℕ} (h : Legal w m y) (pos : 0 < m) :
    0 < y ∧ shortcutStep^[w.length] y = m ∧
      shortcutOddCount w.length y = w.count true := by
  induction w generalizing m with
  | nil => simp [Legal] at h; simp [h, pos, shortcutOddCount]
  | cons a w ih =>
    cases a
    · change Legal w (2*m) y at h
      obtain ⟨yp, hit, count⟩ := ih h (by omega)
      have he : Even (2*m) := by rw [Nat.even_iff]; omega
      have step : shortcutStep (2*m) = m := by rw [shortcutStep, ite_eq_left he]; omega
      rw [List.length_cons, iterate_succ_apply', shortcutOddCount_add, hit, count, step]
      simp [yp, shortcutOddCount, he]
    · obtain ⟨v, rfl, hv⟩ := h
      obtain ⟨yp, hit, count⟩ := ih hv (by omega)
      have ho : ¬ Even (2*v+1) := by rw [Nat.even_iff]; omega
      have step : shortcutStep (2*v+1) = 3*v+2 := by rw [shortcutStep, ite_eq_right ho]; omega
      rw [List.length_cons, iterate_succ_apply', shortcutOddCount_add, hit, count, step]
      simp [yp, shortcutOddCount, ho]

/-- Positive direct payment from the terminal congruence and the gain test,
even when the word uses more odd steps than the available Fits digits. -/
theorem paid_path {w : List Bool} {k : ℕ}
    (congr : 2^w.length * (972*k+68) ≡ shift w [MOD 3^(w.count true)])
    (gain : 5308443*2^w.length ≤ 4*3^(w.count true)) :
    ∃ y, 0 < y ∧ shortcutStep^[w.length] y = 972*k+67 ∧
      shortcutOddCount w.length y = w.count true ∧ 196609*y ≤ 10+144*k := by
  obtain ⟨y, h⟩ := (congr_iff w (972*k+67)).mp congr
  obtain ⟨yp, hit, count⟩ := orbit h (by omega)
  refine ⟨y, yp, hit, count, ?_⟩
  have base := shortcutSlope_mul_le_shortcutIterate w.length y
  rw [shortcutSlope_eq_three_pow, count, hit] at base
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 27*3^(w.count true) by positivity)
  have g := Nat.mul_le_mul_right (972*k+67) gain
  have b := Nat.mul_le_mul_left 5308443 base
  nlinarith only [b, g, show 0 < (3 : ℕ)^(w.count true) by positivity]

/-- A legal reference prefix determines the low ternary digits of the
shifted input of every continuation. -/
theorem prefix_address {p q : List Bool} {x m : ℕ}
    (ref : 2^p.length * (m+1) ≡ shift p [MOD 3^(p.count true)])
    (whole : 2^(p ++ q).length * x ≡ shift (p ++ q) [MOD 3^((p ++ q).count true)]) :
    x ≡ m+1 [MOD 3^(p.count true)] := by
  rw [List.count_append, List.length_append, shift_append] at whole
  have h := whole.of_dvd (Nat.pow_dvd_pow 3 (Nat.le_add_right (p.count true) _))
  rw [show 2^(p.length+q.length)*x = 2^q.length*(2^p.length*x) by rw [pow_add]; ring] at h
  unfold Nat.ModEq at h
  rw [Nat.add_mul_mod_self_left] at h
  have cp := (show Nat.Coprime 3 2 by decide).pow_left (p.count true)
  have short := Nat.ModEq.cancel_left_of_coprime (cp.pow_right q.length) h
  exact Nat.ModEq.cancel_left_of_coprime (cp.pow_right p.length) (short.trans ref.symm)

/-- A successful shifted window on the size-limited CRT representative
gives an actual Fits lift inside C(1,11), using the reference 1039. -/
theorem fits_window {N u : ℕ} {p q : List Bool}
    (up : 0 < u) (cap : u < 3^(N+5)) (depth : 16 ≤ p.count true)
    (ref : 2^p.length * 1040 ≡ shift p [MOD 3^(p.count true)])
    (window : 2^(4*N+102+(p ++ q).length)*u ≡ shift (p ++ q)
      [MOD 3^((p ++ q).count true)]) :
    ∃ k, Fits N k ∧ k % 3^11 = 1 ∧ 972*k+68 = 2^(4*N+102)*u := by
  have whole : 2^(p ++ q).length*(2^(4*N+102)*u) ≡ shift (p ++ q)
      [MOD 3^((p ++ q).count true)] := by
    rw [← mul_assoc, ← pow_add, Nat.add_comm (p ++ q).length]
    exact window
  have addr := (prefix_address (m := 1039) ref whole).of_dvd (Nat.pow_dvd_pow 3 depth)
  have scale : 2^(4*N+102)*u = 4*(width N*u) := by
    unfold width
    rw [show 4*N+102 = 4*N+100+2 by omega, pow_add]
    ring
  rw [scale] at addr
  have a : 4*(width N*u) ≡ 4*260 [MOD 3^16] := addr
  have b := Nat.ModEq.cancel_left_of_coprime
    ((show Nat.Coprime 3 4 by decide).pow_left 16) a
  change (width N*u) % 43046721 = 260 % 43046721 at b
  let k := (width N*u) / 243
  have lift : tower k = width N*u := by unfold tower k; omega
  have addr11 : k % 3^11 = 1 := by
    change k % 177147 = 1
    unfold k
    omega
  have wp : 0 < width N := by unfold width; positivity
  refine ⟨k, ?_, addr11, ?_⟩
  · unfold Fits
    rw [lift]
    exact ⟨dvd_mul_right _ _, Nat.le_mul_of_pos_right _ up, Nat.mul_lt_mul_of_pos_left cap wp⟩
  · rw [scale, ← lift]
    unfold tower
    omega

/-- A direct paid buyer in the reference cylinder with a specified clock
and odd count. This predicate does not assert minimality of either. -/
def Visit (N u j i : ℕ) : Prop :=
  ∃ k y, Fits N k ∧ k % 3^11 = 1 ∧ 972*k+68 = 2^(4*N+102)*u ∧
    0 < y ∧ shortcutStep^[j] y = 972*k+67 ∧
    shortcutOddCount j y = i ∧ 196609*y ≤ 10+144*k

theorem paid_window {N u : ℕ} {p q : List Bool}
    (up : 0 < u) (cap : u < 3^(N+5)) (depth : 16 ≤ p.count true)
    (ref : 2^p.length * 1040 ≡ shift p [MOD 3^(p.count true)])
    (window : 2^(4*N+102+(p ++ q).length)*u ≡ shift (p ++ q)
      [MOD 3^((p ++ q).count true)])
    (gain : 5308443*2^(p ++ q).length ≤ 4*3^((p ++ q).count true)) :
    Visit N u (p ++ q).length ((p ++ q).count true) := by
  obtain ⟨k, fit, addr, rep⟩ := fits_window up cap depth ref window
  have congr : 2^(p ++ q).length*(972*k+68) ≡ shift (p ++ q)
      [MOD 3^((p ++ q).count true)] := by
    rw [rep, ← mul_assoc, ← pow_add, Nat.add_comm (p ++ q).length]
    exact window
  obtain ⟨y, yp, hit, count, cash⟩ := paid_path congr gain
  exact ⟨k, y, fit, addr, rep, yp, hit, count, cash⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 900000 in
/-- The s = 4 example of n-59ab92ce72, with 63 > N+5 odd departures.
Earlier direct payments are not excluded by this replay. -/
theorem visit_57 : Visit 57 191315876830498137843279156677 79 63 := by
  let p := [false,true,true,false,false,false,false,true,true,true,false,
    true,false,true,false,true,false,true,false,true,false,false,false,
    true,true,false,true,false,true,true,true]
  let q := List.replicate 43 true ++ false :: List.replicate 4 true
  have len : (p ++ q).length = 79 := by decide +kernel
  have cnt : (p ++ q).count true = 63 := by decide +kernel
  rw [← len, ← cnt]
  apply paid_window <;> decide +kernel

/-- Direct Fits payments, without any upper bound on odd count or clock. -/
def Direct (B : ℕ) : Prop :=
  ∃ N k j y, B = 10+144*k ∧ Fits N k ∧ 0 < y ∧
    shortcutStep^[j] y = 972*k+67 ∧ 196609*y ≤ B

theorem Visit.direct {N u j i : ℕ} (v : Visit N u j i) :
    ∃ k, k % 3^11 = 1 ∧ 972*k+68 = 2^(4*N+102)*u ∧ Direct (10+144*k) := by
  obtain ⟨k, y, fit, addr, rep, yp, hit, _, cash⟩ := v
  exact ⟨k, addr, rep, N, k, j, y, rfl, fit, yp, hit, cash⟩

theorem direct_labels {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (h : Direct B)
    (small : ∀ x, 0 < x → 196609*x ≤ B → (P x ↔ P 1)) : P B ↔ P (9*B-1) := by
  obtain ⟨N, k, j, y, rfl, fit, yp, hit, cash⟩ := h
  have x := label_iterate hp 2 (9*(10+144*k)-1)
  rw [show 9*(10+144*k)-1 = 89+2^2*(324*k) by omega, shortcutIterate_add_pow,
    show shortcutStep^[2] 89 = 67 by decide +kernel,
    show shortcutSlope 2 89 = 3 by decide +kernel,
    show 67+3*(324*k) = 972*k+67 by omega,
    show 89+2^2*(324*k) = 9*(10+144*k)-1 by omega] at x
  have z := label_iterate hp j y
  rw [hit] at z
  obtain ⟨pos, fee⟩ := SparseReverseClock.low fit
  exact ((label_iterate hp 81 (10+144*k)).trans (small _ pos fee.le)).trans
    (((small _ yp cash).symm.trans z).trans x.symm)

/-- Buy both arms at the original sparse rank V. -/
theorem stepOn : OneFamilyResidual.StepOn Direct := by
  intro P hp B _ hs h below
  exact direct_labels hp h (fun _ xp cash =>
    OneFamilyStepBridge.labels_of_sparse_below hp hs below xp cash)

#print axioms numerator_iff
#print axioms paid_window
#print axioms visit_57
#print axioms stepOn
end CollatzConjecture.FitsShiftedInverse

/-!
# A first direct payment at 63 odd departures on level 55

The reference prefix has 16 inverse odd letters and 15 doubles. Its
continuation inserts a double with 28 odd letters still to come. The
payment test below uses only the height bound and applies beyond the
60 available ternary digits. It gives a finite clock bound for every
putative earlier payment. Two exact inverse searches exclude them all.
-/

namespace CollatzConjecture.FitsFirst55

open Function SparseReverseBlocks FitsShiftedInverse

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

/-- At any prescribed odd cap satisfying the height inequality, a
direct payment is equivalent to the integer gain test. No relation
between the cap and the number of available trits is required. -/
theorem exact_price {N k i j y : ℕ} (fit : Fits N k)
    (height : (4*3^i+3)*3^i < 2^(4*N+102)-1)
    (hit : shortcutStep^[j] y = 972*k+67) (cap : shortcutOddCount j y ≤ i) :
    196609*y ≤ 10+144*k ↔ 5308443*2^j ≤ 4*3^shortcutOddCount j y := by
  have size : 2^(4*N+102)-1 ≤ 972*k+67 := by
    have low : 2^(4*N+100) ≤ 17+243*k := fit.2.1
    rw [show 4*N+102 = 4*N+100+2 by omega, pow_add]
    omega
  have sl : shortcutSlope j y ≤ 3^i := by
    rw [shortcutSlope_eq_three_pow]
    exact Nat.pow_le_pow_right (by decide) cap
  have large : (4*shortcutSlope j y+3)*shortcutSlope j y < 972*k+67 :=
    lt_of_le_of_lt (Nat.mul_le_mul (by omega) sl) (height.trans_le size)
  have hi := shortcutSlope_mul_le_shortcutIterate j y
  rw [hit] at hi
  rw [← shortcutSlope_eq_three_pow]
  exact compare_fee (shortcutSlope_pos j y) (by omega) large (lower_bound hit) hi

set_option maxRecDepth 5000 in
set_option maxHeartbeats 900000 in
/-- The s = 28 example of n-0416766c47. The last double follows
19 additional odd steps after the reference prefix. -/
theorem visit_55 : Visit 55 28020046573010506066652372618 79 63 := by
  let p := [false,true,true,false,false,false,false,true,true,true,false,
    true,false,true,false,true,false,true,false,true,false,false,false,
    true,true,false,true,false,true,true,true]
  let q := List.replicate 19 true ++ false :: List.replicate 28 true
  have len : (p ++ q).length = 79 := by decide +kernel
  have cnt : (p ++ q).count true = 63 := by decide +kernel
  rw [← len, ← cnt]
  apply paid_window <;> decide +kernel

/-- Reject paths of length at most n reaching at least l odd departures
and at most b even departures, starting backwards at m. -/
def blocked : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, l, _, _ => decide (0 < l)
  | n+1, l, b, m =>
    decide (0 < l) &&
    (if b = 0 then true else blocked n l (b-1) (2*m)) &&
    (if m%3 = 2 then blocked n (l-1) b ((2*m-1)/3) else true)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem shortBlock :
    blocked 77 16 14 (2^322 * 28020046573010506066652372618 - 1) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem longBlock :
    blocked 77 61 15 (2^322 * 28020046573010506066652372618 - 1) = true := by
  decide +kernel

theorem blocked_sound {n l b m j y : ℕ}
    (cert : blocked n l b m = true) (hit : shortcutStep^[j] y = m)
    (len : j ≤ n) (doubles : j ≤ shortcutOddCount j y + b) :
    shortcutOddCount j y < l := by
  induction n generalizing l b m j with
  | zero =>
    have j0 : j = 0 := by omega
    simpa [blocked, j0, shortcutOddCount] using cert
  | succ n ih =>
    simp only [blocked, Bool.and_eq_true, decide_eq_true_eq] at cert
    obtain ⟨⟨pos, d⟩, a⟩ := cert
    cases j with
    | zero => simpa [shortcutOddCount] using pos
    | succ j =>
      rw [iterate_succ_apply'] at hit
      rw [shortcutOddCount_add] at doubles ⊢
      simp only [shortcutOddCount, zero_add] at doubles ⊢
      by_cases h : Even (shortcutStep^[j] y)
      · rw [ite_eq_left h] at doubles ⊢
        have le := shortcutOddCount_le j y
        rw [ite_eq_right (by omega : b ≠ 0)] at d
        rw [shortcutStep, ite_eq_left h] at hit
        rw [Nat.even_iff] at h
        have prior : shortcutStep^[j] y = 2*m := by omega
        have := ih d prior (by omega) (by omega)
        omega
      · rw [ite_eq_right h] at doubles ⊢
        rw [shortcutStep, ite_eq_right h] at hit
        rw [Nat.even_iff] at h
        have mod3 : m % 3 = 2 := by omega
        rw [ite_eq_left mod3] at a
        have prior : shortcutStep^[j] y = (2*m-1)/3 := by omega
        have := ih a prior (by omega) (by omega)
        omega

private theorem extend_gain {i j b M : ℕ} (gain : 5308443*2^j ≤ 4*3^i)
    (de : i+b ≤ j) (cap : i ≤ M) : 5308443*2^(M+b) ≤ 4*3^M := by
  calc
    _ = 5308443*2^(i+b)*2^(M-i) := by
      rw [Nat.mul_assoc, ← pow_add, show i+b+(M-i) = M+b by omega]
    _ ≤ 5308443*2^j*2^(M-i) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) de))
    _ ≤ 4*3^i*3^(M-i) := Nat.mul_le_mul gain (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le cap]

private theorem reject {j y : ℕ}
    (hit : shortcutStep^[j] y = 2^322*28020046573010506066652372618 - 1)
    (gain : 5308443*2^j ≤ 4*3^(shortcutOddCount j y))
    (cap : shortcutOddCount j y ≤ 62) : False := by
  have lo : 16 ≤ shortcutOddCount j y := by
    by_contra h
    have bad := extend_gain (b := 0) gain (shortcutOddCount_le j y)
      (show shortcutOddCount j y ≤ 15 by omega)
    exact (by decide : ¬ 5308443*2^(15+0) ≤ 4*3^15) bad
  have budget : j ≤ shortcutOddCount j y + 15 := by
    by_contra h
    have bad := extend_gain (b := 16) gain (by omega) cap
    exact (by decide : ¬ 5308443*2^(62+16) ≤ 4*3^62) bad
  have len : j ≤ 77 := by omega
  by_cases cheap : j ≤ shortcutOddCount j y + 14
  · exact (Nat.not_lt_of_ge lo) (blocked_sound shortBlock hit len cheap)
  have small := blocked_sound longBlock hit len budget
  have bad := extend_gain (b := 15) gain (by omega) (show shortcutOddCount j y ≤ 60 by omega)
  exact (by decide : ¬ 5308443*2^(60+15) ≤ 4*3^60) bad

set_option exponentiation.threshold 512 in
/-- The 55th level has a genuine Fits buyer in C(1,11) whose first
direct payment occurs at 63 = 55+5+3 odd departures. The minimization
is over all positive starts and all clocks at the same target. -/
theorem first_55 :
    ∃ k y, Fits 55 k ∧ k % 3^11 = 1 ∧ 972*k+68 = 2^322*28020046573010506066652372618 ∧
      0 < y ∧ shortcutStep^[79] y = 972*k+67 ∧
      shortcutOddCount 79 y = 63 ∧ 196609*y ≤ 10+144*k ∧
      ∀ j z, 0 < z → shortcutStep^[j] z = 972*k+67 →
        196609*z ≤ 10+144*k → 63 ≤ shortcutOddCount j z := by
  obtain ⟨k, y, fit, addr, rep, yp, hit, cnt, fee⟩ := visit_55
  refine ⟨k, y, fit, addr, rep, yp, hit, cnt, fee, ?_⟩
  intro j z _ hz cash
  by_contra h
  have cap : shortcutOddCount j z ≤ 62 := by omega
  have gain := (exact_price fit (i := 63) (by decide +kernel) hz (by omega)).mp cash
  change 972*k+68 = 2^322*28020046573010506066652372618 at rep
  exact reject (hz.trans (by rw [← rep]; omega)) gain cap

#print axioms exact_price
#print axioms visit_55
#print axioms blocked_sound
#print axioms first_55
end CollatzConjecture.FitsFirst55

/-!
# Distinct buyers from a movable double

At a successful slot, the price bounds the part of the affine shift
coming from the reference prefix. The final double contributes at most
two thirds of the modulus. The shift therefore lies strictly below the
modulus and the terminal congruence determines it exactly.
-/

namespace CollatzConjecture.FitsSlot

open FitsShiftedInverse

/-- Place the extra double with s inverse odd letters still to come. -/
def tail (i r s : ℕ) : List Bool :=
  List.replicate (i-r-s) true ++ (false :: List.replicate s true)

/-- A reference prefix legal at 1039, ending at its rth inverse odd step. -/
def Ref (r b : ℕ) (p : List Bool) : Prop :=
  p.count true = r ∧ p.count false = b ∧ p.getLast? = some true ∧
    2^p.length*1040 ≡ shift p [MOD 3^r]

/-- A slot whose terminal residue has a representative in the Fits range. -/
def Hit (N r i : ℕ) (p : List Bool) (s u : ℕ) : Prop :=
  1 ≤ s ∧ s ≤ i-r ∧ 0 < u ∧ u < 3^(N+5) ∧
    2^(4*N+102+(p ++ tail i r s).length)*u ≡ shift (p ++ tail i r s) [MOD 3^i]

theorem Ref.length {p : List Bool} {r b : ℕ} (hp : Ref r b p) :
    p.length = r+b := by
  rw [← List.count_true_add_count_false, hp.1, hp.2.1]

theorem counts {N r b i s u : ℕ} {p : List Bool} (hp : Ref r b p) (a : Hit N r i p s u) :
    (p ++ tail i r s).length = i+b+1 ∧ (p ++ tail i r s).count true = i := by
  have h := a.1
  have k := a.2.1
  simp [tail, hp.length, hp.1]
  omega

/-- The witness includes the original Fits index and an affordable orbit. -/
theorem visit {N r b i s u : ℕ} {p : List Bool} (hr : 16 ≤ r)
    (price : 5308443*2^(i+b+1) ≤ 4*3^i) (hp : Ref r b p) (a : Hit N r i p s u) :
    Visit N u (i+b+1) i := by
  obtain ⟨len,cnt⟩ := counts hp a
  have v := paid_window (p := p) (q := tail i r s) a.2.2.1 a.2.2.2.1
    (by rw [hp.1]; exact hr) (by rw [hp.1]; exact hp.2.2.2)
    (by rw [cnt]; exact a.2.2.2.2) (by rw [len,cnt]; exact price)
  rwa [len,cnt] at v

private theorem parity (p : List Bool) (b : Bool) :
    2 ∣ shift (p ++ [b]) ↔ b = true := by
  cases b with
  | true => simp [shift_append, shift]
  | false =>
    have odd : ¬ 2 ∣ 3^(p.count true) :=
      fun h => (by decide : ¬ (2:ℕ) ∣ 3) (Nat.prime_two.dvd_of_dvd_pow h)
    simp [shift_append, shift]
    omega

/-- At fixed length and odd count the affine shift determines the word.
Parity recovers its last letter, after which the last step cancels. -/
theorem shift_unique {p q : List Bool} (len : p.length = q.length)
    (cnt : p.count true = q.count true) (eq : shift p = shift q) : p = q := by
  induction p using List.reverseRecOn generalizing q with
  | nil => simpa using len.symm
  | append_singleton p a ih =>
    cases q using List.reverseRecOn with
    | nil => simp at len
    | append_singleton q b =>
      have iff : a = true ↔ b = true := by rw [← parity p, ← parity q, eq]
      have same : a = b := by cases a <;> cases b <;> simp_all
      subst b
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at len
      simp only [List.count_append, Nat.add_right_cancel_iff] at cnt
      rw [shift_append, shift_append, cnt, List.length_singleton, pow_one] at eq
      rw [ih len cnt (by omega)]

private theorem bound {N r b i s u : ℕ} {p : List Bool}
    (price : 5308443*2^(i+b+1) ≤ 4*3^i) (hp : Ref r b p) (a : Hit N r i p s u) :
    shift (p ++ tail i r s) < 3^i := by
  obtain ⟨y,legal⟩ := (congr_iff p 1039).mp (by rw [hp.1]; exact hp.2.2.2)
  have h := a.1
  have k := a.2.1
  have first : shift p ≤ 2^p.length*1040 := by
    rw [show 1040 = 1039+1 by decide, affine legal]
    omega
  have front : 2^(i-r-s+s+1)*shift p ≤ 2^(i+b+1)*1040 := by
    refine (Nat.mul_le_mul_left _ first).trans_eq ?_
    rw [← mul_assoc, ← pow_add, hp.length, show i-r-s+s+1+(r+b) = i+b+1 by omega]
  have last : 3*(3^(p.count true + (i-r-s))*2^s) ≤ 2*3^i := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
    have hpow : 2^s ≤ 2*3^d := by
      rw [hd, pow_add, pow_one]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)).trans_eq ?_
    calc
      _ = 2*3^(1+(p.count true+(i-r-s))+d) := by simp only [pow_add, pow_one]; ring
      _ = _ := by rw [hp.1, show 1+(r+(i-r-s))+d = i by omega]
  rw [tail, ← List.append_assoc, movable_D]
  have pos := Nat.two_pow_pos (i+b+1)
  omega

/-- Two successful choices representing one lift coincide in both
the prefix and the position of the extra double. -/
theorem unique {N r b i s t u : ℕ} {p q : List Bool}
    (price : 5308443*2^(i+b+1) ≤ 4*3^i) (hp : Ref r b p) (hq : Ref r b q)
    (a : Hit N r i p s u) (c : Hit N r i q t u) : p = q ∧ s = t := by
  obtain ⟨lp,cp⟩ := counts hp a
  obtain ⟨lq,cq⟩ := counts hq c
  have first := a.2.2.2.2
  have second := c.2.2.2.2
  rw [lp] at first
  rw [lq] at second
  have eq := first.symm.trans second
  unfold Nat.ModEq at eq
  rw [Nat.mod_eq_of_lt (bound price hp a), Nat.mod_eq_of_lt (bound price hq c)] at eq
  have words := shift_unique (lp.trans lq.symm) (cp.trans cq.symm) eq
  have len := hp.length.trans hq.length.symm
  refine ⟨List.append_inj_left words len, ?_⟩
  have slot := congrArg (List.idxOf false) (List.append_inj_right words len)
  simp [tail, List.idxOf_append] at slot
  have hs := a.2.1
  have ht := c.2.1
  omega

#print axioms Ref.length
#print axioms counts
#print axioms visit
#print axioms shift_unique
#print axioms unique

end CollatzConjecture.FitsSlot

/-!
# Excluding earlier direct payments

A paid inverse path with at most r odd letters would also pay at 1039.
For a longer path before the requested odd count, the prefix through
the rth odd letter must use the entire doubling budget. The remaining
odd letters force the same prefix congruence at greater depth.
-/

namespace CollatzConjecture.FitsEarlySlot

open Function FitsShiftedInverse FitsSlot

/-- Recover the inverse word from an arbitrary clock and start. -/
theorem word (j y : ℕ) :
    ∃ w : List Bool, w.length = j ∧ w.count true = shortcutOddCount j y ∧
      Legal w (shortcutStep^[j] y) y := by
  induction j with
  | zero => exact ⟨[], rfl, rfl, rfl⟩
  | succ j ih =>
    obtain ⟨w, len, cnt, path⟩ := ih
    rw [shortcutOddCount_add, iterate_succ_apply']
    simp only [shortcutOddCount, zero_add]
    by_cases h : Even (shortcutStep^[j] y)
    · rw [ite_eq_left h, shortcutStep, ite_eq_left h]
      rw [Nat.even_iff] at h
      refine ⟨false :: w, by simp [len], by simp [cnt], ?_⟩
      rw [Legal, show 2*(shortcutStep^[j] y / 2) = shortcutStep^[j] y by omega]
      exact path
    · rw [ite_eq_right h, shortcutStep, ite_eq_right h]
      rw [Nat.even_iff] at h
      refine ⟨true :: w, by simp [len], by simp [cnt], shortcutStep^[j] y / 2, by omega, ?_⟩
      rw [show 2*(shortcutStep^[j] y / 2)+1 = shortcutStep^[j] y by omega]
      exact path

private theorem split_at_odd {r : ℕ} {w : List Bool} (hr : 0 < r)
    (many : r ≤ w.count true) :
    ∃ p q : List Bool, w = p ++ q ∧ p.count true = r ∧ p.getLast? = some true := by
  induction w using List.reverseRecOn with
  | nil => simp at many; omega
  | append_singleton w a ih =>
    by_cases h : r ≤ w.count true
    · obtain ⟨p,q,e,c,l⟩ := ih h
      exact ⟨p, q ++ [a], by rw [e, List.append_assoc], c, l⟩
    cases a with
    | false => simp at many; omega
    | true =>
      refine ⟨w ++ [true], [], by simp, ?_, by simp⟩
      simp at many ⊢
      omega

private theorem shift_zero {q : List Bool} (h : q.count false = 0) : shift q = 0 := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    cases a with
    | false => simp at h
    | true => simp [shift, ih (by simpa using h)]

/-- Strip a suffix at any depth where its shift vanishes. -/
private theorem strip {p q : List Bool} {x n : ℕ}
    (h : 2^(p ++ q).length*x ≡ shift (p ++ q) [MOD 3^n])
    (zero : 3^n ∣ 3^(p.count true)*shift q) :
    2^p.length*x ≡ shift p [MOD 3^n] := by
  rw [shift_append, List.length_append, Nat.add_comm, pow_add, Nat.mul_assoc] at h
  apply Nat.ModEq.cancel_left_of_coprime
    (((by decide : Nat.Coprime 3 2).pow_left n).pow_right q.length)
  have z : 3^(p.count true)*shift q ≡ 0 [MOD 3^n] := Nat.modEq_zero_iff_dvd.mpr zero
  simpa only [add_zero] using h.trans (z.add_left (2^q.length*shift p))

/-- Every earlier payment forces one of the minimizing reference residues.
There is no bound on the clock j. -/
theorem early {N r b i i₀ k u j y : ℕ} {P : Finset (List Bool)}
    (hr : 16 ≤ r) (height : (4*3^i+3)*3^i < 2^(4*N+102)-1)
    (min : ∀ p, ∀ b', Ref r b' p → b ≤ b' ∧ (b=b' → p ∈ P))
    (hi : ∀ t < i, 4*3^t < 5308443*2^(t+b+1))
    (hi₀ : ∀ t < i₀, 4*3^t < 5308443*2^(t+b))
    (fit : SparseReverseBlocks.Fits N k) (eq : 972*k+68=2^(4*N+102)*u)
    (addr : 972*k+68 ≡ 1040 [MOD 3^r])
    (hit : shortcutStep^[j] y = 972*k+67) (cash : 196609*y ≤ 10+144*k)
    (earlier : shortcutOddCount j y < i) :
    ∃ p ∈ P, 2^(4*N+102+p.length)*u ≡ shift p [MOD 3^i₀] := by
  have gain := (FitsFirst55.exact_price fit height hit earlier.le).mp cash
  obtain ⟨w, len, cnt, path⟩ := word j y
  rw [hit] at path
  rw [← cnt, ← len] at gain
  rw [← cnt] at earlier
  have whole : 2^w.length*(972*k+68) ≡ shift w [MOD 3^(w.count true)] :=
    (congr_iff w (972*k+67)).mpr ⟨y, path⟩
  have deep : r < w.count true := by
    by_contra! short
    have ref := ((addr.symm.of_dvd (Nat.pow_dvd_pow 3 short)).mul_left (2^w.length)).trans whole
    obtain ⟨v, vp, _, _, fee⟩ := paid_path (k := 1) ref gain
    omega
  have budget : w.count false ≤ b := by
    by_contra! excess
    have len' : w.count true+b+1 ≤ w.length := by
      rw [← List.count_true_add_count_false]; omega
    exact (hi _ earlier).not_ge ((Nat.mul_le_mul_left 5308443
      (Nat.pow_le_pow_right (by decide) len')).trans gain)
  obtain ⟨p,q,rfl,pc,last⟩ := split_at_odd (by omega : 0 < r) deep.le
  have pref : 2^p.length*(972*k+68) ≡ shift p [MOD 3^r] :=
    strip (whole.of_dvd (Nat.pow_dvd_pow 3 deep.le)) (by rw [pc]; exact dvd_mul_right _ _)
  have ref : Ref r (p.count false) p :=
    ⟨pc, rfl, last, (addr.symm.mul_left _).trans pref⟩
  obtain ⟨lo, mem⟩ := min p _ ref
  rw [List.count_append] at budget
  refine ⟨p, mem (by omega), ?_⟩
  have floor : i₀ ≤ (p ++ q).count true := by
    by_contra! below
    have len' : (p ++ q).count true+b ≤ (p ++ q).length := by
      rw [← List.count_true_add_count_false]
      simp only [List.count_append]
      omega
    exact (hi₀ _ below).not_ge ((Nat.mul_le_mul_left 5308443
      (Nat.pow_le_pow_right (by decide) len')).trans gain)
  have reduced := strip (whole.of_dvd (Nat.pow_dvd_pow 3 floor))
    (by rw [shift_zero (by omega : q.count false = 0), mul_zero]; exact dvd_zero _)
  rw [eq, ← Nat.mul_assoc, ← pow_add, Nat.add_comm p.length] at reduced
  exact reduced

#print axioms word
#print axioms early

end CollatzConjecture.FitsEarlySlot

/-!
# Counting first direct payments from successful slots

Select one lift for every successful pair of reference prefix and slot.
Their shifts distinguish them. Each earlier payment forces a deeper
congruence for some minimizing prefix, and each such congruence removes
at most three lifts. Convert the remaining lifts to Fits indices.
-/

namespace CollatzConjecture.FitsSlotCount

open Finset Function SparseReverseBlocks FitsShiftedInverse FitsSlot

/-- A Fits index in C(1,11) with least affordable direct odd count i.
Both the witness and the minimality test allow arbitrary clocks. -/
def First (N i k : ℕ) : Prop :=
  Fits N k ∧ k%3^11 = 1 ∧
  (∃ j y, 0 < y ∧ shortcutStep^[j] y = 972*k+67 ∧
    196609*y ≤ 10+144*k ∧ shortcutOddCount j y = i) ∧
  (∀ j y, 0 < y → shortcutStep^[j] y = 972*k+67 →
    196609*y ≤ 10+144*k → i ≤ shortcutOddCount j y)

private theorem candidates {N r b i R : ℕ} {P : Finset (List Bool)}
    (refs : ∀ p ∈ P, Ref r b p)
    (price : 5308443*2^(i+b+1) ≤ 4*3^i)
    (slots : ∀ p ∈ P, ∃ T : Finset ℕ, R+3 ≤ T.card ∧ ∀ s ∈ T, ∃ u, Hit N r i p s u) :
    ∃ U : Finset ℕ, (R+3)*P.card ≤ U.card ∧
      ∀ u ∈ U, ∃ p ∈ P, ∃ s, Hit N r i p s u := by
  classical
  choose! T size good using slots
  let J : Finset (Σ _ : List Bool, ℕ) := P.sigma T
  have hits (j : Σ _ : List Bool, ℕ) (hj : j ∈ J) : ∃ u, Hit N r i j.1 j.2 u :=
    good _ (mem_sigma.mp hj).1 _ (mem_sigma.mp hj).2
  choose! f hf using hits
  have inj : Set.InjOn f J := by
    rintro ⟨p,s⟩ hps ⟨q,t⟩ hqt eq
    have a := hf _ hps
    rw [eq] at a
    have same := FitsSlot.unique price (refs _ (mem_sigma.mp hps).1)
      (refs _ (mem_sigma.mp hqt).1) a (hf _ hqt)
    change p = q ∧ s = t at same
    obtain ⟨rfl,rfl⟩ := same
    rfl
  refine ⟨J.image f, ?_, ?_⟩
  · rw [card_image_of_injOn inj]
    unfold J
    rw [card_sigma]
    calc
      _ = ∑ _p ∈ P, (R+3) := by simp [mul_comm]
      _ ≤ _ := sum_le_sum size
  · intro u hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    exact ⟨_,(mem_sigma.mp hj).1,_,hf j hj⟩

/-- Two more inverse odd steps suffice to pay for one extra double. -/
theorem gap {b i i₀ : ℕ} (hi : ∀ t < i, 4*3^t < 5308443*2^(t+b+1))
    (price₀ : 5308443*2^(i₀+b) ≤ 4*3^i₀) : i ≤ i₀+2 := by
  by_contra! bad
  have h := hi _ bad
  rw [show i₀+2+b+1 = i₀+b+3 by omega, pow_add 2 (i₀+b) 3, pow_add 3 i₀ 2] at h
  omega

private def Excluded (N i₀ : ℕ) (P : Finset (List Bool)) (u : ℕ) : Prop :=
  ∃ p ∈ P, 2^(4*N+102+p.length)*u ≡ shift p [MOD 3^i₀]

private theorem excluded_card {N i₀ : ℕ} {P : Finset (List Bool)} {D : Finset ℕ}
    (short : N+5 ≤ i₀+1) (small : ∀ u ∈ D, u < 3^(N+5))
    (bad : ∀ u ∈ D, Excluded N i₀ P u) : D.card ≤ 3*P.card := by
  classical
  unfold Excluded at bad
  choose! p hp eq using bad
  let f := fun u => (p u, u/3^i₀)
  have h : D.card ≤ (P ×ˢ range 3).card := by
    apply card_le_card_of_injOn f
    · intro u hu
      refine mem_product.mpr ⟨hp _ hu, mem_range.mpr ?_⟩
      change u/3^i₀ < 3
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ']
      exact (small u hu).trans_le (Nat.pow_le_pow_right (by decide) short)
    · intro u hu v hv h
      have same : p u = p v := congrArg Prod.fst h
      have quot : u/3^i₀ = v/3^i₀ := congrArg Prod.snd h
      have a := eq u hu
      rw [same] at a
      have rem : u%3^i₀ = v%3^i₀ := Nat.ModEq.cancel_left_of_coprime
        (((by decide : Nat.Coprime 3 2).pow_left i₀).pow_right _) (a.trans (eq v hv).symm)
      have split := Nat.mod_add_div u (3^i₀)
      rw [rem, quot, Nat.mod_add_div] at split
      exact split.symm
  rwa [card_product, card_range, mul_comm] at h

private theorem address {N r b i s u k : ℕ} {p : List Bool}
    (hp : Ref r b p) (a : Hit N r i p s u) (rep : 972*k+68 = 2^(4*N+102)*u) :
    972*k+68 ≡ 1040 [MOD 3^r] := by
  have whole : 2^(p ++ tail i r s).length * (972*k+68) ≡ shift (p ++ tail i r s)
      [MOD 3^((p ++ tail i r s).count true)] := by
    rw [rep, (counts hp a).2, ← mul_assoc, ← pow_add, Nat.add_comm (p ++ tail i r s).length]
    exact a.2.2.2.2
  have h := prefix_address (m := 1039) (by rw [hp.1]; exact hp.2.2.2) whole
  rw [hp.1] at h
  exact h

/-- R+3 successful slots per minimizing word leave at least R times the
number of words in distinct Fits indices with first direct payment at i. -/
theorem many {N r b i i₀ h R : ℕ} {P : Finset (List Bool)}
    (hr : 16 ≤ r) (_ri : r < i) (eqi : i = N+5+h) (hh : 1 ≤ h)
    (height : (4*3^i+3)*3^i < 2^(4*N+102)-1)
    (refs : ∀ p ∈ P, Ref r b p)
    (min : ∀ p b', Ref r b' p → b ≤ b' ∧ (b=b' → p ∈ P))
    (price : 5308443*2^(i+b+1) ≤ 4*3^i)
    (hi : ∀ t < i, 4*3^t < 5308443*2^(t+b+1))
    (price₀ : 5308443*2^(i₀+b) ≤ 4*3^i₀)
    (hi₀ : ∀ t < i₀, 4*3^t < 5308443*2^(t+b))
    (slots : ∀ p ∈ P, ∃ T : Finset ℕ, R+3 ≤ T.card ∧ ∀ s ∈ T, ∃ u, Hit N r i p s u) :
    ∃ F : Finset ℕ, R*P.card ≤ F.card ∧ ∀ k ∈ F, First N i k := by
  classical
  obtain ⟨U,card,mem⟩ := candidates refs price slots
  let D := U.filter (Excluded N i₀ P)
  have loss : D.card ≤ 3*P.card := by
    have step := gap hi price₀
    apply excluded_card (N := N) (i₀ := i₀) (by omega) _ (fun _ hu => (mem_filter.mp hu).2)
    intro u hu
    obtain ⟨p,_,s,a⟩ := mem u (mem_filter.mp hu).1
    exact a.2.2.2.1
  have size : R*P.card ≤ (U \ D).card := by
    rw [add_mul] at card
    have split := card_sdiff_add_card_eq_card (show D ⊆ U from filter_subset _ _)
    omega
  have survives (u : ℕ) (hu : u ∈ U \ D) :
      ∃ k, 972*k+68 = 2^(4*N+102)*u ∧ First N i k := by
    obtain ⟨inU,out⟩ := mem_sdiff.mp hu
    obtain ⟨p,hp,s,a⟩ := mem u inU
    obtain ⟨k,y,fit,cell,rep,pos,hit,cnt,cash⟩ := visit hr price (refs p hp) a
    refine ⟨k,rep,fit,cell,⟨_,y,pos,hit,cash,cnt⟩,?_⟩
    intro j z _ hz paid
    by_contra! earlier
    exact out (mem_filter.mpr ⟨inU,FitsEarlySlot.early hr height min hi hi₀ fit rep
      (address (refs p hp) a rep) hz paid earlier⟩)
  choose! k rep first using survives
  have inj : Set.InjOn k (↑(U \ D)) := by
    intro u hu v hv eq
    apply Nat.mul_left_cancel (show 0 < 2^(4*N+102) by positivity)
    rw [← rep _ hu, ← rep _ hv, eq]
  refine ⟨(U \ D).image k, by rwa [card_image_of_injOn inj], ?_⟩
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  exact first u hu

/-- A single successful slot at level 55, checked independently of
the number of slots required by the general counting argument. -/
theorem first_55 : ∃ k, First 55 63 k := by
  obtain ⟨k,y,fit,cell,_,pos,hit,cnt,cash,least⟩ := FitsFirst55.first_55
  exact ⟨k,fit,cell,⟨79,y,pos,hit,cash,cnt⟩,least⟩

#print axioms gap
#print axioms many
#print axioms first_55

end CollatzConjecture.FitsSlotCount
