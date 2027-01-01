import Collatz.Ledger.BasinDensityBridge

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

/-! A local ordinary-Collatz survival lemma for the paper's bit-length test.
No gate law, convergence assumption, or last-profile closure is used. -/
namespace CollatzConjecture.TriplingProfile214ThickOriginalS

abbrev T := shortcutStep

theorem even_step (k : ℕ) : T (2*k)=k := by simp [T,shortcutStep]

theorem odd_step (k : ℕ) : T (2*k+1)=3*k+2 := by
  have hm : (2*k+1)%2=1 := by omega
  simp only [T,shortcutStep,Nat.even_iff,hm,one_ne_zero,↓reduceIte]
  omega

theorem odd_step_minus_one (b : ℕ) (hb : 0<b) :
    T (2*b-1)=3*b-1 := by
  have he : 2*b-1=2*(b-1)+1 := by omega
  rw [he,odd_step]
  omega

/-- An initial all-odd run never drops below its original positive start. -/
theorem odd_run_survives (h a : ℕ) (ha : 0<a) :
    ∀ j≤h, 2^h*a-1 ≤ (T^[j]) (2^h*a-1) := by
  induction h generalizing a with
  | zero =>
    intro j hj
    have : j=0 := by omega
    simp [this]
  | succ h ih =>
    intro j hj
    by_cases hz : j=0
    · simp [hz]
    · obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
      have hpow : 0<2^h*a := Nat.mul_pos (by positivity) ha
      have he : T (2^(h+1)*a-1)=2^h*(3*a)-1 := by
        rw [pow_succ]
        have he' : 2^h*2*a=2*(2^h*a) := by ring
        rw [he',odd_step_minus_one _ hpow]
        congr 1
        ring
      have hgrow : 2^(h+1)*a-1 ≤ 2^h*(3*a)-1 := by
        rw [pow_succ]
        have : 2^h*2*a ≤ 2^h*(3*a) := by nlinarith
        omega
      rw [Function.iterate_succ_apply,he]
      exact hgrow.trans (ih (3*a) (by omega) q (by omega))

theorem source_prefix (k : ℕ) :
    (T^[0]) (576*k+39)=576*k+39 ∧
    (T^[1]) (576*k+39)=864*k+59 ∧
    (T^[2]) (576*k+39)=1296*k+89 ∧
    (T^[3]) (576*k+39)=1944*k+134 ∧
    (T^[4]) (576*k+39)=972*k+67 ∧
    (T^[5]) (576*k+39)=1458*k+101 := by
  have h0 : T (576*k+39)=864*k+59 := by
    rw [show 576*k+39=2*(288*k+19)+1 by ring,odd_step]
    ring
  have h1 : T (864*k+59)=1296*k+89 := by
    rw [show 864*k+59=2*(432*k+29)+1 by ring,odd_step]
    ring
  have h2 : T (1296*k+89)=1944*k+134 := by
    rw [show 1296*k+89=2*(648*k+44)+1 by ring,odd_step]
    ring
  have h3 : T (1944*k+134)=972*k+67 := by
    rw [show 1944*k+134=2*(972*k+67) by ring,even_step]
  have h4 : T (972*k+67)=1458*k+101 := by
    rw [show 972*k+67=2*(486*k+33)+1 by ring,odd_step]
    ring
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
  simp only [h0,h1,h2,h3,h4,and_self]

theorem prefix_survives (k j : ℕ) (hj : j≤5) :
    576*k+39 ≤ (T^[j]) (576*k+39) := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := source_prefix k
  interval_cases j <;> simp only [h0,h1,h2,h3,h4,h5] <;> omega

/-- Exact endpoint of an initial all-odd block. -/
theorem odd_run_endpoint (h a : ℕ) (ha : 0 < a) :
    T^[h] (2 ^ h * a - 1) = 3 ^ h * a - 1 := by
  induction h generalizing a with
  | zero => simp
  | succ h ih =>
    have hp : 0 < 2 ^ h * a := Nat.mul_pos (by positivity) ha
    have he : 2 ^ (h + 1) * a = 2 * (2 ^ h * a) := by ring
    rw [Function.iterate_succ_apply, he, odd_step_minus_one _ hp]
    rw [show 3 * (2 ^ h * a) = 2 ^ h * (3 * a) by ring]
    rw [ih (3 * a) (by omega)]
    congr 1
    ring

theorem source_survives_cofactor (h k w : ℕ) (hw : 0 < w)
    (he : 1458 * k + 102 = 3 * 2 ^ h * w) :
    ∀ j ≤ h + 5, 576 * k + 39 ≤ T^[j] (576 * k + 39) := by
  intro j hj
  by_cases hsmall : j ≤ 5
  · exact prefix_survives k j hsmall
  · have hj' : j = (j - 5) + 5 := by omega
    rw [hj', Function.iterate_add_apply]
    obtain ⟨_, _, _, _, _, h5⟩ := source_prefix k
    rw [h5]
    have hv : 1458 * k + 101 = 2 ^ h * (3 * w) - 1 := by
      rw [show 2 ^ h * (3 * w) = 3 * 2 ^ h * w by ring, ← he]
      omega
    rw [hv]
    have hh := odd_run_survives h (3 * w) (by omega) (j - 5) (by omega)
    have hstart : 576 * k + 39 ≤ 2 ^ h * (3 * w) - 1 := by rw [← hv]; omega
    exact hstart.trans hh

theorem source_crest (h k w : ℕ) (hw : 0 < w)
    (he : 1458 * k + 102 = 3 * 2 ^ h * w) :
    T^[h + 5] (576 * k + 39) = 3 ^ (h + 1) * w - 1 := by
  rw [Function.iterate_add_apply]
  obtain ⟨_, _, _, _, _, h5⟩ := source_prefix k
  rw [h5]
  have hv : 1458 * k + 101 = 2 ^ h * (3 * w) - 1 := by
    rw [show 2 ^ h * (3 * w) = 3 * 2 ^ h * w by ring, ← he]
    omega
  rw [hv, odd_run_endpoint h (3 * w) (by omega)]
  congr 1
  ring

/-- Even a worst-case halving loses at most a factor two per shortcut. -/
theorem at_most_halving (n : ℕ) : n ≤ 2 * T n := by
  unfold T shortcutStep
  split_ifs with he
  · rw [Nat.even_iff] at he
    omega
  · omega

theorem worst_halvings (n j : ℕ) : n ≤ 2 ^ j * T^[j] n := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hs := Nat.mul_le_mul_left (2 ^ j) (at_most_halving (T^[j] n))
    calc
      n ≤ 2 ^ j * T^[j] n := ih
      _ ≤ 2 ^ j * (2 * T (T^[j] n)) := hs
      _ = 2 ^ (j + 1) * T^[j + 1] n := by
        rw [Function.iterate_succ_apply']
        ring

theorem binary_size_fourfold (w : ℕ) (hw : 0 < w) :
    2 ^ (Nat.size w + 1) ≤ 4 * w := by
  have hsize : 0 < Nat.size w := Nat.lt_size.mpr (by norm_num; omega)
  have hlo : 2 ^ (Nat.size w - 1) ≤ w := Nat.lt_size.mp (by omega)
  have he : Nat.size w + 1 = (Nat.size w - 1) + 2 := by omega
  rw [he, pow_add]
  norm_num
  omega

theorem source_size_bound (h k w : ℕ) (hw : 0 < w)
    (he : 1458 * k + 102 = 3 * 2 ^ h * w) :
    Nat.size (576 * k + 39) ≤ h + Nat.size w + 1 := by
  have hn : 27 * (576 * k + 39) + 35 = 32 * 2 ^ h * w := by nlinarith [he]
  have hlo : 576 * k + 39 < 2 ^ (h + 1) * w := by
    rw [pow_succ]
    nlinarith [hn]
  have hwsize : w < 2 ^ Nat.size w := Nat.size_le.mp (le_refl _)
  apply Nat.size_le.mpr
  calc
    576 * k + 39 < 2 ^ (h + 1) * w := hlo
    _ < 2 ^ (h + 1) * 2 ^ Nat.size w := Nat.mul_lt_mul_of_pos_left hwsize (by positivity)
    _ = 2 ^ (h + Nat.size w + 1) := by rw [← pow_add]; congr 1; omega

/-- The window buys every possible halving after the known nonfalling crest. -/
theorem window_crest_budget (h k w : ℕ) (hw : 0 < w)
    (he : 1458 * k + 102 = 3 * 2 ^ h * w)
    (window : 2 ^ (h + 1) * w ≤ 3 ^ h) :
    4 * w * (576 * k + 39) ≤ 3 ^ (h + 1) * w - 1 := by
  have hn : 27 * (576 * k + 39) + 35 = 32 * 2 ^ h * w := by nlinarith [he]
  have hn' : 27 * (576 * k + 39) + 35 ≤ 16 * 3 ^ h := by
    rw [pow_succ] at window
    nlinarith [window, hn]
  have hmul := Nat.mul_le_mul_right w hn'
  have hp : 0 < 3 ^ (h + 1) * w := Nat.mul_pos (by positivity) hw
  have hcrest : 3 ^ (h + 1) * w = 3 * (3 ^ h * w) := by ring
  have hsub := Nat.sub_add_cancel (show 1 ≤ 3 ^ (h + 1) * w by omega)
  nlinarith [hmul, hcrest, hsub]

def PaperE (n : ℕ) : Prop := ∀ j ≤ Nat.size n, n ≤ T^[j] n

/-- Root's thick cofactor window belongs to the PAPER support E.
No assertion about a later source-pruning policy is made. -/
theorem thick_window_paperE (h k w : ℕ) (hw : 0 < w)
    (he : 1458 * k + 102 = 3 * 2 ^ h * w)
    (window : 2 ^ (h + 1) * w ≤ 3 ^ h) : PaperE (576 * k + 39) := by
  intro j hj
  by_cases hsmall : j ≤ h + 5
  · exact source_survives_cofactor h k w hw he j hsmall
  · let r := j - (h + 5)
    have hj' : j = r + (h + 5) := by dsimp [r]; omega
    have hr : r ≤ Nat.size w + 1 := by
      have hs := source_size_bound h k w hw he
      dsimp [r]
      omega
    have hpow : 2 ^ r ≤ 4 * w :=
      (Nat.pow_le_pow_right (by decide) hr).trans (binary_size_fourfold w hw)
    rw [hj', Function.iterate_add_apply, source_crest h k w hw he]
    have hhalf := worst_halvings (3 ^ (h + 1) * w - 1) r
    have hbud := window_crest_budget h k w hw he window
    have hfinal : 4 * w * (576 * k + 39) ≤
        4 * w * T^[r] (3 ^ (h + 1) * w - 1) := by
      calc
        4 * w * (576 * k + 39) ≤ 3 ^ (h + 1) * w - 1 := hbud
        _ ≤ 2 ^ r * T^[r] (3 ^ (h + 1) * w - 1) := hhalf
        _ ≤ 4 * w * T^[r] (3 ^ (h + 1) * w - 1) := Nat.mul_le_mul_right _ hpow
    exact Nat.le_of_mul_le_mul_left hfinal (by omega)

/-- This is the literal OOR request in Anton's certificate, with its positive-tail shift. -/
def PaperRow9Support (B : ℕ) : Prop :=
  ∃ q : ℕ, B = 154 + 144 * q ∧ PaperE (615 + 576 * q)

theorem thick_window_row9_support (h k w : ℕ) (hk : 1 ≤ k) (hw : 0 < w)
    (he : 1458 * k + 102 = 3 * 2 ^ h * w)
    (window : 2 ^ (h + 1) * w ≤ 3 ^ h) : PaperRow9Support (10 + 144 * k) := by
  refine ⟨k - 1, by omega, ?_⟩
  rw [show 615 + 576 * (k - 1) = 576 * k + 39 by omega]
  exact thick_window_paperE h k w hw he window

theorem growth_from_384 (t : ℕ) : 2 ^ (384 + t + 205) ≤ 3 ^ (384 + t) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show 384 + (t + 1) + 205 = (384 + t + 205) + 1 by omega,
      show 384 + (t + 1) = (384 + t) + 1 by omega,
      pow_succ 2 (384 + t + 205), pow_succ 3 (384 + t)]
    omega

/-- Applies, in particular, to the least positive b14 CRT cofactor at every h≥384. -/
theorem bounded_cofactor_window (h w : ℕ) (hh : 384 ≤ h) (hw : w ≤ 2 ^ 204) :
    2 ^ (h + 1) * w ≤ 3 ^ h := by
  have hg := growth_from_384 (h - 384)
  have he : 384 + (h - 384) = h := by omega
  rw [he] at hg
  calc
    2 ^ (h + 1) * w ≤ 2 ^ (h + 1) * 2 ^ 204 := Nat.mul_le_mul_left _ hw
    _ = 2 ^ (h + 205) := by rw [← pow_add] <;> congr 1 <;> omega
    _ ≤ 3 ^ h := hg

theorem bounded_cofactor_row9_support (h k w : ℕ) (hh : 384 ≤ h)
    (hk : 1 ≤ k) (hw : 0 < w) (hbound : w ≤ 2 ^ 204)
    (he : 1458 * k + 102 = 3 * 2 ^ h * w) : PaperRow9Support (10 + 144 * k) :=
  thick_window_row9_support h k w hk hw he (bounded_cofactor_window h w hh hbound)

theorem window_positive_index (h k w : ℕ) (hw : 0 < w)
    (he : 1458 * k + 102 = 3 * 2 ^ h * w)
    (window : 2 ^ (h + 1) * w ≤ 3 ^ h) : 1 ≤ k := by
  by_contra hk
  have hk0 : k = 0 := by omega
  subst k
  have hh : h < 6 := by
    by_contra hn
    have hp : 64 ≤ 2 ^ h := by
      calc
        64 = 2 ^ 6 := by decide
        _ ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) (by omega)
    nlinarith [he]
  interval_cases h <;> norm_num at he window <;> omega

/-- Full positive-target API using the actual profile and cofactor identity. -/
theorem thick_window_target (B h w : ℕ) (hB : B % 144 = 10) (hw : 0 < w)
    (physical : 27 * B + 2 = 8 * 2 ^ h * w)
    (window : 2 ^ (h + 1) * w ≤ 3 ^ h) : PaperRow9Support B := by
  let k := B / 144
  have hBk : B = 10 + 144 * k := by dsimp [k]; omega
  have he : 1458 * k + 102 = 3 * 2 ^ h * w := by nlinarith [physical, hBk]
  have hk := window_positive_index h k w hw he window
  rw [hBk]
  exact thick_window_row9_support h k w hk hw he window

#print axioms source_survives_cofactor
#print axioms source_crest
#print axioms worst_halvings
#print axioms source_size_bound
#print axioms window_crest_budget
#print axioms thick_window_paperE
#print axioms thick_window_row9_support
#print axioms bounded_cofactor_window
#print axioms bounded_cofactor_row9_support
#print axioms window_positive_index
#print axioms thick_window_target

end CollatzConjecture.TriplingProfile214ThickOriginalS
