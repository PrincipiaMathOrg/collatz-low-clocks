import Mathlib

/-! # Buyer-map injectivity for gate words

Part lean-857296c6b70a, claim of n-aa3d8147d6. A gate word with `p` shortcut steps, `i` of them odd,
ending at `X`, has a start `z` in the safety window
`Safe p i X z := 2^p*(X-1) ≤ 3^i*(z-1) ∧ 3^i*z ≤ 2^p*X`. The buyer class of the word is
`z mod 3^n` (`n = q+7`), and `Aoff = 3^i*z` is taken `mod 3^(i+n)`.

* `aoff_iff`: `3^i*z ≡ 3^i*z' [MOD 3^(i+n)] ↔ z ≡ z' [MOD 3^n]`.
* `spread`: two safe starts for the same `(p,i,X)` satisfy `3^i*(z-z'+1) ≤ 2^p`.
* `buyer_injective`: if `2^p ≤ 3^(i+n)`, then safe starts in one buyer class are equal.
  `buyer_injective'` takes the hypothesis `2^(p-i) ≤ 3^n` of the note, which implies `2^p ≤ 3^(i+n)`.
  Hence distinct safe starts (in particular distinct words) give distinct buyer classes.
* `fiber_bound`: a set `S` of safe starts in one buyer class has
  `3^i*(3^n*(|S|-1)) + 3^i ≤ 2^p`, i.e. `|S| ≤ 1 + (2^p-3^i)/3^(i+n)`.
* `prefix_unique`: with `X(a) = 89+1296a`, `a,a' < 3^e`, the residue of `2^p*X(a)` mod `3^(e+4)`
  determines `a`. So a word (which fixes `Aoff`, hence `2^p*X mod 3^i` with `i = e+4`) is legal
  for at most one prefix.
-/

namespace CollatzConjecture.GateBuyerInjectivity

def Safe (p i X z : ℕ) : Prop := 2^p*(X-1) ≤ 3^i*(z-1) ∧ 3^i*z ≤ 2^p*X

theorem aoff_iff (i n z z' : ℕ) :
    3^i*z ≡ 3^i*z' [MOD 3^(i+n)] ↔ z ≡ z' [MOD 3^n] := by
  rw [pow_add]
  exact ⟨Nat.ModEq.mul_left_cancel' (by positivity), Nat.ModEq.mul_left' _⟩

theorem spread {p i X z z' : ℕ} (h : Safe p i X z) (h' : Safe p i X z')
    (hX : 1 ≤ X) (hz' : 1 ≤ z') (le : z' ≤ z) :
    3^i*((z - z') + 1) ≤ 2^p := by
  obtain ⟨_, top⟩ := h
  obtain ⟨bot, _⟩ := h'
  rw [Nat.mul_sub_one, Nat.mul_sub_one] at bot
  have e : 3^i*((z - z') + 1) + 3^i*z' = 3^i*z + 3^i := by
    rw [← Nat.mul_add, show z - z' + 1 + z' = z + 1 by omega]; ring
  have a1 : 3^i*1 ≤ 3^i*z' := Nat.mul_le_mul_left _ hz'
  have a2 : 2^p*1 ≤ 2^p*X := Nat.mul_le_mul_left _ hX
  rw [Nat.mul_one] at a1 a2
  generalize 3^i*((z - z') + 1) = D at e ⊢
  generalize 3^i*z' = A at e a1 bot
  generalize 3^i*z = Bz at e top
  generalize 2^p*X = PX at top bot a2
  omega

theorem buyer_injective {p i n X z z' : ℕ} (h : Safe p i X z) (h' : Safe p i X z')
    (hX : 1 ≤ X) (hz : 1 ≤ z) (hz' : 1 ≤ z') (room : 2^p ≤ 3^(i+n))
    (cong : z ≡ z' [MOD 3^n]) : z = z' := by
  have key : ∀ {u v : ℕ}, Safe p i X u → Safe p i X v → 1 ≤ v → v ≤ u →
      u ≡ v [MOD 3^n] → u = v := by
    intro u v hu hv hv1 le c
    have s := spread hu hv hX hv1 le
    rw [pow_add] at room
    have lt : (u - v) + 1 ≤ 3^n :=
      Nat.le_of_mul_le_mul_left (s.trans room) (by positivity)
    have dvd : 3^n ∣ u - v := (Nat.modEq_iff_dvd' le).mp c.symm
    have := Nat.eq_zero_of_dvd_of_lt dvd (by omega)
    omega
  rcases le_total z' z with le | le
  · exact key h h' hz' le cong
  · exact (key h' h hz le cong.symm).symm

theorem buyer_injective' {p i n X z z' : ℕ} (h : Safe p i X z) (h' : Safe p i X z')
    (hX : 1 ≤ X) (hz : 1 ≤ z) (hz' : 1 ≤ z') (ip : i ≤ p) (room : 2^(p-i) ≤ 3^n)
    (cong : z ≡ z' [MOD 3^n]) : z = z' := by
  refine buyer_injective h h' hX hz hz' ?_ cong
  calc 2^p = 2^i*2^(p-i) := by rw [← pow_add]; congr 1; omega
    _ ≤ 3^i*3^n := Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) i) room
    _ = 3^(i+n) := (pow_add 3 i n).symm

/-- Distinct safe starts (e.g. starts of distinct gate words) lie in distinct buyer classes. -/
theorem distinct_classes {p i n X z z' : ℕ} (h : Safe p i X z) (h' : Safe p i X z')
    (hX : 1 ≤ X) (hz : 1 ≤ z) (hz' : 1 ≤ z') (room : 2^p ≤ 3^(i+n)) (ne : z ≠ z') :
    ¬ 3^i*z ≡ 3^i*z' [MOD 3^(i+n)] := fun c =>
  ne (buyer_injective h h' hX hz hz' room ((aoff_iff i n z z').mp c))

theorem fiber_bound {p i n X : ℕ} (S : Finset ℕ) (hne : S.Nonempty)
    (safe : ∀ z ∈ S, Safe p i X z) (pos : ∀ z ∈ S, 1 ≤ z) (hX : 1 ≤ X)
    (cong : ∀ z ∈ S, ∀ z' ∈ S, z ≡ z' [MOD 3^n]) :
    3^i*(3^n*(S.card - 1)) + 3^i ≤ 2^p := by
  set m := S.min' hne
  set M := S.max' hne
  have hm : m ∈ S := S.min'_mem hne
  have hM : M ∈ S := S.max'_mem hne
  have lo : ∀ z ∈ S, m ≤ z := fun z hz => S.min'_le z hz
  have hi : ∀ z ∈ S, z ≤ M := fun z hz => S.le_max' z hz
  have N0 : 0 < 3^n := by positivity
  have dv : ∀ z ∈ S, 3^n ∣ z - m := fun z hz =>
    (Nat.modEq_iff_dvd' (lo z hz)).mp (cong m hm z hz)
  have card : S.card ≤ (M - m)/3^n + 1 := by
    have := Finset.card_le_card_of_injOn (fun z => (z - m)/3^n)
      (t := Finset.range ((M - m)/3^n + 1)) (by
        intro z hz
        have hzS : z ∈ S := by simpa using hz
        simp only [Finset.coe_range, Set.mem_Iio, Finset.mem_range]
        have := Nat.div_le_div_right (c := 3^n) (Nat.sub_le_sub_right (hi z hzS) m)
        omega) (by
        intro z hz0 z' hz0' e
        have hz : z ∈ S := by simpa using hz0
        have hz' : z' ∈ S := by simpa using hz0'
        have a := Nat.mul_div_cancel' (dv z hz)
        have b := Nat.mul_div_cancel' (dv z' hz')
        simp only at e
        rw [e] at a
        have := lo z hz
        have := lo z' hz'
        omega)
    rwa [Finset.card_range] at this
  have span : 3^n*(S.card - 1) ≤ M - m := by
    calc 3^n*(S.card - 1) ≤ 3^n*((M - m)/3^n) := Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add.mpr card)
      _ ≤ M - m := Nat.mul_div_le (M - m) (3^n)
  have s := spread (safe M hM) (safe m hm) hX (pos m hm) (lo M hM)
  have : 3^i*(3^n*(S.card - 1)) ≤ 3^i*(M - m) := Nat.mul_le_mul_left _ span
  rw [Nat.mul_add, Nat.mul_one] at s
  omega

theorem prefix_unique {e p a a' : ℕ} (ha : a < 3^e) (ha' : a' < 3^e)
    (h : 2^p*(89+1296*a) ≡ 2^p*(89+1296*a') [MOD 3^(e+4)]) : a = a' := by
  have c2 : Nat.Coprime (3^(e+4)) (2^p) := Nat.Coprime.pow _ _ (by norm_num : Nat.Coprime 3 2)
  have h1 := Nat.ModEq.cancel_left_of_coprime c2 h
  have h2 := Nat.ModEq.add_left_cancel' 89 h1
  rw [show 1296*a = 81*(16*a) by ring, show 1296*a' = 81*(16*a') by ring,
    show 3^(e+4) = 81*3^e by rw [pow_add]; ring] at h2
  have h3 := Nat.ModEq.mul_left_cancel' (by norm_num) h2
  have c16 : Nat.Coprime (3^e) 16 := Nat.Coprime.pow_left _ (by norm_num : Nat.Coprime 3 16)
  have h4 := Nat.ModEq.cancel_left_of_coprime c16 h3
  have := h4
  unfold Nat.ModEq at this
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at this

#print axioms buyer_injective
#print axioms buyer_injective'
#print axioms fiber_bound
#print axioms prefix_unique
end CollatzConjecture.GateBuyerInjectivity
