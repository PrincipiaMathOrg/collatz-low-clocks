import Mathlib
import Collatz.Community.Ledger.AHMarginalDegeneracy

/-!
# A/H marginal degeneracy: the induction step
(lean-d lane; delegate `lean-24c538e73ffb`, note `n-9ef13cd1e7` §3)

Stage 2, completing stage 1 (`AHMarginalDegeneracy`): for odd
differences `da, dh` and every `r ≥ 1`, the uniform-residue
averages `FA r θ xa da dh` and `FH r θ xh da' dh'` are equal,
hence each is independent of its residue and of the (odd)
differences.  In particular at `r = 4` the two marginals of the
script's `S4_next` differ tree agree: marginal attribution in the
mod-256 decomposition is degenerate.

Proof: induction on `r`.  One step expands `V (r+1)` over the two
lifts `c ∈ {0,1}`; on a differing pair with odd differences every
lift differs (`bith = 1 - bita`), and as `xh` runs over the
opposite-parity residues mod `2^(r+1)`, the next residue
`nextResidue xh dh r c` permutes the residues mod `2^r`
(`sum_nextResidue_filter`: injectivity from
`T(z) mod 2^r` plus the parity of `z` determining `z mod 2^(r+1)`,
using `gcd(3, 2^(r+1)) = 1` on the odd branch, then a cardinality
argument).  The inner sum is therefore `2^r` times the `r`-step
average, the induction hypothesis removes its residue/difference
dependence, and summing over `c` is summing over `bita ∈ {0,1}`
since an odd `da` flips the bit.  Both `FA (r+1)` and `FH (r+1)`
equal `(stepVal θ r 0 + stepVal θ r 1) / 2`.

Nothing about `S`, `StepOnS`, callbacks or ChartAsk is claimed;
Collatz is not proved.
-/

namespace AHMarginal

theorem odd_one_int : Odd (1 : ℤ) := ⟨0, by norm_num⟩

/-- `FA` with the parity filter removed, `r ≥ 1` form. -/
theorem FA_eq_sum' {r : ℕ} (hr : 1 ≤ r) (θ : Params) (xa da dh : ℤ) :
    FA r θ xa da dh =
      (∑ xh ∈ Finset.range (2 ^ r), V r θ xa xh da dh) / 2 ^ r := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  exact FA_eq_sum r' θ xa da dh

/-- `FH` with the parity filter removed, `r ≥ 1` form. -/
theorem FH_eq_sum' {r : ℕ} (hr : 1 ≤ r) (θ : Params) (xh da dh : ℤ) :
    FH r θ xh da dh =
      (∑ xa ∈ Finset.range (2 ^ r), V r θ xa xh da dh) / 2 ^ r := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  exact FH_eq_sum r' θ xh da dh

/-- Equal residues in `[0, N)` from `N ∣ b - a`. -/
theorem eq_of_dvd_sub_of_mem {N a b : ℤ} (hN : 0 < N) (h : N ∣ b - a)
    (ha : 0 ≤ a) (ha' : a < N) (hb : 0 ≤ b) (hb' : b < N) : a = b := by
  obtain ⟨k, hk⟩ := h
  have hk0 : k = 0 := by
    by_contra hk0
    have h1 : 1 ≤ |k| := by have := abs_pos.mpr hk0; omega
    have h2 : |b - a| = N * |k| := by
      rw [hk, abs_mul, abs_of_pos hN]
    have h3 : N ≤ |b - a| := by
      rw [h2]
      calc N = N * 1 := (mul_one N).symm
      _ ≤ N * |k| := by exact mul_le_mul_of_nonneg_left h1 hN.le
    have h4 : |b - a| < N := abs_lt.mpr ⟨by omega, by omega⟩
    omega
  rw [hk0, mul_zero] at hk
  omega

/-- `nextResidue` lands in `[0, 2^r)`. -/
theorem nextResidue_nonneg (x d : ℤ) (r c : ℕ) :
    0 ≤ nextResidue x d r c := by
  unfold nextResidue
  exact Int.emod_nonneg _ (by positivity)

theorem nextResidue_lt (x d : ℤ) (r c : ℕ) :
    nextResidue x d r c < 2 ^ r := by
  unfold nextResidue
  exact Int.emod_lt_of_pos _ (by positivity)

/-- On a fixed parity class mod `2^(r+1)`, `nextResidue · dh r c`
is injective: `T(z) mod 2^r` and the parity of `z` determine
`z mod 2^(r+1)` (odd branch uses `gcd(3, 2^(r+1)) = 1`). -/
theorem nextResidue_injOn_filter (r : ℕ) (dh : ℤ) (c p : ℕ) :
    ∀ x1 ∈ (Finset.range (2 ^ (r + 1))).filter (fun xh => xh % 2 = p),
    ∀ x2 ∈ (Finset.range (2 ^ (r + 1))).filter (fun xh => xh % 2 = p),
      nextResidue x1 dh r c = nextResidue x2 dh r c → x1 = x2 := by
  intro x1 hx1 x2 hx2 h
  simp only [Finset.mem_filter, Finset.mem_range] at hx1 hx2
  obtain ⟨hx1lt, hx1par⟩ := hx1
  obtain ⟨hx2lt, hx2par⟩ := hx2
  set N : ℤ := 2 ^ (r + 1) with hNdef
  set M : ℤ := 2 ^ r with hMdef
  have hM : 0 < M := by positivity
  have hN : 0 < N := by positivity
  have hNM : N = 2 * M := by
    rw [hNdef, hMdef, pow_succ]; ring
  set z1 : ℤ := ((x1 : ℤ) + c * dh) % N with hz1def
  set z2 : ℤ := ((x2 : ℤ) + c * dh) % N with hz2def
  have hz1 : 0 ≤ z1 ∧ z1 < N :=
    ⟨Int.emod_nonneg _ hN.ne', Int.emod_lt_of_pos _ hN⟩
  have hz2 : 0 ≤ z2 ∧ z2 < N :=
    ⟨Int.emod_nonneg _ hN.ne', Int.emod_lt_of_pos _ hN⟩
  have hpar : z1 % 2 = z2 % 2 := by
    have e1 : z1 % 2 = ((x1 : ℤ) + c * dh) % 2 := bit_emod_pow _ r
    have e2 : z2 % 2 = ((x2 : ℤ) + c * dh) % 2 := bit_emod_pow _ r
    rw [e1, e2]
    have hx1' : (x1 : ℤ) % 2 = p := by
      have := hx1par
      omega
    have hx2' : (x2 : ℤ) % 2 = p := by
      have := hx2par
      omega
    omega
  have hstep : stepResidue z1 % M = stepResidue z2 % M := h
  have hz : z1 = z2 := by
    rcases bit_mem z1 with h0 | h1
    · have h20 : z2 % 2 = 0 := by omega
      have s1 : stepResidue z1 = z1 / 2 := by
        unfold stepResidue
        rw [if_neg (by omega)]
      have s2 : stepResidue z2 = z2 / 2 := by
        unfold stepResidue
        rw [if_neg (by omega)]
      rw [s1, s2] at hstep
      have b1 : z1 / 2 % M = z1 / 2 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      have b2 : z2 / 2 % M = z2 / 2 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [b1, b2] at hstep
      omega
    · have h21 : z2 % 2 = 1 := by omega
      have s1 : stepResidue z1 = (3 * z1 + 1) / 2 := by
        unfold stepResidue
        rw [if_pos h1]
      have s2 : stepResidue z2 = (3 * z2 + 1) / 2 := by
        unfold stepResidue
        rw [if_pos h21]
      rw [s1, s2] at hstep
      have hdvd : M ∣ (3 * z2 + 1) / 2 - (3 * z1 + 1) / 2 := by
        have hmod : (3 * z1 + 1) / 2 ≡ (3 * z2 + 1) / 2 [ZMOD M] := hstep
        exact Int.modEq_iff_dvd.mp hmod
      obtain ⟨k, hk⟩ := hdvd
      have h3 : N ∣ 3 * (z2 - z1) := by
        refine ⟨k, ?_⟩
        have e1 : 2 * ((3 * z1 + 1) / 2) = 3 * z1 + 1 := by omega
        have e2 : 2 * ((3 * z2 + 1) / 2) = 3 * z2 + 1 := by omega
        have : 3 * (z2 - z1) = 2 * (M * k) := by omega
        rw [this, hNM]
        ring
      have h23 : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
      have hcop : IsCoprime N 3 := by
        rw [hNdef]
        exact h23.pow_left
      have hdvd' : N ∣ z2 - z1 := hcop.dvd_of_dvd_mul_left h3
      exact eq_of_dvd_sub_of_mem hN hdvd' hz1.1 hz1.2 hz2.1 hz2.2
  have hdvd : N ∣ (x2 : ℤ) - x1 := by
    have e : ((x2 : ℤ) + c * dh) % N = ((x1 : ℤ) + c * dh) % N := hz.symm
    have hmod : (x1 : ℤ) + c * dh ≡ (x2 : ℤ) + c * dh [ZMOD N] := e.symm
    have := Int.modEq_iff_dvd.mp hmod
    have heq : (x2 : ℤ) + c * dh - ((x1 : ℤ) + c * dh) = (x2 : ℤ) - x1 := by
      ring
    rwa [heq] at this
  have hx : (x1 : ℤ) = x2 := by
    apply eq_of_dvd_sub_of_mem hN hdvd (by positivity) _ (by positivity) _
    · have : (x1 : ℤ) < 2 ^ (r + 1) := by exact_mod_cast hx1lt
      exact this
    · have : (x2 : ℤ) < 2 ^ (r + 1) := by exact_mod_cast hx2lt
      exact this
  exact_mod_cast hx

/-- The parity class `xh ≡ p (mod 2)` in `range (2^(r+1))` has
`2^r` elements. -/
theorem card_filter_parity (r p : ℕ) (hp : p < 2) :
    ((Finset.range (2 ^ (r + 1))).filter (fun xh => xh % 2 = p)).card
      = 2 ^ r := by
  have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
  rw [← Finset.card_range (2 ^ r)]
  apply Finset.card_bij (fun xh _ => xh / 2)
  · intro xh hxh
    simp only [Finset.mem_filter, Finset.mem_range] at hxh
    simp only [Finset.mem_range]
    change xh / 2 < 2 ^ r
    omega
  · intro x1 hx1 x2 hx2 h
    simp only [Finset.mem_filter, Finset.mem_range] at hx1 hx2
    change x1 / 2 = x2 / 2 at h
    omega
  · intro k hk
    simp only [Finset.mem_range] at hk
    refine ⟨2 * k + p, ?_, by change (2 * k + p) / 2 = k; omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    omega

/-- Summing over a parity class through `nextResidue` is summing
over all residues mod `2^r`: the map is a permutation. -/
theorem sum_nextResidue_filter (r : ℕ) (dh : ℤ) (c p : ℕ) (hp : p < 2)
    (f : ℤ → ℚ) :
    (∑ xh ∈ (Finset.range (2 ^ (r + 1))).filter (fun xh => xh % 2 = p),
      f (nextResidue xh dh r c))
      = ∑ yh ∈ Finset.range (2 ^ r), f yh := by
  set s := (Finset.range (2 ^ (r + 1))).filter (fun xh => xh % 2 = p) with hsdef
  set g : ℕ → ℤ := fun xh => nextResidue xh dh r c with hgdef
  have hinj : ∀ x ∈ s, ∀ y ∈ s, g x = g y → x = y :=
    nextResidue_injOn_filter r dh c p
  have himage : s.image g
      = (Finset.range (2 ^ r)).map
          ⟨fun n : ℕ => (n : ℤ), fun a b h => by simpa using h⟩ := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      simp only [Finset.mem_image] at hy
      obtain ⟨xh, -, rfl⟩ := hy
      simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      refine ⟨(g xh).toNat, ?_, Int.toNat_of_nonneg (nextResidue_nonneg _ _ _ _)⟩
      have hlt : g xh < 2 ^ r := nextResidue_lt _ _ _ _
      have hnn : 0 ≤ g xh := nextResidue_nonneg _ _ _ _
      have hcast : ((2 ^ r : ℕ) : ℤ) = (2 : ℤ) ^ r := by push_cast; ring
      have hto : ((g xh).toNat : ℤ) = g xh := Int.toNat_of_nonneg hnn
      omega
    · have hcard : s.card = 2 ^ r := card_filter_parity r p hp
      rw [Finset.card_map, Finset.card_range,
        Finset.card_image_iff.mpr hinj, hcard]
  calc (∑ xh ∈ s, f (g xh))
      = ∑ y ∈ s.image g, f y := (Finset.sum_image hinj).symm
    _ = ∑ y ∈ (Finset.range (2 ^ r)).map
          ⟨fun n : ℕ => (n : ℤ), fun a b h => by simpa using h⟩, f y := by
        rw [himage]
    _ = ∑ yh ∈ Finset.range (2 ^ r), f yh := by
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro x _
        rfl

/-- Value of the `bita = b` lift after averaging out the next
residue and applying the induction hypothesis at depth `r`. -/
def stepVal (θ : Params) (r : ℕ) (b : ℤ) : ℚ :=
  if alive θ b (1 - b) then
    factor θ b (1 - b) * FA r (nextParams θ b (1 - b)) 0 1 1
  else 0

/-- One induction step for `FA`: given depth-`r` independence,
`FA (r+1)` is the average of the two lift values. -/
theorem FA_succ_eq {r : ℕ} (hr : 1 ≤ r) (θ : Params) (xa da dh : ℤ)
    (hda : Odd da) (hdh : Odd dh)
    (hIH : ∀ (θ' : Params) (ya da' dh' : ℤ), Odd da' → Odd dh' →
      FA r θ' ya da' dh' = FA r θ' 0 1 1) :
    FA (r + 1) θ xa da dh = (stepVal θ r 0 + stepVal θ r 1) / 2 := by
  set p : ℕ := (1 - xa % 2).toNat with hpdef
  have hp : p < 2 := by
    rcases bit_mem xa with h | h <;> simp [hpdef, h]
  set s := (Finset.range (2 ^ (r + 1))).filter (fun xh => xh % 2 = p) with hsdef
  have hpar_of_mem : ∀ xh ∈ s, xa % 2 ≠ (xh : ℤ) % 2 := by
    intro xh hxh
    simp only [hsdef, Finset.mem_filter, Finset.mem_range] at hxh
    rcases bit_mem xa with h | h <;> simp [hpdef, h] at hxh ⊢ <;> omega
  have hsum_range :
      (∑ xh ∈ Finset.range (2 ^ (r + 1)), V (r + 1) θ xa xh da dh)
        = ∑ xh ∈ s, V (r + 1) θ xa xh da dh := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro xh hxmem hxnot
    simp only [Finset.mem_range] at hxmem
    simp only [hsdef, Finset.mem_filter, Finset.mem_range, not_and] at hxnot
    have hne := hxnot hxmem
    have hpar : xa % 2 = (xh : ℤ) % 2 := by
      rcases bit_mem xa with h | h <;>
        simp [hpdef, h] at hne ⊢ <;> omega
    exact V_eq_zero_of_parity_eq r θ xa xh da dh hpar
  have hinner : ∀ c ∈ Finset.range 2,
      (∑ xh ∈ s, term r θ xa xh da dh c)
        = 2 ^ r * stepVal θ r (bitOf xa da r c) := by
    intro c hc
    simp only [Finset.mem_range] at hc
    set bita : ℤ := bitOf xa da r c with hbitadef
    have hterm : ∀ xh ∈ s, term r θ xa xh da dh c
        = if alive θ bita (1 - bita) then
            factor θ bita (1 - bita) *
              V r (nextParams θ bita (1 - bita)) (nextResidue xa da r c)
                (nextResidue xh dh r c) (nextDiff da bita r)
                (nextDiff dh (1 - bita) r)
          else 0 := by
      intro xh hxh
      have hbith : bitOf xh dh r c = 1 - bita :=
        lift_bits_differ r xa xh da dh hda hdh (hpar_of_mem xh hxh) c hc
      simp only [term, hbith, ← hbitadef]
    calc (∑ xh ∈ s, term r θ xa xh da dh c)
        = ∑ xh ∈ s, (if alive θ bita (1 - bita) then
            factor θ bita (1 - bita) *
              V r (nextParams θ bita (1 - bita)) (nextResidue xa da r c)
                (nextResidue xh dh r c) (nextDiff da bita r)
                (nextDiff dh (1 - bita) r)
          else 0) := Finset.sum_congr rfl hterm
      _ = 2 ^ r * stepVal θ r bita := by
        by_cases halive : alive θ bita (1 - bita)
        · rw [Finset.sum_congr rfl (fun xh _ => if_pos halive),
            ← Finset.mul_sum,
            sum_nextResidue_filter r dh c p hp
              (fun yh => V r (nextParams θ bita (1 - bita))
                (nextResidue xa da r c) yh (nextDiff da bita r)
                (nextDiff dh (1 - bita) r))]
          have hsum : (∑ yh ∈ Finset.range (2 ^ r),
                V r (nextParams θ bita (1 - bita)) (nextResidue xa da r c) yh
                  (nextDiff da bita r) (nextDiff dh (1 - bita) r))
              = 2 ^ r * FA r (nextParams θ bita (1 - bita))
                  (nextResidue xa da r c) (nextDiff da bita r)
                  (nextDiff dh (1 - bita) r) := by
            rw [FA_eq_sum' hr]
            field_simp
          have hda' : Odd (nextDiff da bita r) := odd_next_diff da hda bita r hr
          have hdh' : Odd (nextDiff dh (1 - bita) r) :=
            odd_next_diff dh hdh (1 - bita) r hr
          rw [hsum, hIH _ _ _ _ hda' hdh']
          unfold stepVal
          rw [if_pos halive]
          ring
        · rw [Finset.sum_congr rfl (fun xh _ => if_neg halive)]
          simp [stepVal, halive]
  have htotal :
      (∑ xh ∈ Finset.range (2 ^ (r + 1)), V (r + 1) θ xa xh da dh)
        = 2 ^ r * (stepVal θ r 0 + stepVal θ r 1) := by
    calc (∑ xh ∈ Finset.range (2 ^ (r + 1)), V (r + 1) θ xa xh da dh)
        = ∑ xh ∈ s, V (r + 1) θ xa xh da dh := hsum_range
      _ = ∑ xh ∈ s, ∑ c ∈ Finset.range 2, term r θ xa xh da dh c :=
          Finset.sum_congr rfl (fun xh hxh =>
            V_succ r (by omega) θ xa xh da dh (hpar_of_mem xh hxh))
      _ = ∑ c ∈ Finset.range 2, ∑ xh ∈ s, term r θ xa xh da dh c :=
          Finset.sum_comm
      _ = ∑ c ∈ Finset.range 2, 2 ^ r * stepVal θ r (bitOf xa da r c) :=
          Finset.sum_congr rfl hinner
      _ = 2 ^ r * (stepVal θ r 0 + stepVal θ r 1) := by
        have hb0 : bitOf xa da r 0 = xa % 2 := by
          simp only [bitOf, Nat.cast_zero, zero_mul, add_zero]
          exact bit_emod_pow xa r
        have hb1 : bitOf xa da r 1 = 1 - xa % 2 := by
          simp only [bitOf, Nat.cast_one, one_mul]
          rw [bit_emod_pow]
          exact bit_add_odd xa da hda
        norm_num [Finset.sum_range_succ, hb0, hb1]
        rcases bit_mem xa with h | h <;> simp [h] <;> ring
  rw [FA_eq_sum r, htotal, pow_succ,
    mul_div_mul_left _ _ (by positivity : (2 : ℚ) ^ r ≠ 0)]

/-- One induction step for `FH`, symmetric to `FA_succ_eq`. -/
theorem FH_succ_eq {r : ℕ} (hr : 1 ≤ r) (θ : Params) (xh da dh : ℤ)
    (hda : Odd da) (hdh : Odd dh)
    (hIH : ∀ (θ' : Params) (yh da' dh' : ℤ), Odd da' → Odd dh' →
      FH r θ' yh da' dh' = FA r θ' 0 1 1) :
    FH (r + 1) θ xh da dh = (stepVal θ r 0 + stepVal θ r 1) / 2 := by
  set p : ℕ := (1 - xh % 2).toNat with hpdef
  have hp : p < 2 := by
    rcases bit_mem xh with h | h <;> simp [hpdef, h]
  set s := (Finset.range (2 ^ (r + 1))).filter (fun xa => xa % 2 = p) with hsdef
  have hpar_of_mem : ∀ xa ∈ s, (xa : ℤ) % 2 ≠ xh % 2 := by
    intro xa hxa
    simp only [hsdef, Finset.mem_filter, Finset.mem_range] at hxa
    rcases bit_mem xh with h | h <;> simp [hpdef, h] at hxa ⊢ <;> omega
  have hsum_range :
      (∑ xa ∈ Finset.range (2 ^ (r + 1)), V (r + 1) θ xa xh da dh)
        = ∑ xa ∈ s, V (r + 1) θ xa xh da dh := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro xa hxmem hxnot
    simp only [Finset.mem_range] at hxmem
    simp only [hsdef, Finset.mem_filter, Finset.mem_range, not_and] at hxnot
    have hne := hxnot hxmem
    have hpar : (xa : ℤ) % 2 = xh % 2 := by
      rcases bit_mem xh with h | h <;>
        simp [hpdef, h] at hne ⊢ <;> omega
    exact V_eq_zero_of_parity_eq r θ xa xh da dh hpar
  have hinner : ∀ c ∈ Finset.range 2,
      (∑ xa ∈ s, term r θ xa xh da dh c)
        = 2 ^ r * stepVal θ r (1 - bitOf xh dh r c) := by
    intro c hc
    simp only [Finset.mem_range] at hc
    set bith : ℤ := bitOf xh dh r c with hbithdef
    have hterm : ∀ xa ∈ s, term r θ xa xh da dh c
        = if alive θ (1 - bith) bith then
            factor θ (1 - bith) bith *
              V r (nextParams θ (1 - bith) bith) (nextResidue xa da r c)
                (nextResidue xh dh r c) (nextDiff da (1 - bith) r)
                (nextDiff dh bith r)
          else 0 := by
      intro xa hxa
      have hb : bith = 1 - bitOf xa da r c :=
        lift_bits_differ r xa xh da dh hda hdh (hpar_of_mem xa hxa) c hc
      have hbita : bitOf xa da r c = 1 - bith := by
        have hmem : bitOf xa da r c = 0 ∨ bitOf xa da r c = 1 := bit_mem _
        omega
      simp only [term, hbita, ← hbithdef]
    calc (∑ xa ∈ s, term r θ xa xh da dh c)
        = ∑ xa ∈ s, (if alive θ (1 - bith) bith then
            factor θ (1 - bith) bith *
              V r (nextParams θ (1 - bith) bith) (nextResidue xa da r c)
                (nextResidue xh dh r c) (nextDiff da (1 - bith) r)
                (nextDiff dh bith r)
          else 0) := Finset.sum_congr rfl hterm
      _ = 2 ^ r * stepVal θ r (1 - bith) := by
        by_cases halive : alive θ (1 - bith) bith
        · rw [Finset.sum_congr rfl (fun xa _ => if_pos halive),
            ← Finset.mul_sum,
            sum_nextResidue_filter r da c p hp
              (fun ya => V r (nextParams θ (1 - bith) bith) ya
                (nextResidue xh dh r c) (nextDiff da (1 - bith) r)
                (nextDiff dh bith r))]
          have hsum : (∑ ya ∈ Finset.range (2 ^ r),
                V r (nextParams θ (1 - bith) bith) ya (nextResidue xh dh r c)
                  (nextDiff da (1 - bith) r) (nextDiff dh bith r))
              = 2 ^ r * FH r (nextParams θ (1 - bith) bith)
                  (nextResidue xh dh r c) (nextDiff da (1 - bith) r)
                  (nextDiff dh bith r) := by
            rw [FH_eq_sum' hr]
            field_simp
          have hda' : Odd (nextDiff da (1 - bith) r) :=
            odd_next_diff da hda (1 - bith) r hr
          have hdh' : Odd (nextDiff dh bith r) := odd_next_diff dh hdh bith r hr
          rw [hsum, hIH _ _ _ _ hda' hdh']
          unfold stepVal
          rw [show (1 : ℤ) - (1 - bith) = bith by ring, if_pos halive]
          ring
        · rw [Finset.sum_congr rfl (fun xa _ => if_neg halive)]
          unfold stepVal
          rw [show (1 : ℤ) - (1 - bith) = bith by ring, if_neg halive]
          simp
  have htotal :
      (∑ xa ∈ Finset.range (2 ^ (r + 1)), V (r + 1) θ xa xh da dh)
        = 2 ^ r * (stepVal θ r 0 + stepVal θ r 1) := by
    calc (∑ xa ∈ Finset.range (2 ^ (r + 1)), V (r + 1) θ xa xh da dh)
        = ∑ xa ∈ s, V (r + 1) θ xa xh da dh := hsum_range
      _ = ∑ xa ∈ s, ∑ c ∈ Finset.range 2, term r θ xa xh da dh c :=
          Finset.sum_congr rfl (fun xa hxa =>
            V_succ r (by omega) θ xa xh da dh (hpar_of_mem xa hxa))
      _ = ∑ c ∈ Finset.range 2, ∑ xa ∈ s, term r θ xa xh da dh c :=
          Finset.sum_comm
      _ = ∑ c ∈ Finset.range 2, 2 ^ r * stepVal θ r (1 - bitOf xh dh r c) :=
          Finset.sum_congr rfl hinner
      _ = 2 ^ r * (stepVal θ r 0 + stepVal θ r 1) := by
        have hb0 : bitOf xh dh r 0 = xh % 2 := by
          simp only [bitOf, Nat.cast_zero, zero_mul, add_zero]
          exact bit_emod_pow xh r
        have hb1 : bitOf xh dh r 1 = 1 - xh % 2 := by
          simp only [bitOf, Nat.cast_one, one_mul]
          rw [bit_emod_pow]
          exact bit_add_odd xh dh hdh
        norm_num [Finset.sum_range_succ, hb0, hb1]
        rcases bit_mem xh with h | h <;> simp [h] <;> ring
  rw [FH_eq_sum r, htotal, pow_succ,
    mul_div_mul_left _ _ (by positivity : (2 : ℚ) ^ r ≠ 0)]

/-- Marginal degeneracy at every depth `r ≥ 1`: `FA = FH` for odd
differences, regardless of residues. -/
theorem FA_eq_FH_succ (k : ℕ) (θ : Params) (xa xh da dh da' dh' : ℤ)
    (hda : Odd da) (hdh : Odd dh) (hda' : Odd da') (hdh' : Odd dh') :
    FA (k + 1) θ xa da dh = FH (k + 1) θ xh da' dh' := by
  induction k generalizing θ xa xh da dh da' dh' with
  | zero =>
      show FA 1 θ xa da dh = FH 1 θ xh da' dh'
      rw [FA_one, FH_one]
  | succ k ih =>
      have hr : 1 ≤ k + 1 := by omega
      have hFA : ∀ (θ' : Params) (ya e f : ℤ), Odd e → Odd f →
          FA (k + 1) θ' ya e f = FA (k + 1) θ' 0 1 1 := by
        intro θ' ya e f he hf
        rw [ih θ' ya 0 e f 1 1 he hf odd_one_int odd_one_int,
          ← ih θ' 0 0 1 1 1 1 odd_one_int odd_one_int odd_one_int odd_one_int]
      have hFH : ∀ (θ' : Params) (yh e f : ℤ), Odd e → Odd f →
          FH (k + 1) θ' yh e f = FA (k + 1) θ' 0 1 1 := by
        intro θ' yh e f he hf
        exact (ih θ' 0 yh 1 1 e f odd_one_int odd_one_int he hf).symm
      rw [FA_succ_eq hr θ xa da dh hda hdh hFA,
        FH_succ_eq hr θ xh da' dh' hda' hdh' hFH]

/-- Marginal degeneracy, `r ≥ 1` form. -/
theorem FA_eq_FH {r : ℕ} (hr : 1 ≤ r) (θ : Params) (xa xh da dh da' dh' : ℤ)
    (hda : Odd da) (hdh : Odd dh) (hda' : Odd da') (hdh' : Odd dh') :
    FA r θ xa da dh = FH r θ xh da' dh' := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  exact FA_eq_FH_succ k θ xa xh da dh da' dh' hda hdh hda' hdh'

/-- `FA` is independent of the residue and the odd differences. -/
theorem FA_indep {r : ℕ} (hr : 1 ≤ r) (θ : Params) (xa xa' da dh da' dh' : ℤ)
    (hda : Odd da) (hdh : Odd dh) (hda' : Odd da') (hdh' : Odd dh') :
    FA r θ xa da dh = FA r θ xa' da' dh' := by
  rw [FA_eq_FH hr θ xa 0 da dh 1 1 hda hdh odd_one_int odd_one_int,
    ← FA_eq_FH hr θ xa' 0 da' dh' 1 1 hda' hdh' odd_one_int odd_one_int]

/-- `FH` is independent of the residue and the odd differences. -/
theorem FH_indep {r : ℕ} (hr : 1 ≤ r) (θ : Params) (xh xh' da dh da' dh' : ℤ)
    (hda : Odd da) (hdh : Odd dh) (hda' : Odd da') (hdh' : Odd dh') :
    FH r θ xh da dh = FH r θ xh' da' dh' := by
  rw [← FA_eq_FH hr θ 0 xh 1 1 da dh odd_one_int odd_one_int hda hdh,
    FA_eq_FH hr θ 0 xh' 1 1 da' dh' odd_one_int odd_one_int hda' hdh']

/-- The script's depth: `r = 4` marginals agree. -/
theorem FA_four_eq_FH_four (θ : Params) (xa xh da dh da' dh' : ℤ)
    (hda : Odd da) (hdh : Odd dh) (hda' : Odd da') (hdh' : Odd dh') :
    FA 4 θ xa da dh = FH 4 θ xh da' dh' :=
  FA_eq_FH (by norm_num) θ xa xh da dh da' dh' hda hdh hda' hdh'

end AHMarginal
