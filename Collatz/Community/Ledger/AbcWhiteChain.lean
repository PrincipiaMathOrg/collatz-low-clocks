import Mathlib
import Collatz.Community.Ledger.AbcDepthBound

set_option autoImplicit false

/-!
# DB′ ⇒ every block path has `≥ W(L)` white blocks, with `W(L) → ∞` (abc-shape chaining)

**Role.** This is the run-shrink and chaining step (§6.3–§7 of `uN1/PROOF.md`, redone for the abc-shape
bound in `abcchain/CHAIN_ABC.md`) of the upper-arm equidistribution argument (findings n-da854fcc76).
The supermartingale step (§5 of the paper) gives `M(9̄s)/|V_L| ≤ (1 - η/64)^W` once every path has at
least `W` white blocks. This file proves that bound with `W = W(L) → ∞`, *given DB′ as a hypothesis*.
DB′ follows from the released abc statement (`dbPrime_of_abc`; `white_tendsto_of_abc` composes the two).
That is the depth input toward the 1/1000 share and `noDivergentOrbit`.

**Abstract block model (`BlockPath s`).** Fix the frequency `s` (odd). Blocks `j < B` carry:
* a depth `e j`, dropping by exactly 4 per block;
* an exponent `m j = c_{t_j} + 5`, nondecreasing, rising by at most 4 per block;
* an odd signed residue `r j` with `2^(e j) ∣ 3^(m j) r j - s` (the residue of `s·3^{-m_j}` mod `2^{e_j}`);
* a colour: `black j` forces `128 |r j| < 2^(e j)` (black threshold `ε₀ = 1/128 < 1/97`);
* the ballot bound `2^(4j+6) < 3^(m j)`.

`AtLevel c₀ L` records the size relations of the paper (`e 0 ≤ L + c₀`, `L ≤ 4B + c₀`, `m j ≤ L + c₀`);
the paper's blocks satisfy them with `c₀ = 9`.

**Proof outline.**
* Consecutive black blocks have equal `3^(m j) r j` (`pair_step`, since `16 + 81 < 128`).
* So a black interval `[j₀, j₁]` gives `2^(e j₀) ∣ 3^J r - s` with `J = m j₁`, `r = r j₁`.
* DB′ then bounds the length: `4(j₁ - j₀)(n+2) < q(n,s) + 3(L + c₀)` (`black_run_length`).
  The dependent case `3^J r = s` is handled by the ballot bound.
* Windows of `w ≈ 3L/(16N)` blocks therefore each contain a white block (pigeonhole), so `W ≥ N`
  once `L ≥ L₀(N, s, c₀)`.
-/

namespace Collatz.AbcChain

open Filter

/-- Abstract block path at frequency `s` (see the module docstring). -/
structure BlockPath (s : ℤ) where
  B : ℕ
  e : ℕ → ℕ
  m : ℕ → ℕ
  r : ℕ → ℤ
  black : ℕ → Prop
  e_step : ∀ j, j + 1 < B → e j = e (j + 1) + 4
  m_step : ∀ j, j + 1 < B → m j ≤ m (j + 1) ∧ m (j + 1) ≤ m j + 4
  r_odd : ∀ j, j < B → Odd (r j)
  cong : ∀ j, j < B → (2 : ℤ) ^ (e j) ∣ 3 ^ (m j) * r j - s
  black_small : ∀ j, j < B → black j → 128 * |r j| < 2 ^ (e j)
  ballot : ∀ j, j < B → 2 ^ (4 * j + 6) < 3 ^ (m j)

namespace BlockPath

variable {s : ℤ} (p : BlockPath s)

/-- Number of white (non-black) blocks. -/
noncomputable def whiteCount : ℕ := by
  classical exact ((Finset.range p.B).filter (fun j => ¬ p.black j)).card

/-- Size relations at level `L` with slack `c₀`. -/
def AtLevel (c₀ L : ℕ) : Prop :=
  p.e 0 ≤ L + c₀ ∧ L ≤ 4 * p.B + c₀ ∧ ∀ j, j < p.B → p.m j ≤ L + c₀

lemma e_add (j₀ k : ℕ) (hk : j₀ + k < p.B) : p.e j₀ = p.e (j₀ + k) + 4 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih (by omega), p.e_step (j₀ + k) (by omega)]; ring

lemma e_le_e0 (j : ℕ) (hj : j < p.B) : p.e j ≤ p.e 0 := by
  have := p.e_add 0 j (by omega); simp at this; omega

/-- **Pair step.** Two consecutive black blocks have equal `3^(m j) r j`. -/
lemma pair_step (j : ℕ) (hj : j + 1 < p.B) (hb0 : p.black j) (hb1 : p.black (j + 1)) :
    3 ^ (p.m j) * p.r j = 3 ^ (p.m (j + 1)) * p.r (j + 1) := by
  obtain ⟨hm1, hm2⟩ := p.m_step j hj
  obtain ⟨a, ha⟩ : ∃ a, p.m (j + 1) = p.m j + a := ⟨p.m (j + 1) - p.m j, by omega⟩
  have ha4 : a ≤ 4 := by omega
  set e' := p.e (j + 1)
  have he : p.e j = e' + 4 := p.e_step j hj
  have c0 := p.cong j (by omega)
  have c1 := p.cong (j + 1) hj
  rw [he] at c0
  have c0' : (2 : ℤ) ^ e' ∣ 3 ^ (p.m j) * p.r j - s :=
    dvd_trans (pow_dvd_pow 2 (by omega)) c0
  have hdiff : (2 : ℤ) ^ e' ∣ 3 ^ (p.m j) * (p.r j - 3 ^ a * p.r (j + 1)) := by
    have := dvd_sub c0' c1
    rw [ha, pow_add] at this
    have e2 : 3 ^ p.m j * p.r j - s - (3 ^ p.m j * 3 ^ a * p.r (j + 1) - s) =
        3 ^ p.m j * (p.r j - 3 ^ a * p.r (j + 1)) := by ring
    rwa [e2] at this
  have hcop : IsCoprime ((2 : ℤ) ^ e') (3 ^ (p.m j)) := by
    apply IsCoprime.pow
    rw [Int.isCoprime_iff_gcd_eq_one]; rfl
  have hd : (2 : ℤ) ^ e' ∣ p.r j - 3 ^ a * p.r (j + 1) := hcop.dvd_of_dvd_mul_left hdiff
  have s0 := p.black_small j (by omega) hb0
  have s1 : 128 * |p.r (j + 1)| < 2 ^ e' := p.black_small (j + 1) hj hb1
  rw [he] at s0
  have h3a : (3 : ℤ) ^ a ≤ 81 := by
    calc (3 : ℤ) ^ a ≤ 3 ^ 4 := pow_le_pow_right₀ (by norm_num) ha4
      _ = 81 := by norm_num
  have h3a0 : (0 : ℤ) ≤ 3 ^ a := by positivity
  have hpow : (2 : ℤ) ^ (e' + 4) = 16 * 2 ^ e' := by rw [pow_add]; ring
  rw [hpow] at s0
  have hab : |p.r j - 3 ^ a * p.r (j + 1)| < 2 ^ e' := by
    have t1 : |p.r j - 3 ^ a * p.r (j + 1)| ≤ |p.r j| + 3 ^ a * |p.r (j + 1)| := by
      calc |p.r j - 3 ^ a * p.r (j + 1)| ≤ |p.r j| + |3 ^ a * p.r (j + 1)| := abs_sub _ _
        _ = |p.r j| + 3 ^ a * |p.r (j + 1)| := by rw [abs_mul, abs_of_nonneg h3a0]
    have t2 : 3 ^ a * |p.r (j + 1)| ≤ 81 * |p.r (j + 1)| :=
      mul_le_mul_of_nonneg_right h3a (abs_nonneg _)
    have hpos : (0 : ℤ) < 2 ^ e' := by positivity
    linarith
  have h0 := Int.eq_zero_of_abs_lt_dvd hd hab
  rw [ha, pow_add]
  have : p.r j = 3 ^ a * p.r (j + 1) := by linarith
  rw [this]; ring

/-- **Run telescoping.** Along a black interval `[j₀, j₀ + k]`, `3^(m j) r j` is constant. -/
lemma run_const (j₀ k : ℕ) (hk : j₀ + k < p.B)
    (hblk : ∀ j, j₀ ≤ j → j ≤ j₀ + k → p.black j) :
    3 ^ (p.m j₀) * p.r j₀ = 3 ^ (p.m (j₀ + k)) * p.r (j₀ + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih (by omega) (fun j h1 h2 => hblk j h1 (by omega))]
    exact p.pair_step (j₀ + k) (by omega) (hblk _ (by omega) (by omega)) (hblk _ (by omega) (by omega))

end BlockPath

/-- Constant in the run-length bound. -/
def runConst (n K : ℕ) (s : ℤ) : ℤ :=
  2 * 6 ^ (n + 2) * (K : ℤ) ^ (n + 1) * |s| ^ (2 * n + 4) + |s| ^ (n + 2)

lemma runConst_nonneg (n K : ℕ) (s : ℤ) : 0 ≤ runConst n K s := by
  unfold runConst; positivity

namespace BlockPath

variable {s : ℤ} (p : BlockPath s)

/-- **Run shrink under DB′.** A black interval `[j₀, j₀ + k]` satisfies
`2^(4k(n+2)) ≤ runConst n K s · 2^(e (j₀+k)) · 4^(m (j₀+k))`. -/
lemma black_run_pow (n K : ℕ) (hK : DBPrimeAt n K) (hs : Odd s) (j₀ k : ℕ) (hk : j₀ + k < p.B)
    (hblk : ∀ j, j₀ ≤ j → j ≤ j₀ + k → p.black j) :
    (2 : ℤ) ^ (4 * k * (n + 2)) ≤
      runConst n K s * 2 ^ (p.e (j₀ + k)) * 4 ^ (p.m (j₀ + k)) := by
  set j₁ := j₀ + k
  set e₁ := p.e j₁
  set J := p.m j₁
  set r := p.r j₁
  have he : p.e j₀ = e₁ + 4 * k := p.e_add j₀ k hk
  have hP := p.run_const j₀ k hk hblk
  have hdvd : (2 : ℤ) ^ (p.e j₀) ∣ 3 ^ J * r - s := by
    have := p.cong j₀ (by omega); rwa [hP] at this
  have hr1 : 1 ≤ |r| := Int.one_le_abs (by rintro h; have := p.r_odd j₁ hk; rw [← show r = p.r j₁ from rfl, h] at this; simp at this)
  have hs1 : 1 ≤ |s| := Int.one_le_abs (by rintro rfl; simp at hs)
  have hrb : |r| ≤ 2 ^ e₁ := by
    have := p.black_small j₁ hk (hblk j₁ (by omega) le_rfl); linarith
  have h2e1 : (1 : ℤ) ≤ 2 ^ e₁ := one_le_pow₀ (by norm_num)
  have h4J : (1 : ℤ) ≤ 4 ^ J := one_le_pow₀ (by norm_num)
  have hQ := runConst_nonneg n K s
  by_cases heq : 3 ^ J * r = s
  · -- dependent case: `3^J ∣ s`, and the ballot bound pins `j₁`.
    have h3s : (3 : ℤ) ^ J ≤ |s| :=
      Int.le_of_dvd (by linarith) ((dvd_abs _ _).mpr ⟨r, heq.symm⟩)
    have hbal : (2 : ℤ) ^ (4 * j₁ + 6) < 3 ^ J := by exact_mod_cast p.ballot j₁ hk
    have h2k : (2 : ℤ) ^ (4 * k) ≤ |s| := by
      have : (2 : ℤ) ^ (4 * k) ≤ 2 ^ (4 * j₁ + 6) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    calc (2 : ℤ) ^ (4 * k * (n + 2)) = ((2 : ℤ) ^ (4 * k)) ^ (n + 2) := by rw [pow_mul]
      _ ≤ |s| ^ (n + 2) := pow_le_pow_left₀ (by positivity) h2k _
      _ ≤ runConst n K s := by
          unfold runConst; have : (0 : ℤ) ≤ 2 * 6 ^ (n + 2) * (K : ℤ) ^ (n + 1) * |s| ^ (2 * n + 4) := by positivity
          linarith
      _ = runConst n K s * 1 * 1 := by ring
      _ ≤ runConst n K s * 2 ^ e₁ * 4 ^ J := by gcongr
  · have hdb := hK J (p.e j₀) r s (p.r_odd j₁ hk) hs heq hdvd
    rw [he] at hdb
    have hsum : 3 ^ J * |r| + |s| ≤ 2 * 4 ^ J * 2 ^ e₁ * |s| := by
      have a1 : (3 : ℤ) ^ J ≤ 4 ^ J := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have a2 : (3 : ℤ) ^ J * |r| ≤ 4 ^ J * 2 ^ e₁ := mul_le_mul a1 hrb (by positivity) (by positivity)
      have a3 : (1 : ℤ) ≤ 4 ^ J * 2 ^ e₁ := one_le_mul_of_one_le_of_one_le h4J h2e1
      nlinarith
    have key : (2 : ℤ) ^ (e₁ * (n + 2)) * 2 ^ (4 * k * (n + 2)) ≤
        (2 : ℤ) ^ (e₁ * (n + 2)) * (2 * 6 ^ (n + 2) * (K : ℤ) ^ (n + 1) * |s| ^ (2 * n + 4) *
          2 ^ e₁ * 4 ^ J) := by
      calc (2 : ℤ) ^ (e₁ * (n + 2)) * 2 ^ (4 * k * (n + 2)) = 2 ^ ((e₁ + 4 * k) * (n + 2)) := by
            rw [← pow_add]; congr 1; ring
        _ ≤ (K : ℤ) ^ (n + 1) * |s| ^ (n + 1) * (6 * |r| * |s|) ^ (n + 2) * (3 ^ J * |r| + |s|) := hdb
        _ ≤ (K : ℤ) ^ (n + 1) * |s| ^ (n + 1) * (6 * 2 ^ e₁ * |s|) ^ (n + 2) *
              (2 * 4 ^ J * 2 ^ e₁ * |s|) := by gcongr
        _ = _ := by
            rw [show 2 * n + 4 = (n + 1) + (n + 2) + 1 by ring, mul_pow, mul_pow, ← pow_mul]
            ring
    have key2 := le_of_mul_le_mul_left key (by positivity)
    calc (2 : ℤ) ^ (4 * k * (n + 2)) ≤ 2 * 6 ^ (n + 2) * (K : ℤ) ^ (n + 1) * |s| ^ (2 * n + 4) *
          2 ^ e₁ * 4 ^ J := key2
      _ ≤ runConst n K s * 2 ^ e₁ * 4 ^ J := by
          gcongr; unfold runConst; have : (0 : ℤ) ≤ |s| ^ (n + 2) := by positivity
          linarith

/-- **Run length under DB′, at level `L`.** There is `q = q(n, K, s)` such that every black interval
`[j₀, j₀ + k]` of every path at level `L` has `4k(n+2) < q + 3(L + c₀)`. -/
lemma black_run_length (n K : ℕ) (hK : DBPrimeAt n K) (hs : Odd s) (c₀ L : ℕ)
    (hL : p.AtLevel c₀ L) (j₀ k : ℕ) (hk : j₀ + k < p.B)
    (hblk : ∀ j, j₀ ≤ j → j ≤ j₀ + k → p.black j) :
    4 * k * (n + 2) < (Nat.log 2 (runConst n K s).toNat + 1) + 3 * (L + c₀) := by
  have h := p.black_run_pow n K hK hs j₀ k hk hblk
  set q := Nat.log 2 (runConst n K s).toNat + 1
  have hQ : runConst n K s < 2 ^ q := by
    have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (runConst n K s).toNat
    have h2 : ((runConst n K s).toNat : ℤ) = runConst n K s := Int.toNat_of_nonneg (runConst_nonneg n K s)
    rw [← h2]; exact_mod_cast h1
  obtain ⟨he0, -, hm⟩ := hL
  have he1 : p.e (j₀ + k) ≤ L + c₀ := le_trans (p.e_le_e0 _ hk) he0
  have hm1 : p.m (j₀ + k) ≤ L + c₀ := hm _ hk
  have h24 : (2 : ℤ) ^ (p.e (j₀ + k)) * 4 ^ (p.m (j₀ + k)) ≤ 2 ^ (3 * (L + c₀)) := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hlt : (2 : ℤ) ^ (4 * k * (n + 2)) < 2 ^ (q + 3 * (L + c₀)) := by
    calc (2 : ℤ) ^ (4 * k * (n + 2)) ≤ runConst n K s * 2 ^ (p.e (j₀ + k)) * 4 ^ (p.m (j₀ + k)) := h
      _ = runConst n K s * (2 ^ (p.e (j₀ + k)) * 4 ^ (p.m (j₀ + k))) := by ring
      _ ≤ runConst n K s * 2 ^ (3 * (L + c₀)) :=
          mul_le_mul_of_nonneg_left h24 (runConst_nonneg n K s)
      _ < 2 ^ q * 2 ^ (3 * (L + c₀)) := by gcongr
      _ = 2 ^ (q + 3 * (L + c₀)) := by rw [← pow_add]
  exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℤ) < 2)).mp hlt

end BlockPath

/-- **Pigeonhole.** If every window `[i w, (i+1) w)` inside `[0, B)` contains a white block, then there are
at least `B / w` white blocks. -/
lemma whites_ge_of_windows {s : ℤ} (p : BlockPath s) (w : ℕ)
    (h : ∀ i, (i + 1) * w ≤ p.B → ∃ j, i * w ≤ j ∧ j < (i + 1) * w ∧ ¬ p.black j) :
    p.B / w ≤ p.whiteCount := by
  classical
  unfold BlockPath.whiteCount
  let f : ℕ → ℕ := fun i => if hi : (i + 1) * w ≤ p.B then Classical.choose (h i hi) else 0
  have hf : ∀ i, (i + 1) * w ≤ p.B → i * w ≤ f i ∧ f i < (i + 1) * w ∧ ¬ p.black (f i) := by
    intro i hi
    simp only [f, hi]
    exact Classical.choose_spec (h i hi)
  have hiB : ∀ i, i < p.B / w → (i + 1) * w ≤ p.B := fun i hi =>
    le_trans (Nat.mul_le_mul_right _ hi) (Nat.div_mul_le_self _ _)
  have := Finset.card_le_card_of_injOn (s := Finset.range (p.B / w))
    (t := (Finset.range p.B).filter (fun j => ¬ p.black j)) f ?_ ?_
  · simpa using this
  · intro i hi
    have hi' : i < p.B / w := by simpa using hi
    obtain ⟨h1, h2, h3⟩ := hf i (hiB i hi')
    rw [Finset.coe_filter]
    exact ⟨Finset.mem_range.mpr (lt_of_lt_of_le h2 (hiB i hi')), h3⟩
  · intro i hi i' hi' hii'
    have hi1 : i < p.B / w := by simpa using hi
    have hi2 : i' < p.B / w := by simpa using hi'
    obtain ⟨a1, a2, -⟩ := hf i (hiB i hi1)
    obtain ⟨b1, b2, -⟩ := hf i' (hiB i' hi2)
    have e1 : f i / w = i := Nat.div_eq_of_lt_le (by linarith) (by linarith)
    have e2 : f i' / w = i' := Nat.div_eq_of_lt_le (by linarith) (by linarith)
    rw [← e1, ← e2, hii']

/-- **Eventual lower bound.** Under DB′, for every `N` there is `L₀` such that every path at any level
`L ≥ L₀` has at least `N` white blocks. -/
theorem white_ge_eventually (hDB : DBPrime) (s : ℤ) (hs : Odd s) (c₀ : ℕ) (N : ℕ) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ p : BlockPath s, p.AtLevel c₀ L → N ≤ p.whiteCount := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨0, fun _ _ _ _ => Nat.zero_le _⟩
  obtain ⟨K, hK⟩ := hDB (4 * N)
  set q := Nat.log 2 (runConst (4 * N) K s).toNat + 1
  refine ⟨q + 7 * c₀ + 32 * N, fun L hL p hp => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, x = q + 3 * (L + c₀) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = x / (16 * N) := ⟨_, rfl⟩
  have h16 : 0 < 16 * N := by omega
  have hd1 : d * (16 * N) ≤ x := hd ▸ Nat.div_mul_le_self _ _
  have hd2 : x < d * (16 * N) + 16 * N := hd ▸ Nat.lt_div_mul_add h16
  have hwin : ∀ i, (i + 1) * (d + 2) ≤ p.B →
      ∃ j, i * (d + 2) ≤ j ∧ j < (i + 1) * (d + 2) ∧ ¬ p.black j := by
    intro i hi
    by_contra hcon
    push_neg at hcon
    obtain ⟨t, ht⟩ : ∃ t, t = i * (d + 2) := ⟨_, rfl⟩
    have hiw : (i + 1) * (d + 2) = t + (d + 2) := by rw [ht]; ring
    rw [hiw] at hi hcon
    rw [← ht] at hcon
    have hlen := p.black_run_length (4 * N) K hK hs c₀ L hp t (d + 1)
      (by omega) (fun j h1 h2 => hcon j h1 (by omega))
    have e1 : 4 * (d + 1) * (4 * N + 2) = 16 * N * (d + 1) + 8 * (d + 1) := by ring
    have e2 : d * (16 * N) + 16 * N = 16 * N * (d + 1) := by ring
    rw [← hx] at hlen
    omega
  have hW := whites_ge_of_windows p (d + 2) hwin
  have hB : N * (d + 2) ≤ p.B := by
    obtain ⟨-, hLB, -⟩ := hp
    have e3 : d * (16 * N) = 16 * (N * d) := by ring
    have e4 : N * (d + 2) = N * d + 2 * N := by ring
    omega
  exact le_trans ((Nat.le_div_iff_mul_le (by omega)).mpr hB) hW

/-- **Main chaining theorem (DB′ as hypothesis).** There is `W : ℕ → ℕ` with `W L → ∞` such that every
block path at level `L` has at least `W L` white blocks. -/
theorem white_tendsto (hDB : DBPrime) (s : ℤ) (hs : Odd s) (c₀ : ℕ) :
    ∃ W : ℕ → ℕ, Tendsto W atTop atTop ∧
      ∀ L (p : BlockPath s), p.AtLevel c₀ L → W L ≤ p.whiteCount := by
  classical
  let P : ℕ → ℕ → Prop := fun L N => ∀ p : BlockPath s, p.AtLevel c₀ L → N ≤ p.whiteCount
  refine ⟨fun L => Nat.findGreatest (P L) L, ?_, ?_⟩
  · refine tendsto_atTop_atTop.2 fun N => ?_
    obtain ⟨L₀, hL₀⟩ := white_ge_eventually hDB s hs c₀ N
    exact ⟨max L₀ N, fun L hL =>
      Nat.le_findGreatest (le_trans (le_max_right _ _) hL) (hL₀ L (le_trans (le_max_left _ _) hL))⟩
  · intro L p hp
    exact Nat.findGreatest_spec (P := P L) (Nat.zero_le L) (fun _ _ => Nat.zero_le _) p hp

/-- **Composition: abc ⇒ white count → ∞.** With the released abc statement as hypothesis. -/
theorem white_tendsto_of_abc (habc : Released.Statement) (s : ℤ) (hs : Odd s) (c₀ : ℕ) :
    ∃ W : ℕ → ℕ, Tendsto W atTop atTop ∧
      ∀ L (p : BlockPath s), p.AtLevel c₀ L → W L ≤ p.whiteCount :=
  white_tendsto (dbPrime_of_abc habc) s hs c₀

end Collatz.AbcChain
