import Mathlib

/-!
Abstract core of the horizon closure-lag / alpha pair bound
(part `lean-bf00d49302bf`, from note `n-3a09e6e033`).

Forms are pairs `(A, K)` representing `v = A + 3^K * b`; an even step sends
`(A, K)` to `(A / 2, K)` and an odd step to `((3A + 1) / 2, K + 1)` at the
level of the constant term (the `b`-coefficient transforms compatibly:
`3^K * b / 2` resp. `3^(K+1) * b / 2`, recorded in `Form.value_even` /
`Form.value_odd`).

The pair lag `p F G` is abstracted as a function `p : α → α → ℕ`; the
`t`-graph has an edge `F ~ G` iff `p F G ≤ t`, and connectivity is its
reflexive-transitive closure.  Connectivity is monotone in `t`, and a
closure/identification chain at lag `l` gives connectivity at every
`t ≥ l` (the minimax horizon bound `h ≤ l` in graph form).

The alpha bound is stated with the identification identity
`alphaF - alphaG = (eG - eF) / 3^M`, `M = KF + oF = KG + oG`, as an explicit
hypothesis, together with the odd-step error sums
`e = ∑ i < o, 3^i * 2^(j i)` (reindexed from `∑ over odd steps
3^(o-m) * 2^j`).  Then `|alphaF - alphaG| ≤ 2^l * (3^(-KF) + 3^(-KG))`
whenever every `j i ≤ l`, and `l ≥ |KF - KG|` whenever `oF, oG ≤ l`.

No census/tiling identification is claimed; persistence and the
line-nine NEVER tiling application remain open.
-/

namespace HorizonIdentificationBound

/-- A form `(A, K)` representing `v = A + 3^K * b`. -/
structure Form where
  A : ℚ
  K : ℕ
deriving DecidableEq

namespace Form

/-- Value of a form at parameter `b`. -/
def value (F : Form) (b : ℚ) : ℚ := F.A + 3 ^ F.K * b

/-- Even step on forms: `(A, K) ↦ (A / 2, K)`. -/
def evenStep (F : Form) : Form := ⟨F.A / 2, F.K⟩

/-- Odd step on forms: `(A, K) ↦ ((3A + 1) / 2, K + 1)`. -/
def oddStep (F : Form) : Form := ⟨(3 * F.A + 1) / 2, F.K + 1⟩

theorem evenStep_value (F : Form) (b : ℚ) :
    (F.evenStep).value (b / 2) = F.value b / 2 := by
  simp [value, evenStep]; ring

theorem oddStep_K (F : Form) : (F.oddStep).K = F.K + 1 := rfl

theorem evenStep_K (F : Form) : (F.evenStep).K = F.K := rfl

end Form

section Graph

variable {α : Type*} (p : α → α → ℕ)

/-- Edge in the `t`-graph: pair lag at most `t`. -/
def Edge (t : ℕ) (x y : α) : Prop := p x y ≤ t

/-- Connectivity in the `t`-graph. -/
def Conn (t : ℕ) (x y : α) : Prop := Relation.ReflTransGen (Edge p t) x y

theorem conn_refl (t : ℕ) (x : α) : Conn p t x x := Relation.ReflTransGen.refl

theorem conn_of_lag_le {t : ℕ} {x y : α} (h : p x y ≤ t) : Conn p t x y :=
  Relation.ReflTransGen.single h

/-- Connectivity in the `t`-graph is monotone in `t`. -/
theorem conn_mono {s t : ℕ} (hst : s ≤ t) {x y : α} (h : Conn p s x y) :
    Conn p t x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih => exact Relation.ReflTransGen.tail ih (le_trans hxy hst)

/-- Closure at lag `l` implies connectivity at every `t ≥ l`
(the graph form of the minimax horizon bound `h ≤ l`). -/
theorem conn_of_closure {l t : ℕ} (hlt : l ≤ t) {x y : α} (h : Conn p l x y) :
    Conn p t x y := conn_mono p hlt h

theorem conn_trans {t : ℕ} {x y z : α} (hxy : Conn p t x y) (hyz : Conn p t y z) :
    Conn p t x z := Relation.ReflTransGen.trans hxy hyz

end Graph

section Alpha

/-- Odd-step error sum, reindexed: `e = ∑ i < o, 3^i * 2^(j i)`. -/
noncomputable def errSum (o : ℕ) (j : ℕ → ℕ) : ℚ :=
  ∑ i ∈ Finset.range o, 3 ^ i * 2 ^ (j i)

/-- Bound on the odd-step error sum when every clock `j i ≤ l`:
`|e| ≤ 2^l * 3^o`. -/
theorem errSum_abs_le (o l : ℕ) (j : ℕ → ℕ) (hj : ∀ i < o, j i ≤ l) :
    |errSum o j| ≤ 2 ^ l * 3 ^ o := by
  have hterm : ∀ i ∈ Finset.range o, |(3 : ℚ) ^ i * 2 ^ (j i)| ≤ 2 ^ l * 3 ^ i := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [abs_mul, abs_pow, abs_pow]
    norm_num only [Nat.cast_ofNat, abs_of_nonneg (show (0:ℚ) ≤ 3 by norm_num),
      abs_of_nonneg (show (0:ℚ) ≤ 2 by norm_num)]
    calc (3 : ℚ) ^ i * 2 ^ (j i) ≤ 3 ^ i * 2 ^ l :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by norm_num) (hj i hi)) (by positivity)
      _ = 2 ^ l * 3 ^ i := by ring
  calc |errSum o j| ≤ ∑ i ∈ Finset.range o, |(3 : ℚ) ^ i * 2 ^ (j i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range o, 2 ^ l * 3 ^ i := Finset.sum_le_sum hterm
    _ = 2 ^ l * ∑ i ∈ Finset.range o, (3 : ℚ) ^ i := by rw [Finset.mul_sum]
    _ ≤ 2 ^ l * 3 ^ o := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h := geom_sum_eq (show (3 : ℚ) ≠ 1 by norm_num) o
        rw [h]
        have h3 : (0 : ℚ) ≤ 3 ^ o := by positivity
        linarith

/-- Alpha pair bound: under the identification identity with
`M = KF + oF = KG + oG` and odd-step error sums with clocks `≤ l`,
`|alphaF - alphaG| ≤ 2^l * (3^(-KF) + 3^(-KG))` (written with division). -/
theorem alpha_pair_bound
    (alphaF alphaG : ℚ) (KF KG oF oG l M : ℕ) (jF jG : ℕ → ℕ)
    (hMF : M = KF + oF) (hMG : M = KG + oG)
    (hjF : ∀ i < oF, jF i ≤ l) (hjG : ∀ i < oG, jG i ≤ l)
    (hid : alphaF - alphaG = (errSum oG jG - errSum oF jF) / 3 ^ M) :
    |alphaF - alphaG| ≤ 2 ^ l * (1 / 3 ^ KF + 1 / 3 ^ KG) := by
  have hF := errSum_abs_le oF l jF hjF
  have hG := errSum_abs_le oG l jG hjG
  have h3M : (0 : ℚ) < 3 ^ M := by positivity
  have hsplit : (2 : ℚ) ^ l * 3 ^ oF / 3 ^ M = 2 ^ l * (1 / 3 ^ KF) := by
    rw [hMF, pow_add]; field_simp
  have hsplitG : (2 : ℚ) ^ l * 3 ^ oG / 3 ^ M = 2 ^ l * (1 / 3 ^ KG) := by
    rw [hMG, pow_add]; field_simp
  calc |alphaF - alphaG| = |errSum oG jG - errSum oF jF| / 3 ^ M := by
        rw [hid, abs_div, abs_pow]; norm_num
    _ ≤ (|errSum oG jG| + |errSum oF jF|) / 3 ^ M := by
        gcongr
        exact abs_sub _ _
    _ ≤ (2 ^ l * 3 ^ oG + 2 ^ l * 3 ^ oF) / 3 ^ M := by
        gcongr
    _ = 2 ^ l * (1 / 3 ^ KF + 1 / 3 ^ KG) := by
        rw [add_div, hsplit, hsplitG]; ring

/-- Lag lower bound: identification after `l` steps with odd counts
`oF, oG ≤ l` and `KF + oF = KG + oG` forces `l ≥ |KF - KG|`
(integer form). -/
theorem lag_ge_abs_sub (KF KG oF oG l : ℕ)
    (hM : KF + oF = KG + oG) (hF : oF ≤ l) (hG : oG ≤ l) :
    |(KF : ℤ) - KG| ≤ l := by
  have h1 : (KF : ℤ) - KG = oG - oF := by
    have := congrArg (fun n : ℕ => (n : ℤ)) hM
    push_cast at this; linarith
  rw [h1, abs_le]
  constructor <;> omega

end Alpha

end HorizonIdentificationBound
