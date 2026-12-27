import Collatz.Community.Ledger.Row314Closed

/-! Payment of the entire row-314 exception at the original level rank.

The first five leaves use @ryanflynn's shell forms from n-fb1cba1975.
Fable's three-gate leaf at depth 22 covers all the deeper shells at once.
The existing seed guard is already excluded from ThreeFourLevelRank.Open.
-/
namespace CollatzConjecture.Row314LevelRemainder

open MenuGateCertificates (Leaf Buy)
open Row314NearEightyTwo.Ball (menu)
open ThreeCompanionSevenRank (Cheap7)
open ThreeLowPairRank (Q)
open ThreeFourLevelRank (Open budget)
open Row314Closed (level levels weight)
open private buy own_low paid from Collatz.Community.Ledger.Row314Closed
open private invariant from Collatz.Community.Ledger.ThreeLevelFunctionRank

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

section Single
open Function
open ThreeHeightSixGateCertificates (Form endpoint upper value)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

/-- Fable's one-gate answer for every positive h with 2^34 ∣ 27h-1.
The six-leaf proof below needs only depth 22. -/
def single : Leaf :=
  ⟨82, 288, 14634703379, 17179869184, 39, [⟨⟨67436713189684, 79164837199872⟩, 43, false⟩]⟩

theorem single_valid : single.Valid menu := by decide +kernel

theorem single_meet {h : ℕ} (pos : 0 < h) (deep : 2^34 ∣ 27*h-1) :
    let b := 82+288*h
    let c := 16*b+17940
    c % 576 = 244 ∧ c ≤ 17*b ∧
      shortcutStep^[39] b = shortcutStep^[43] c ∧
      shortcutStep^[39] (9*b-1) = shortcutStep^[43] (9*c-1) := by
  have phase : 1 ≡ 27*h [MOD 17179869184] :=
    (Nat.modEq_iff_dvd' (by omega : 1 ≤ 27*h)).2 deep
  have inverse : 14634703379*27 ≡ 1 [MOD 17179869184] := by decide
  have left := phase.mul_left 14634703379
  rw [Nat.mul_one, ← Nat.mul_assoc] at left
  have right := inverse.mul_right h
  rw [Nat.one_mul] at right
  have residue : h % 17179869184 = 14634703379 := (left.trans right).symm
  let k := h / 17179869184
  let f := single.source
  let g : Form := ⟨67436713189684, 79164837199872⟩
  have fb : 82+288*h = value f k := by
    change 82+288*h = 4214794573234 + 4947802324992*(h/17179869184)
    omega
  have gc : 16*(82+288*h)+17940 = value g k := by
    change 16*(82+288*h)+17940 = 67436713189684 + 79164837199872*(h/17179869184)
    omega
  dsimp only
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [gc, fb, endpoint_value f 39 k (by decide), endpoint_value g 43 k (by decide),
        show endpoint f 39 = endpoint g 43 by decide +kernel]
  · rw [gc, fb, ← upper_value f k (by decide), ← upper_value g k (by decide),
        endpoint_value (upper f) 39 k (by decide), endpoint_value (upper g) 43 k (by decide),
        show endpoint (upper f) 39 = endpoint (upper g) 43 by decide +kernel]

end Single

def leaves : List Leaf := [
  ⟨82, 288, 121363, 262144, 23,
    [⟨⟨104857876, 226492416⟩, 23, false⟩,
     ⟨⟨3355451668, 7247757312⟩, 28, true⟩]⟩,
  ⟨82, 288, 514579, 524288, 24,
    [⟨⟨83361844, 84934656⟩, 20, false⟩,
     ⟨⟨455266817812, 463856467968⟩, 34, true⟩]⟩,
  ⟨82, 288, 252435, 1048576, 25,
    [⟨⟨37223159572, 154618822656⟩, 34, false⟩]⟩,
  ⟨82, 288, 1825299, 2097152, 26,
    [⟨⟨295698484, 339738624⟩, 22, false⟩,
     ⟨⟨1614907987732, 1855425871872⟩, 36, true⟩]⟩,
  ⟨82, 288, 2873875, 4194304, 27,
    [⟨⟨211885072660, 309237645312⟩, 35, false⟩,
     ⟨⟨134083522324, 195689447424⟩, 28, true⟩]⟩,
  ⟨82, 288, 776723, 4194304, 27,
    [⟨⟨83886292, 452984832⟩, 24, true⟩,
     ⟨⟨55924372, 301989888⟩, 25, false⟩,
     ⟨⟨111848212, 603979776⟩, 26, false⟩]⟩]

theorem valid : ∀ l ∈ leaves, l.Valid menu ∧ l.base = 82 ∧ l.step = 288 := by
  have ok : leaves.all (fun l => decide (l.Valid menu ∧ l.base = 82 ∧ l.step = 288)) = true := by
    decide +kernel
  intro l mem
  exact of_decide_eq_true (List.all_eq_true.mp ok l mem)

/-- The helper budget also holds with the requested smaller multiplier. -/
theorem bounds : ∀ l ∈ leaves, ∀ g ∈ l.gates,
    g.form.constant ≤ 2^16*l.source.constant ∧ g.form.slope ≤ 2^16*l.source.slope := by
  have ok : leaves.all (fun l => l.gates.all (fun g => decide
      (g.form.constant ≤ 2^16*l.source.constant ∧ g.form.slope ≤ 2^16*l.source.slope))) = true := by
    decide +kernel
  intro l hl g hg
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok l hl) g hg)

private theorem find_leaf {h : ℕ} (addr : h % 131072 = 121363) :
    ∃ l ∈ leaves, h = l.seed + l.period * (h / l.period) := by
  have table : (List.range 32).all (fun r => leaves.any (fun l =>
      decide (l.period ∣ 4194304 ∧ (121363 + 131072*r) % l.period = l.seed))) = true := by
    decide +kernel
  have rem : h % (131072*32) = 121363 + 131072*(h / 131072 % 32) := by
    rw [Nat.mod_mul, addr]
  have hit := List.all_eq_true.mp table (h / 131072 % 32)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  obtain ⟨l, mem, check⟩ := List.any_eq_true.mp hit
  obtain ⟨dvd, matchSeed⟩ := of_decide_eq_true check
  have residue : h % l.period = l.seed := by
    rw [← Nat.mod_mod_of_dvd h dvd, show (4194304 : ℕ) = 131072*32 by decide, rem, matchSeed]
  exact ⟨l, mem, by rw [← residue, Nat.mod_add_div]⟩

/-- The leaf cover works with any way of buying the five row-224 menu classes. -/
theorem menu_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} (addr : b % 37748736 = 34952626) (fund : Buy P menu b) : Q P b := by
  obtain ⟨l, mem, shape⟩ := find_leaf (h := b / 288) (by omega)
  obtain ⟨ok, base, step⟩ := valid l mem
  have eq : l.base+l.step*(l.seed+l.period*((b/288)/l.period)) = b := by
    rw [← shape, base, step]
    omega
  have claim := Leaf.pays inv ok ((b/288)/l.period) (by rw [eq]; exact fund)
  rw [eq] at claim
  exact claim

theorem top {b : ℕ} (addr : b % 37748736 = 34952626) : level b = 5 := by
  have full : ¬Cheap7 b := by
    rintro (⟨row, _⟩ | ⟨row, _⟩ | ⟨_, _, _, outside⟩)
    · omega
    · omega
    · apply outside
      omega
  exact levels.full b (Or.inl full)

theorem exception {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} (addr : b % 37748736 = 34952626)
    (below : TriplingAgreementBelowWith weight P b) : Q P b := by
  apply menu_pay inv addr
  intro c cheap six other pos phase size
  refine buy (b := b) (c := c) (Or.inr (Or.inr (by omega))) (by omega)
    ?_ cheap six pos phase size below
  rw [top addr]
  exact lt_of_le_of_lt (own_low cheap six other) (by decide : 1 < 5)

def Paid (b : ℕ) : Prop := Row314Closed.Paid b ∨ b % 37748736 = 34952626

theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (b : ℕ) (op : Open b) (cut : Paid b)
    (below : TriplingAgreementBelowWith weight P b) : Q P b := by
  rcases cut with old | addr
  · exact paid inv b op old below
  · exact exception inv addr below

/-- Heights three, four, five and seven of row 224, respectively. -/
def Rest (b : ℕ) : Prop :=
  b % 576 = 244 ∨ b % 1152 = 1108 ∨ b % 2304 = 1684 ∨ b % 9216 = 532

theorem rest_shape {b : ℕ} (op : Open b) (out : ¬Paid b) : Rest b := by
  have old : ¬Row314Closed.Paid b := fun p => out (.inl p)
  have row := (Row314Closed.rest_shape op old).resolve_right (fun a => out (.inr a))
  have six : b % 4608 ≠ 2836 := fun a => old (.inr (.inl a))
  unfold Rest
  rcases op with ⟨k, rfl, small⟩ | ⟨i, rfl, _⟩ | ⟨h, rfl, _⟩
  · obtain ⟨q, r, rfl, hr⟩ : ∃ q r, k = 32*q+r ∧ r < 32 := ⟨k/32, k%32, by omega, by omega⟩
    interval_cases r <;> omega
  · omega
  · omega

theorem rest_iff {b : ℕ} : (Open b ∧ ¬Paid b) ↔ Rest b := by
  refine ⟨fun h => rest_shape h.1 h.2, ?_⟩
  intro r
  unfold Rest at r
  constructor
  · exact Or.inl ⟨b/288, by omega, by omega⟩
  · unfold Paid Row314Closed.Paid Row314Closed.Class314 Row314Closed.Low314
    omega

theorem collatz_iff_rest :
    (∀ n : ℕ, 0 < n → ReachesOne n) ↔
    (∀ b, Rest b → TriplingAgreementBelowWith weight ReachesOne b → Q ReachesOne b) := by
  rw [ThreeLevelFunctionRank.collatz_iff_rest levels budget Paid (pay invariant)]
  exact ⟨fun f b r => f b (rest_iff.mpr r).1 (rest_iff.mpr r).2,
    fun f b op out => f b (rest_shape op out)⟩

theorem open_steps_iff_rest :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    (∀ b, Rest b → TriplingAgreementBelowWith weight ReachesOne b → Q ReachesOne b) := by
  rw [ThreeLevelFunctionRank.open_steps_iff_rest levels budget Paid (pay invariant)]
  exact ⟨fun f b r => f b (rest_iff.mpr r).1 (rest_iff.mpr r).2,
    fun f b op out => f b (rest_shape op out)⟩

#print axioms single_meet
#print axioms valid
#print axioms rest_iff
#print axioms collatz_iff_rest
#print axioms open_steps_iff_rest
end CollatzConjecture.Row314LevelRemainder
