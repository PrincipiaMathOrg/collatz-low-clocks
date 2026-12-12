import Collatz.Community.Ledger.ThreeHeightSixFullRank

/-! # Row 224 height 6: 105 gate-list leaves (893/1024 of the height) and one-step K-lift rank

Formalizes the 105 dyadic gate-list leaves of note `n-42afd775da` covering `893/1024` of row 224
at exact height 6 (`B = 244 + 288 * k = 2836 + 4608 * t`, `k = 9 + 16 * t`), reusing the
`ThreeHeightSixGateCertificates` / `ThreeHeightSixFullRank` framework.

Every gate helper is uniformly in `ThreeCompanionSevenRank.Cheap7` and avoids row 224 height 6
(`H224six`) as well as row 303 heights 5 and 6 (`Height5or6`, `Height6`), so the one-step K-lift
rank `ThreeRow224HeightSixRank.W` preserves every payment of `ThreeHeightSixRank` (including all
50 row-303 height-6 leaves) while removing 893 of 1024 residue classes of `t mod 1024` on row 224
height 6, leaving only the 131-element `residual` list.

Credit: the one-helper half of height 6 is `@erichou` (`n-efe552b8e5`); gate-list leaves and
replays by `@mali` (`n-42afd775da`); certificate framework by the authors of
`ThreeHeightSixGateCertificates` / `ThreeHeightSixFullRank`.
-/

namespace CollatzConjecture.ThreeRow224HeightSixCertificates
open Function TriplingNineStackedThree
open ThreeCompanionSevenRank (Cheap7)
open ThreeHeightFourNineRank (Nine)
open ThreeHeightSixGateCertificates (Form value upper endpoint Avoids Height6 Gate connects Leaf)
open private endpoint_value upper_value mod_val avoids_at label endpoints_labels
  from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

/-- Exact height 6 on row 224: `c % 288 = 244` and `2^6 ∥ 56 + 72 * (c / 288)`. -/
def H224six (c : ℕ) : Prop :=
  c % 288 = 244 ∧ 2 ^ 6 ∣ 56 + 72 * (c / 288) ∧ ¬ 2 ^ 7 ∣ 56 + 72 * (c / 288)

/-- Exact height 5 or 6 on row 303: `c % 144 = 91` and `2^5 ∣ 3 * c - 1` and `¬ 2^7 ∣ 3 * c - 1`. -/
def Height5or6 (c : ℕ) : Prop :=
  c % 144 = 91 ∧ 2 ^ 5 ∣ 3 * c - 1 ∧ ¬ 2 ^ 7 ∣ 3 * c - 1

/-- Uniform helper safety predicate excluding row 224 height 6 and row 303 heights 5–6. -/
def Safe' (f : Form) : Prop :=
  (f.constant % 288 = 244 ∧ f.slope % 288 = 0 ∧
    (Avoids f.constant f.slope 256 20 ∨
      (f.constant % 512 = 20 ∧ f.slope % 512 = 0 ∧ Avoids f.constant f.slope 1024 20))) ∨
  (f.constant % 144 = 91 ∧ f.slope % 144 = 0 ∧ Avoids (3 * f.constant) (3 * f.slope) 32 1 ∧
    Avoids f.constant f.slope 82944 11035 ∧
    [1819,11035,57115,66331,93979,158491,167707,176923,241435].all
      (fun r => decide (Avoids f.constant f.slope 248832 r)) = true) ∨
  (f.constant % 288 = 82 ∧ f.slope % 288 = 0 ∧ 278 ≤ 3 * f.constant ∧
    Avoids (9 * f.constant) (9 * f.slope) 1024 2 ∧
    Avoids (3 * f.constant) (3 * f.slope) 512 22 ∧
    Avoids (3 * f.constant) (3 * f.slope) 4194304 278)

instance (f : Form) : Decidable (Safe' f) := by
  unfold Safe'
  infer_instance

theorem safe_at' {f : Form} (safe : Safe' f) (k : ℕ) :
    Cheap7 (value f k) ∧ ¬ H224six (value f k) ∧ ¬ Height6 (value f k) ∧
      ¬ Height5or6 (value f k) ∧ value f k % 9 = 1 := by
  let c := value f k
  have mul (x : ℕ) : x * c = x * f.constant + (x * f.slope) * k := by
    unfold c value
    ring
  rcases safe with ⟨start, stride, h224⟩ | ⟨start, stride, a, b, thin⟩ |
    ⟨start, stride, big, a, b, d⟩
  · have row := mod_val f k _ _ start stride
    change c % 288 = 244 at row
    rcases h224 with a | ⟨c512, s512, a⟩
    · have hm := avoids_at a k
      change c % 256 ≠ 20 at hm
      have no6 : ¬ 2 ^ 6 ∣ 56 + 72 * (c / 288) := by
        rintro ⟨u, hu⟩
        change 56 + 72 * (c / 288) = 64 * u at hu
        exact hm (by omega)
      have low : ¬ 2 ^ 8 ∣ 56 + 72 * (c / 288) :=
        fun h => no6 ((by decide : (2 : ℕ) ^ 6 ∣ 2 ^ 8).trans h)
      exact ⟨Or.inl ⟨row, low⟩, fun h => no6 h.2.1, by rintro ⟨bad, _, _⟩; omega,
        by rintro ⟨bad, _, _⟩; omega, by omega⟩
    · have h5 := mod_val f k _ _ c512 s512
      change c % 512 = 20 at h5
      have hm := avoids_at a k
      change c % 1024 ≠ 20 at hm
      have yes7 : 2 ^ 7 ∣ 56 + 72 * (c / 288) := by
        refine ⟨(56 + 72 * (c / 288)) / 128, ?_⟩
        change 56 + 72 * (c / 288) = 128 * ((56 + 72 * (c / 288)) / 128)
        omega
      have low : ¬ 2 ^ 8 ∣ 56 + 72 * (c / 288) := by
        rintro ⟨u, hu⟩
        change 56 + 72 * (c / 288) = 256 * u at hu
        exact hm (by omega)
      exact ⟨Or.inl ⟨row, low⟩, fun h => h.2.2 yes7, by rintro ⟨bad, _, _⟩; omega,
        by rintro ⟨bad, _, _⟩; omega, by omega⟩
  · have row := mod_val f k _ _ start stride
    change c % 144 = 91 at row
    have sm := avoids_at a k
    rw [← mul 3] at sm
    have no5 : ¬ 2 ^ 5 ∣ 3 * c - 1 := by
      rintro ⟨u, hu⟩
      change 3 * c - 1 = 32 * u at hu
      exact sm (by omega)
    have no6 : ¬ 2 ^ 6 ∣ 3 * c - 1 :=
      fun h => no5 ((by decide : (2 : ℕ) ^ 5 ∣ 2 ^ 6).trans h)
    have under : ¬ 2 ^ 7 ∣ 3 * c - 1 :=
      fun h => no5 ((by decide : (2 : ℕ) ^ 5 ∣ 2 ^ 7).trans h)
    have mark := avoids_at b k
    change c % 82944 ≠ 11035 at mark
    have noNine : ¬ Nine c := by
      intro hit
      unfold Nine at hit
      exact (avoids_at (of_decide_eq_true (List.all_eq_true.mp thin _ hit)) k) rfl
    exact ⟨Or.inr (Or.inl ⟨row, under, mark, noNine⟩), by rintro ⟨bad, _, _⟩; omega,
      fun h => no6 h.2.1, fun h => no5 h.2.1, by omega⟩
  · have row := mod_val f k _ _ start stride
    change c % 288 = 82 at row
    have am := avoids_at a k
    have bm := avoids_at b k
    have dm := avoids_at d k
    rw [← mul 9] at am
    rw [← mul 3] at bm dm
    have own : ¬ 2 ^ 6 ∣ 46 + 162 * (c / 288) := by
      rintro ⟨u, hu⟩
      change 46 + 162 * (c / 288) = 64 * u at hu
      exact am (by omega)
    have comp : ¬ 2 ^ 7 ∣ 56 + 216 * (c / 288) := by
      rintro ⟨u, hu⟩
      change 56 + 216 * (c / 288) = 128 * u at hu
      exact bm (by omega)
    have coll : 278 ≤ 3 * c := by
      rw [mul 3]
      omega
    have seed : ¬ 2 ^ 22 ∣ 3 * c - 278 := by
      rintro ⟨u, hu⟩
      change 3 * c - 278 = 4194304 * u at hu
      exact dm (by omega)
    exact ⟨Or.inr (Or.inr ⟨row, own, comp, seed⟩), by rintro ⟨bad, _, _⟩; omega,
      by rintro ⟨bad, _, _⟩; omega, by rintro ⟨bad, _, _⟩; omega, by omega⟩

def Gate.Valid' (source : Form) (g : Gate) : Prop :=
  0 < g.form.constant ∧ 2 ^ g.clocks ∣ g.form.slope ∧ Safe' g.form ∧
    g.form.constant ≤ 2 ^ 34 * source.constant ∧ g.form.slope ≤ 2 ^ 34 * source.slope

instance (source : Form) (g : Gate) : Decidable (Gate.Valid' source g) := by
  unfold Gate.Valid'
  infer_instance

private theorem gate_sound' {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {source : Form} {g : Gate} (ok : Gate.Valid' source g) (k : ℕ)
    (buy : ∀ n, Cheap7 n → ¬ H224six n → ¬ Height6 n → 0 < n → n % 9 = 1 →
      n ≤ 2 ^ 34 * value source k → (P n ↔ P (9 * n - 1))) :
    P (value g.entry k) ↔ P (value g.exit k) := by
  obtain ⟨pos, precise, safe, base, step⟩ := ok
  obtain ⟨cheap, no224, no6, _, unit⟩ := safe_at' safe k
  have bound : value g.form k ≤ 2 ^ 34 * value source k := calc
    _ ≤ 2 ^ 34 * source.constant + (2 ^ 34 * source.slope) * k :=
      Nat.add_le_add base (Nat.mul_le_mul_right k step)
    _ = _ := by unfold value; ring
  have pay := buy (value g.form k) cheap no224 no6 (by unfold value; omega) unit bound
  obtain ⟨low, high⟩ := endpoints_labels inv (k := k) pos precise
  have same := low.symm.trans (pay.trans high)
  cases h : g.backwards
  · simpa [Gate.entry, Gate.exit, h] using same
  · simpa [Gate.entry, Gate.exit, h] using same.symm

private theorem connects_sound' {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {source : Form} {gs : List Gate} {x y : Form}
    (safe : gs.all (fun g => decide (Gate.Valid' source g)) = true) (path : connects x gs y = true)
    (k : ℕ) (buy : ∀ n, Cheap7 n → ¬ H224six n → ¬ Height6 n → 0 < n → n % 9 = 1 →
      n ≤ 2 ^ 34 * value source k → (P n ↔ P (9 * n - 1))) :
    P (value x k) ↔ P (value y k) := by
  induction gs generalizing x with
  | nil =>
    have same : x = y := of_decide_eq_true path
    rw [same]
  | cons g gs ih =>
    obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp safe
    obtain ⟨e, next⟩ := Bool.and_eq_true_iff.mp path
    have eq : x = g.entry := of_decide_eq_true e
    rw [eq]
    exact (gate_sound' inv (of_decide_eq_true first) k buy).trans (ih rest next)

/-- Source form for row 224 exact height 6: `B = 2836 + 4608 * (seed + period * v)`. -/
def Leaf.source' (l : Leaf) : Form := ⟨2836 + 4608 * l.seed, 4608 * l.period⟩

def Leaf.Valid' (l : Leaf) : Prop :=
  2 ^ l.clocks ∣ (Leaf.source' l).slope ∧
  (l.gates.all fun g => decide (Gate.Valid' (Leaf.source' l) g)) = true ∧
  connects (endpoint (Leaf.source' l) l.clocks) l.gates
    (endpoint (upper (Leaf.source' l)) l.clocks) = true

instance (l : Leaf) : Decidable (Leaf.Valid' l) := by
  unfold Leaf.Valid'
  infer_instance

theorem Leaf.sound' {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {l : Leaf} (valid : Leaf.Valid' l) (v : ℕ)
    (buy : ∀ n, Cheap7 n → ¬ H224six n → ¬ Height6 n → 0 < n → n % 9 = 1 →
      n ≤ 2 ^ 34 * value (Leaf.source' l) v → (P n ↔ P (9 * n - 1))) :
    P (value (Leaf.source' l) v) ↔ P (9 * value (Leaf.source' l) v - 1) := by
  obtain ⟨precise, checked, path⟩ := valid
  have hpos : 0 < (Leaf.source' l).constant := by
    change 0 < 2836 + 4608 * l.seed; omega
  obtain ⟨left, right⟩ := endpoints_labels inv (k := v) hpos precise
  exact left.trans ((connects_sound' inv checked path v buy).trans right.symm)

/-! ## The 105 verified leaves (893/1024 of row 224 height 6) -/

def leaves1 : List Leaf := [
  ⟨4, 8, 12, [⟨⟨3988, 6912⟩, 8, false⟩]⟩,
  ⟨5, 8, 12, [⟨⟨4852, 6912⟩, 8, false⟩]⟩,
  ⟨11, 16, 13, [⟨⟨10036, 13824⟩, 9, false⟩]⟩,
  ⟨0, 32, 14, [⟨⟨532, 27648⟩, 10, false⟩]⟩,
  ⟨8, 32, 14, [⟨⟨1396, 5184⟩, 6, false⟩, ⟨⟨317620, 1179648⟩, 17, false⟩, ⟨⟨17151508, 63700992⟩, 18, true⟩, ⟨⟨301492, 1119744⟩, 9, true⟩, ⟨⟨134002, 497664⟩, 11, true⟩]⟩,
  ⟨14, 32, 14, [⟨⟨12628, 27648⟩, 10, false⟩, ⟨⟨51725170, 113246208⟩, 22, false⟩, ⟨⟨12931291, 28311552⟩, 20, false⟩, ⟨⟨25862644, 56623104⟩, 21, false⟩, ⟨⟨511444, 1119744⟩, 9, true⟩]⟩,
  ⟨3, 32, 14, [⟨⟨3124, 27648⟩, 10, false⟩, ⟨⟨1799380, 15925248⟩, 16, false⟩, ⟨⟨8097202, 71663616⟩, 15, false⟩, ⟨⟨299890, 2654208⟩, 15, true⟩]⟩,
  ⟨15, 32, 14, [⟨⟨13492, 27648⟩, 10, false⟩]⟩,
  ⟨31, 32, 14, [⟨⟨27316, 27648⟩, 10, false⟩, ⟨⟨111885652, 113246208⟩, 22, false⟩, ⟨⟨9323803, 9437184⟩, 20, false⟩, ⟨⟨20978578, 21233664⟩, 18, true⟩, ⟨⟨655579, 663552⟩, 13, false⟩]⟩,
  ⟨48, 64, 15, [⟨⟨7168852, 9437184⟩, 20, false⟩, ⟨⟨40828852, 53747712⟩, 13, false⟩, ⟨⟨172052443, 226492416⟩, 23, false⟩, ⟨⟨28675378, 37748736⟩, 22, true⟩, ⟨⟨8064955, 10616832⟩, 17, true⟩, ⟨⟨43013179, 56623104⟩, 21, true⟩, ⟨⟨6804820, 8957952⟩, 12, true⟩, ⟨⟨1792180, 2359296⟩, 18, false⟩, ⟨⟨96777748, 127401984⟩, 19, true⟩, ⟨⟨1701172, 2239488⟩, 10, true⟩]⟩,
  ⟨6, 64, 15, [⟨⟨5716, 55296⟩, 11, false⟩, ⟨⟨23413618, 226492416⟩, 23, false⟩, ⟨⟨5853403, 56623104⟩, 21, false⟩, ⟨⟨11706868, 113246208⟩, 22, false⟩, ⟨⟨231508, 2239488⟩, 10, true⟩]⟩,
  ⟨33, 64, 15, [⟨⟨4957012, 9437184⟩, 20, false⟩, ⟨⟨5576635, 10616832⟩, 17, false⟩, ⟨⟨19828018, 37748736⟩, 22, false⟩, ⟨⟨66919636, 127401984⟩, 19, true⟩, ⟨⟨1394164, 2654208⟩, 15, true⟩, ⟨⟨79311700, 150994944⟩, 24, false⟩, ⟨⟨22306420, 42467328⟩, 19, true⟩, ⟨⟨33459634, 63700992⟩, 18, false⟩, ⟨⟨14870962, 28311552⟩, 20, true⟩, ⟨⟨44613010, 84934656⟩, 20, true⟩, ⟨⟨5576626, 10616832⟩, 17, true⟩, ⟨⟨1239220, 2359296⟩, 18, false⟩, ⟨⟨118965106, 226492416⟩, 23, false⟩, ⟨⟨29741275, 56623104⟩, 21, false⟩]⟩,
  ⟨9, 64, 15, [⟨⟨1418068, 9437184⟩, 20, false⟩, ⟨⟨8076340, 53747712⟩, 13, false⟩, ⟨⟨34033627, 226492416⟩, 23, false⟩, ⟨⟨21536884, 143327232⟩, 16, false⟩, ⟨⟨19143892, 127401984⟩, 19, true⟩]⟩,
  ⟨57, 64, 15, [⟨⟨8495956, 9437184⟩, 20, false⟩, ⟨⟨9557947, 10616832⟩, 17, false⟩, ⟨⟨57347506, 63700992⟩, 18, true⟩, ⟨⟨38231668, 42467328⟩, 19, false⟩, ⟨⟨135934804, 150994944⟩, 24, true⟩]⟩,
  ⟨39, 64, 15, [⟨⟨34228, 55296⟩, 11, false⟩]⟩,
  ⟨80, 128, 16, [⟨⟨11887444, 18874368⟩, 21, false⟩, ⟨⟨67702708, 107495424⟩, 14, false⟩, ⟨⟨285298651, 452984832⟩, 24, false⟩, ⟨⟨35662132, 56623104⟩, 21, false⟩]⟩,
  ⟨24, 128, 16, [⟨⟨3988, 20736⟩, 8, false⟩]⟩,
  ⟨88, 128, 16, [⟨⟨13067092, 18874368⟩, 21, false⟩, ⟨⟨13953970, 20155392⟩, 10, false⟩, ⟨⟨14700475, 21233664⟩, 18, true⟩, ⟨⟨9800308, 14155776⟩, 19, false⟩, ⟨⟨20930932, 30233088⟩, 9, true⟩, ⟨⟨8269012, 11943936⟩, 14, true⟩]⟩,
  ⟨56, 128, 16, [⟨⟨9172, 20736⟩, 8, false⟩, ⟨⟨66786004, 150994944⟩, 24, false⟩, ⟨⟨66785851, 150994944⟩, 24, false⟩, ⟨⟨1173970, 2654208⟩, 15, true⟩, ⟨⟨10029268, 22674816⟩, 7, false⟩, ⟨⟨50089780, 113246208⟩, 22, true⟩, ⟨⟨47546290, 107495424⟩, 14, false⟩, ⟨⟨50089915, 113246208⟩, 22, true⟩, ⟨⟨33393268, 75497472⟩, 23, false⟩, ⟨⟨71319412, 161243136⟩, 13, true⟩, ⟨⟨28175572, 63700992⟩, 18, true⟩]⟩,
  ⟨98, 128, 16, [⟨⟨85204, 110592⟩, 12, false⟩, ⟨⟨1941076, 2519424⟩, 7, false⟩, ⟨⟨58166578, 75497472⟩, 23, false⟩, ⟨⟨43624882, 56623104⟩, 21, false⟩, ⟨⟨16359346, 21233664⟩, 18, true⟩, ⟨⟨43625179, 56623104⟩, 21, true⟩, ⟨⟨174500722, 226492416⟩, 23, true⟩]⟩,
  ⟨10, 128, 16, [⟨⟨4698964, 56623104⟩, 21, false⟩, ⟨⟨6265234, 75497472⟩, 23, false⟩, ⟨⟨836308, 10077696⟩, 9, true⟩, ⟨⟨2348884, 28311552⟩, 20, false⟩, ⟨⟨2642491, 31850496⟩, 17, true⟩, ⟨⟨391483, 4718592⟩, 19, true⟩, ⟨⟨391474, 4718592⟩, 19, false⟩]⟩,
  ⟨102, 128, 16, [⟨⟨88660, 110592⟩, 12, false⟩, ⟨⟨76602484, 95551488⟩, 17, false⟩, ⟨⟨3782836, 4718592⟩, 19, true⟩, ⟨⟨17022898, 21233664⟩, 18, false⟩, ⟨⟨136183186, 169869312⟩, 21, false⟩, ⟨⟨45394354, 56623104⟩, 21, true⟩, ⟨⟨60525874, 75497472⟩, 23, true⟩, ⟨⟨17022907, 21233664⟩, 18, true⟩]⟩,
  ⟨1, 128, 16, [⟨⟨238420, 18874368⟩, 21, false⟩, ⟨⟨25147, 1990656⟩, 13, true⟩]⟩,
  ⟨49, 128, 16, [⟨⟨42868, 110592⟩, 12, false⟩, ⟨⟨29264212, 75497472⟩, 23, false⟩, ⟨⟨8230555, 21233664⟩, 18, false⟩, ⟨⟨58528315, 150994944⟩, 24, false⟩, ⟨⟨1028818, 2654208⟩, 15, true⟩]⟩,
  ⟨113, 128, 16, [⟨⟨98164, 110592⟩, 12, false⟩, ⟨⟨56542420, 63700992⟩, 18, false⟩, ⟨⟨2355931, 2654208⟩, 15, true⟩, ⟨⟨9423730, 10616832⟩, 17, true⟩]⟩,
  ⟨105, 128, 16, [⟨⟨91252, 110592⟩, 12, false⟩, ⟨⟨52561108, 63700992⟩, 18, false⟩, ⟨⟨93441979, 113246208⟩, 22, true⟩, ⟨⟨52560946, 63700992⟩, 18, false⟩, ⟨⟨11680210, 14155776⟩, 19, true⟩, ⟨⟨236524402, 286654464⟩, 17, false⟩, ⟨⟨62294491, 75497472⟩, 23, true⟩, ⟨⟨2463796, 2985984⟩, 12, true⟩]⟩,
  ⟨83, 128, 16, [⟨⟨72244, 110592⟩, 12, false⟩, ⟨⟨41612500, 63700992⟩, 18, false⟩, ⟨⟨105331636, 161243136⟩, 13, false⟩, ⟨⟨49318516, 75497472⟩, 23, true⟩, ⟨⟨332900146, 509607936⟩, 21, true⟩, ⟨⟨73977787, 113246208⟩, 22, false⟩, ⟨⟨6935410, 10616832⟩, 17, true⟩]⟩
]

def leaves2 : List Leaf := [
  ⟨51, 128, 16, [⟨⟨44596, 110592⟩, 12, false⟩, ⟨⟨30443860, 75497472⟩, 23, false⟩, ⟨⟨136997371, 339738624⟩, 22, true⟩, ⟨⟨136997362, 339738624⟩, 22, false⟩, ⟨⟨91331506, 226492416⟩, 23, false⟩, ⟨⟨4816306, 11943936⟩, 14, true⟩, ⟨⟨25687090, 63700992⟩, 18, false⟩, ⟨⟨5708242, 14155776⟩, 19, true⟩, ⟨⟨5708251, 14155776⟩, 19, true⟩, ⟨⟨4281202, 10616832⟩, 17, true⟩]⟩,
  ⟨87, 128, 16, [⟨⟨75700, 110592⟩, 12, false⟩, ⟨⟨43603156, 63700992⟩, 18, false⟩, ⟨⟨196214194, 286654464⟩, 17, false⟩, ⟨⟨49053556, 71663616⟩, 15, true⟩, ⟨⟨77516731, 113246208⟩, 22, false⟩, ⟨⟨9689554, 14155776⟩, 19, false⟩, ⟨⟨43602994, 63700992⟩, 18, true⟩, ⟨⟨766459, 1119744⟩, 9, true⟩, ⟨⟨77516596, 113246208⟩, 22, true⟩, ⟨⟨7267186, 10616832⟩, 17, true⟩]⟩,
  ⟨55, 128, 16, [⟨⟨48052, 110592⟩, 12, false⟩]⟩,
  ⟨120, 256, 17, [⟨⟨1111636, 2359296⟩, 18, false⟩, ⟨⟨5002363, 10616832⟩, 17, true⟩, ⟨⟨20009458, 42467328⟩, 19, false⟩, ⟨⟨71144596, 150994944⟩, 24, false⟩, ⟨⟨53358292, 113246208⟩, 22, false⟩, ⟨⟨75973042, 161243136⟩, 13, true⟩, ⟨⟨42734836, 90699264⟩, 9, false⟩, ⟨⟨17786098, 37748736⟩, 22, true⟩, ⟨⟨87931, 186624⟩, 8, false⟩, ⟨⟨40018420, 84934656⟩, 20, false⟩, ⟨⟨791380, 1679616⟩, 8, true⟩]⟩,
  ⟨2, 256, 17, [⟨⟨2260, 221184⟩, 13, false⟩, ⟨⟨10171, 995328⟩, 12, false⟩, ⟨⟨96436, 9437184⟩, 20, true⟩, ⟨⟨1157851, 113246208⟩, 22, true⟩, ⟨⟨4631410, 452984832⟩, 24, true⟩]⟩,
  ⟨34, 256, 17, [⟨⟨29908, 221184⟩, 13, false⟩]⟩,
  ⟨162, 256, 17, [⟨⟨23978836, 37748736⟩, 22, false⟩, ⟨⟨71936434, 113246208⟩, 22, false⟩, ⟨⟨632251, 995328⟩, 12, false⟩, ⟨⟨30348082, 47775744⟩, 16, true⟩, ⟨⟨7587028, 11943936⟩, 14, true⟩]⟩,
  ⟨210, 256, 17, [⟨⟨272980, 331776⟩, 12, false⟩, ⟨⟨23294260, 28311552⟩, 20, false⟩, ⟨⟨34941394, 42467328⟩, 19, true⟩, ⟨⟨124236091, 150994944⟩, 24, true⟩, ⟨⟨5823604, 7077888⟩, 18, true⟩, ⟨⟨204724, 248832⟩, 10, false⟩, ⟨⟨31057300, 37748736⟩, 22, false⟩, ⟨⟨12436948, 15116544⟩, 8, true⟩, ⟨⟨62114491, 75497472⟩, 23, false⟩, ⟨⟨124228756, 150994944⟩, 24, false⟩, ⟨⟨6218452, 7558272⟩, 7, true⟩]⟩,
  ⟨26, 256, 17, [⟨⟨34516, 331776⟩, 12, false⟩, ⟨⟨1963540, 18874368⟩, 21, false⟩, ⟨⟨15708475, 150994944⟩, 24, true⟩, ⟨⟨3835, 36864⟩, 12, true⟩, ⟨⟨3928564, 37748736⟩, 22, true⟩, ⟨⟨58267, 559872⟩, 8, true⟩, ⟨⟨15346, 147456⟩, 14, true⟩, ⟨⟨245332, 2359296⟩, 18, false⟩, ⟨⟨15701266, 150994944⟩, 24, true⟩, ⟨⟨19871956, 191102976⟩, 18, true⟩]⟩,
  ⟨90, 256, 17, [⟨⟨117460, 331776⟩, 12, false⟩, ⟨⟨6682132, 18874368⟩, 21, false⟩, ⟨⟨53457211, 150994944⟩, 24, true⟩, ⟨⟨13364722, 37748736⟩, 22, false⟩, ⟨⟨20047060, 56623104⟩, 21, true⟩, ⟨⟨20047348, 56623104⟩, 21, false⟩, ⟨⟨132148, 373248⟩, 9, true⟩, ⟨⟨835156, 2359296⟩, 18, false⟩, ⟨⟨53450002, 150994944⟩, 24, true⟩, ⟨⟨67647700, 191102976⟩, 18, true⟩]⟩,
  ⟨190, 256, 17, [⟨⟨164692, 221184⟩, 13, false⟩, ⟨⟨84322612, 113246208⟩, 22, false⟩, ⟨⟨126483922, 169869312⟩, 21, false⟩, ⟨⟨10005076, 13436928⟩, 11, true⟩]⟩,
  ⟨254, 256, 17, [⟨⟨219988, 221184⟩, 13, false⟩, ⟨⟨126713044, 127401984⟩, 19, false⟩, ⟨⟨320742388, 322486272⟩, 14, false⟩, ⟨⟨150178420, 150994944⟩, 24, true⟩, ⟨⟨225267643, 226492416⟩, 23, false⟩, ⟨⟨5279707, 5308416⟩, 16, false⟩, ⟨⟨28158418, 28311552⟩, 20, false⟩, ⟨⟨5939668, 5971968⟩, 13, true⟩]⟩,
  ⟨17, 256, 17, [⟨⟨649396, 9437184⟩, 20, false⟩, ⟨⟨15585499, 226492416⟩, 23, false⟩]⟩,
  ⟨209, 256, 17, [⟨⟨92736370, 113246208⟩, 22, false⟩, ⟨⟨39123154, 47775744⟩, 16, false⟩, ⟨⟨99030484, 120932352⟩, 11, true⟩, ⟨⟨46367956, 56623104⟩, 21, false⟩, ⟨⟨76411, 93312⟩, 7, false⟩, ⟨⟨15455764, 18874368⟩, 21, true⟩, ⟨⟨7727284, 9437184⟩, 20, false⟩, ⟨⟨185454811, 226492416⟩, 23, false⟩]⟩,
  ⟨41, 256, 17, [⟨⟨35956, 221184⟩, 13, false⟩, ⟨⟨36818866, 226492416⟩, 23, false⟩, ⟨⟨862939, 5308416⟩, 16, true⟩, ⟨⟨3451762, 21233664⟩, 18, true⟩]⟩,
  ⟨89, 256, 17, [⟨⟨77428, 221184⟩, 13, false⟩, ⟨⟨50173588, 143327232⟩, 16, false⟩, ⟨⟨105715540, 301989888⟩, 25, true⟩]⟩,
  ⟨217, 256, 17, [⟨⟨282034, 331776⟩, 12, false⟩]⟩,
  ⟨115, 256, 17, [⟨⟨99892, 221184⟩, 13, false⟩, ⟨⟨57537748, 127401984⟩, 19, false⟩, ⟨⟨145642420, 322486272⟩, 14, false⟩, ⟨⟨68192884, 150994944⟩, 24, true⟩, ⟨⟨25572340, 56623104⟩, 21, true⟩, ⟨⟨136385947, 301989888⟩, 25, true⟩, ⟨⟨306868411, 679477248⟩, 23, true⟩, ⟨⟨30721492, 68024448⟩, 7, true⟩, ⟨⟨9589618, 21233664⟩, 18, true⟩]⟩,
  ⟨7, 256, 17, [⟨⟨6580, 221184⟩, 13, false⟩, ⟨⟨3790036, 127401984⟩, 19, false⟩, ⟨⟨842203, 28311552⟩, 20, false⟩, ⟨⟨177652, 5971968⟩, 13, true⟩]⟩,
  ⟨135, 256, 17, [⟨⟨21970, 41472⟩, 9, false⟩, ⟨⟨4999348, 9437184⟩, 20, false⟩]⟩,
  ⟨71, 256, 17, [⟨⟨61876, 221184⟩, 13, false⟩, ⟨⟨35640532, 127401984⟩, 19, false⟩, ⟨⟨5940091, 21233664⟩, 18, true⟩, ⟨⟨190082971, 679477248⟩, 23, false⟩, ⟨⟨15035860, 53747712⟩, 13, true⟩]⟩,
  ⟨199, 256, 17, [⟨⟨29434708, 37748736⟩, 22, false⟩, ⟨⟨18626482, 23887872⟩, 15, false⟩, ⟨⟨149011858, 191102976⟩, 18, false⟩, ⟨⟨49670578, 63700992⟩, 18, false⟩, ⟨⟨58868722, 75497472⟩, 23, false⟩, ⟨⟨470949787, 603979776⟩, 26, false⟩, ⟨⟨14717179, 18874368⟩, 21, false⟩, ⟨⟨132454612, 169869312⟩, 21, true⟩]⟩,
  ⟨23, 256, 17, [⟨⟨20404, 221184⟩, 13, false⟩]⟩,
  ⟨16, 512, 18, [⟨⟨2450260, 75497472⟩, 23, false⟩, ⟨⟨13954996, 429981696⟩, 16, false⟩, ⟨⟨58806235, 1811939328⟩, 26, false⟩, ⟨⟨9800884, 301989888⟩, 25, false⟩, ⟨⟨654130, 20155392⟩, 10, true⟩, ⟨⟨4900411, 150994944⟩, 24, false⟩, ⟨⟨4900402, 150994944⟩, 24, false⟩, ⟨⟨8269426, 254803968⟩, 20, false⟩, ⟨⟨9934516, 306110016⟩, 6, false⟩, ⟨⟨24808276, 764411904⟩, 20, true⟩]⟩,
  ⟨248, 512, 18, [⟨⟨4582612, 9437184⟩, 20, false⟩, ⟨⟨20621746, 42467328⟩, 19, false⟩]⟩,
  ⟨130, 512, 18, [⟨⟨112852, 442368⟩, 14, false⟩, ⟨⟨507835, 1990656⟩, 13, false⟩, ⟨⟨61702066, 241864704⟩, 12, false⟩, ⟨⟨65002996, 254803968⟩, 20, true⟩, ⟨⟨154081234, 603979776⟩, 26, false⟩, ⟨⟨27423154, 107495424⟩, 14, true⟩, ⟨⟨6094036, 23887872⟩, 15, true⟩]⟩,
  ⟨386, 512, 18, [⟨⟨334036, 442368⟩, 14, false⟩, ⟨⟨951220, 1259712⟩, 6, false⟩, ⟨⟨32067442, 42467328⟩, 19, false⟩, ⟨⟨256539538, 339738624⟩, 22, true⟩, ⟨⟨8016859, 10616832⟩, 17, false⟩, ⟨⟨171026290, 226492416⟩, 23, true⟩, ⟨⟨384809140, 509607936⟩, 21, false⟩, ⟨⟨9018964, 11943936⟩, 14, true⟩]⟩
]

def leaves3 : List Leaf := [
  ⟨18, 512, 18, [⟨⟨16084, 442368⟩, 14, false⟩, ⟨⟨2744722, 75497472⟩, 23, false⟩, ⟨⟨5489236, 150994944⟩, 24, false⟩, ⟨⟨2315764, 63700992⟩, 18, true⟩, ⟨⟨4631410, 127401984⟩, 19, false⟩, ⟨⟨5489074, 150994944⟩, 24, true⟩, ⟨⟨1372276, 37748736⟩, 22, true⟩, ⟨⟨6175666, 169869312⟩, 21, true⟩, ⟨⟨9263611, 254803968⟩, 20, false⟩, ⟨⟨2058580, 56623104⟩, 21, true⟩]⟩,
  ⟨82, 512, 18, [⟨⟨214228, 1327104⟩, 14, false⟩, ⟨⟨856882, 5308416⟩, 16, false⟩, ⟨⟨380818, 2359296⟩, 18, false⟩, ⟨⟨12185812, 75497472⟩, 23, false⟩, ⟨⟨1713556, 10616832⟩, 17, false⟩, ⟨⟨271090, 1679616⟩, 8, true⟩, ⟨⟨3427156, 21233664⟩, 18, true⟩, ⟨⟨11899, 73728⟩, 13, false⟩, ⟨⟨2284660, 14155776⟩, 19, true⟩, ⟨⟨80308, 497664⟩, 11, false⟩, ⟨⟨12182932, 75497472⟩, 23, false⟩, ⟨⟨4878676, 30233088⟩, 9, true⟩]⟩,
  ⟨370, 512, 18, [⟨⟨320212, 442368⟩, 14, false⟩, ⟨⟨4322836, 5971968⟩, 13, false⟩, ⟨⟨92220274, 127401984⟩, 19, false⟩, ⟨⟨109298098, 150994944⟩, 24, true⟩, ⟨⟨27324532, 37748736⟩, 22, true⟩, ⟨⟨61480468, 84934656⟩, 20, false⟩, ⟨⟨122960980, 169869312⟩, 21, true⟩]⟩,
  ⟨458, 512, 18, [⟨⟨396244, 442368⟩, 14, false⟩, ⟨⟨25359634, 28311552⟩, 20, false⟩, ⟨⟨1783099, 1990656⟩, 13, true⟩, ⟨⟨334324, 373248⟩, 9, false⟩, ⟨⟨1056628, 1179648⟩, 17, true⟩]⟩,
  ⟨170, 512, 18, [⟨⟨147412, 442368⟩, 14, false⟩, ⟨⟨6289588, 18874368⟩, 21, true⟩, ⟨⟨18868564, 56623104⟩, 21, false⟩, ⟨⟨84908539, 254803968⟩, 20, true⟩, ⟨⟨14151412, 42467328⟩, 19, false⟩, ⟨⟨56605618, 169869312⟩, 21, true⟩, ⟨⟨12579058, 37748736⟩, 22, true⟩, ⟨⟨11940274, 35831808⟩, 14, false⟩, ⟨⟨37737172, 113246208⟩, 22, true⟩]⟩,
  ⟨154, 512, 18, [⟨⟨133588, 442368⟩, 14, false⟩, ⟨⟨5699764, 18874368⟩, 21, true⟩, ⟨⟨51295060, 169869312⟩, 21, false⟩, ⟨⟨57706930, 191102976⟩, 18, false⟩, ⟨⟨4274587, 14155776⟩, 19, true⟩, ⟨⟨38471284, 127401984⟩, 19, false⟩, ⟨⟨153885106, 509607936⟩, 21, false⟩, ⟨⟨129840562, 429981696⟩, 16, true⟩, ⟨⟨34196338, 113246208⟩, 22, false⟩, ⟨⟨8549083, 28311552⟩, 20, false⟩, ⟨⟨356212, 1179648⟩, 17, true⟩]⟩,
  ⟨218, 512, 18, [⟨⟨425044, 995328⟩, 12, false⟩, ⟨⟨36270388, 84934656⟩, 20, false⟩, ⟨⟨51642802, 120932352⟩, 11, true⟩, ⟨⟨11476180, 26873856⟩, 12, true⟩, ⟨⟨31483, 73728⟩, 13, false⟩]⟩,
  ⟨474, 512, 18, [⟨⟨410068, 442368⟩, 14, false⟩, ⟨⟨17496244, 18874368⟩, 21, true⟩, ⟨⟨52488532, 56623104⟩, 21, false⟩, ⟨⟨236198395, 254803968⟩, 20, true⟩, ⟨⟨177148891, 191102976⟩, 18, true⟩, ⟨⟨157465684, 169869312⟩, 21, true⟩]⟩,
  ⟨378, 512, 18, [⟨⟨6979636, 9437184⟩, 20, false⟩, ⟨⟨3726676, 5038848⟩, 8, true⟩, ⟨⟨654292, 884736⟩, 15, false⟩, ⟨⟨41874706, 56623104⟩, 21, false⟩, ⟨⟨2944315, 3981312⟩, 14, true⟩, ⟨⟨27916210, 37748736⟩, 22, false⟩, ⟨⟨13958002, 18874368⟩, 21, false⟩, ⟨⟨3489499, 4718592⟩, 19, false⟩]⟩,
  ⟨250, 512, 18, [⟨⟨324820, 663552⟩, 13, false⟩, ⟨⟨36091, 73728⟩, 13, true⟩, ⟨⟨36958708, 75497472⟩, 23, true⟩, ⟨⟨548155, 1119744⟩, 9, true⟩, ⟨⟨144370, 294912⟩, 15, true⟩, ⟨⟨9239986, 18874368⟩, 21, true⟩, ⟨⟨137044, 279936⟩, 7, true⟩]⟩,
  ⟨166, 512, 18, [⟨⟨143956, 442368⟩, 14, false⟩, ⟨⟨73705780, 226492416⟩, 23, true⟩, ⟨⟨647803, 1990656⟩, 13, false⟩, ⟨⟨9213202, 28311552⟩, 20, true⟩, ⟨⟨7773652, 23887872⟩, 15, true⟩]⟩,
  ⟨222, 512, 18, [⟨⟨32826196, 75497472⟩, 23, false⟩, ⟨⟨196957243, 452984832⟩, 24, true⟩, ⟨⟨31159252, 71663616⟩, 15, true⟩, ⟨⟨8206516, 18874368⟩, 21, false⟩, ⟨⟨865531, 1990656⟩, 13, true⟩, ⟨⟨36929332, 84934656⟩, 20, false⟩, ⟨⟨7789780, 17915904⟩, 13, true⟩]⟩,
  ⟨62, 512, 18, [⟨⟨54100, 442368⟩, 14, false⟩]⟩,
  ⟨318, 512, 18, [⟨⟨275284, 442368⟩, 14, false⟩, ⟨⟨1567828, 2519424⟩, 7, false⟩, ⟨⟨6606811, 10616832⟩, 17, false⟩, ⟨⟨35236306, 56623104⟩, 21, false⟩, ⟨⟨187927003, 301989888⟩, 25, true⟩, ⟨⟨7432660, 11943936⟩, 14, true⟩]⟩,
  ⟨65, 512, 18, [⟨⟨9675604, 75497472⟩, 23, false⟩, ⟨⟨17938, 139968⟩, 6, true⟩, ⟨⟨5442994, 42467328⟩, 19, true⟩, ⟨⟨1209556, 9437184⟩, 20, true⟩, ⟨⟨226738, 1769472⟩, 16, false⟩, ⟨⟨4837204, 37748736⟩, 22, true⟩, ⟨⟨1209394, 9437184⟩, 20, true⟩]⟩,
  ⟨449, 512, 18, [⟨⟨1553842, 1769472⟩, 16, false⟩, ⟨⟨33148756, 37748736⟩, 22, true⟩, ⟨⟨8287282, 9437184⟩, 20, true⟩]⟩,
  ⟨81, 512, 18, [⟨⟨12034900, 75497472⟩, 23, false⟩]⟩,
  ⟨337, 512, 18, [⟨⟨12445876, 18874368⟩, 21, false⟩, ⟨⟨298701019, 452984832⟩, 24, false⟩]⟩,
  ⟨169, 512, 18, [⟨⟨146548, 442368⟩, 14, false⟩, ⟨⟨150065812, 452984832⟩, 24, true⟩, ⟨⟨50021938, 150994944⟩, 24, false⟩, ⟨⟨112549339, 339738624⟩, 22, false⟩, ⟨⟨75032884, 226492416⟩, 23, true⟩, ⟨⟨7034356, 21233664⟩, 18, true⟩]⟩,
  ⟨153, 512, 18, [⟨⟨1415764, 4718592⟩, 19, false⟩, ⟨⟨25483762, 84934656⟩, 20, true⟩, ⟨⟨25483771, 84934656⟩, 20, true⟩, ⟨⟨5375476, 17915904⟩, 13, false⟩, ⟨⟨1592731, 5308416⟩, 16, false⟩, ⟨⟨21501874, 71663616⟩, 15, true⟩, ⟨⟨199090, 663552⟩, 13, true⟩]⟩,
  ⟨19, 512, 18, [⟨⟨16948, 442368⟩, 14, false⟩, ⟨⟨11569492, 301989888⟩, 25, false⟩, ⟨⟨3253915, 84934656⟩, 20, false⟩, ⟨⟨8677108, 226492416⟩, 23, true⟩, ⟨⟨9761842, 254803968⟩, 20, false⟩, ⟨⟨2169298, 56623104⟩, 21, true⟩, ⟨⟨2169307, 56623104⟩, 21, true⟩]⟩,
  ⟨275, 512, 18, [⟨⟨238132, 442368⟩, 14, false⟩, ⟨⟨137163988, 254803968⟩, 20, false⟩, ⟨⟨65099314, 120932352⟩, 11, false⟩, ⟨⟨548655931, 1019215872⟩, 22, false⟩, ⟨⟨329565268, 612220032⟩, 7, true⟩, ⟨⟨102872980, 191102976⟩, 18, true⟩, ⟨⟨243847099, 452984832⟩, 24, false⟩, ⟨⟨22860658, 42467328⟩, 19, true⟩]⟩,
  ⟨243, 512, 18, [⟨⟨210484, 442368⟩, 14, false⟩, ⟨⟨121238740, 254803968⟩, 20, false⟩, ⟨⟨51147604, 107495424⟩, 14, true⟩]⟩,
  ⟨499, 512, 18, [⟨⟨73671508, 75497472⟩, 23, false⟩, ⟨⟨4916980, 5038848⟩, 8, true⟩, ⟨⟨7770043, 7962624⟩, 15, false⟩, ⟨⟨294686002, 301989888⟩, 25, false⟩, ⟨⟨82880434, 84934656⟩, 20, true⟩, ⟨⟨93240532, 95551488⟩, 17, false⟩, ⟨⟨20720116, 21233664⟩, 18, true⟩, ⟨⟨442029268, 452984832⟩, 24, false⟩, ⟨⟨22126420, 22674816⟩, 7, true⟩]⟩,
  ⟨151, 512, 18, [⟨⟨24562, 82944⟩, 10, false⟩, ⟨⟨5589172, 18874368⟩, 21, false⟩, ⟨⟨7957972, 26873856⟩, 12, false⟩, ⟨⟨3143890, 10616832⟩, 17, true⟩, ⟨⟨84885211, 286654464⟩, 17, true⟩, ⟨⟨89426395, 301989888⟩, 25, true⟩, ⟨⟨3536884, 11943936⟩, 14, true⟩]⟩,
  ⟨375, 512, 18, [⟨⟨34228, 46656⟩, 6, false⟩, ⟨⟨6923314, 9437184⟩, 20, false⟩, ⟨⟨498478555, 679477248⟩, 23, false⟩, ⟨⟨52573906, 71663616⟩, 15, false⟩, ⟨⟨83079739, 113246208⟩, 22, true⟩, ⟨⟨3285874, 4478976⟩, 11, true⟩, ⟨⟨110773234, 150994944⟩, 24, false⟩, ⟨⟨27693307, 37748736⟩, 22, false⟩, ⟨⟨249239764, 339738624⟩, 22, true⟩]⟩
]

def leaves4 : List Leaf := [
  ⟨144, 1024, 19, [⟨⟨2665684, 18874368⟩, 21, false⟩, ⟨⟨11995570, 84934656⟩, 20, false⟩, ⟨⟨5331124, 37748736⟩, 22, false⟩, ⟨⟨127946971, 905969664⟩, 25, false⟩, ⟨⟨562267, 3981312⟩, 14, true⟩, ⟨⟨2249074, 15925248⟩, 16, true⟩]⟩,
  ⟨912, 1024, 19, [⟨⟨6308020, 7077888⟩, 18, false⟩, ⟨⟨605569906, 679477248⟩, 23, false⟩, ⟨⟨151392475, 169869312⟩, 21, false⟩, ⟨⟨33642676, 37748736⟩, 22, false⟩, ⟨⟨151392052, 169869312⟩, 21, true⟩, ⟨⟨14193010, 15925248⟩, 16, true⟩]⟩,
  ⟨322, 1024, 19, [⟨⟨418132, 1327104⟩, 14, false⟩, ⟨⟨23787028, 75497472⟩, 23, false⟩, ⟨⟨30105460, 95551488⟩, 17, false⟩, ⟨⟨9525556, 30233088⟩, 9, true⟩, ⟨⟨47573938, 150994944⟩, 24, false⟩, ⟨⟨15052699, 47775744⟩, 16, true⟩, ⟨⟨11893492, 37748736⟩, 22, true⟩, ⟨⟨2973268, 9437184⟩, 20, false⟩, ⟨⟨60208660, 191102976⟩, 18, true⟩, ⟨⟨1058356, 3359232⟩, 9, true⟩]⟩,
  ⟨834, 1024, 19, [⟨⟨1081684, 1327104⟩, 14, false⟩, ⟨⟨92303668, 113246208⟩, 22, false⟩, ⟨⟨4867570, 5971968⟩, 13, false⟩, ⟨⟨276910651, 339738624⟩, 22, true⟩, ⟨⟨11537947, 14155776⟩, 19, false⟩, ⟨⟨30767860, 37748736⟩, 22, true⟩, ⟨⟨7691860, 9437184⟩, 20, false⟩, ⟨⟨2737972, 3359232⟩, 9, true⟩]⟩,
  ⟨274, 1024, 19, [⟨⟨20250964, 75497472⟩, 23, false⟩, ⟨⟨22782322, 84934656⟩, 20, false⟩, ⟨⟨15188212, 56623104⟩, 21, true⟩, ⟨⟨39547, 147456⟩, 14, false⟩, ⟨⟨10124020, 37748736⟩, 22, false⟩, ⟨⟨3796507, 14155776⟩, 19, true⟩, ⟨⟨40496050, 150994944⟩, 24, true⟩, ⟨⟨34167124, 127401984⟩, 19, false⟩, ⟨⟨3040507, 11337408⟩, 6, true⟩, ⟨⟨25625332, 95551488⟩, 17, false⟩, ⟨⟨242966107, 905969664⟩, 25, false⟩, ⟨⟨136668466, 509607936⟩, 21, true⟩, ⟨⟨10123570, 37748736⟩, 22, true⟩]⟩,
  ⟨146, 1024, 19, [⟨⟨126676, 884736⟩, 15, false⟩, ⟨⟨48642994, 339738624⟩, 22, true⟩, ⟨⟨72964603, 509607936⟩, 21, false⟩, ⟨⟨16214356, 113246208⟩, 22, true⟩]⟩,
  ⟨338, 1024, 19, [⟨⟨48763, 147456⟩, 14, false⟩, ⟨⟨9362548, 28311552⟩, 20, true⟩, ⟨⟨61714, 186624⟩, 8, false⟩, ⟨⟨24965938, 75497472⟩, 23, false⟩]⟩,
  ⟨850, 1024, 19, [⟨⟨734932, 884736⟩, 15, false⟩, ⟨⟨3307195, 3981312⟩, 14, false⟩, ⟨⟨31357108, 37748736⟩, 22, true⟩, ⟨⟨11161819, 13436928⟩, 11, true⟩, ⟨⟨44647282, 53747712⟩, 13, true⟩, ⟨⟨317491858, 382205952⟩, 19, false⟩, ⟨⟨8819218, 10616832⟩, 17, true⟩]⟩,
  ⟨818, 1024, 19, [⟨⟨707284, 884736⟩, 15, false⟩, ⟨⟨3182779, 3981312⟩, 14, false⟩, ⟨⟨30177460, 37748736⟩, 22, true⟩, ⟨⟨120710107, 150994944⟩, 24, true⟩, ⟨⟨1342738, 1679616⟩, 8, true⟩, ⟨⟨203698738, 254803968⟩, 20, false⟩, ⟨⟨543196594, 679477248⟩, 23, true⟩, ⟨⟨30177586, 37748736⟩, 22, true⟩]⟩,
  ⟨178, 1024, 19, [⟨⟨2469268, 14155776⟩, 19, false⟩, ⟨⟨3125170, 17915904⟩, 13, true⟩]⟩,
  ⟨242, 1024, 19, [⟨⟨314452, 1327104⟩, 14, false⟩, ⟨⟨26833204, 113246208⟩, 22, false⟩, ⟨⟨38205874, 161243136⟩, 13, true⟩, ⟨⟨8490196, 35831808⟩, 14, true⟩, ⟨⟨13416850, 56623104⟩, 21, true⟩, ⟨⟨17889202, 75497472⟩, 23, true⟩, ⟨⟨139762, 589824⟩, 16, false⟩]⟩,
  ⟨754, 1024, 19, [⟨⟨651988, 884736⟩, 15, false⟩, ⟨⟨41727250, 56623104⟩, 21, false⟩, ⟨⟨2933947, 3981312⟩, 14, true⟩, ⟨⟨26405524, 35831808⟩, 14, false⟩, ⟨⟨125181460, 169869312⟩, 21, false⟩, ⟨⟨3713266, 5038848⟩, 8, false⟩, ⟨⟨41727124, 56623104⟩, 21, true⟩, ⟨⟨35207380, 47775744⟩, 16, true⟩]⟩,
  ⟨74, 1024, 19, [⟨⟨64468, 884736⟩, 15, false⟩, ⟨⟨4125970, 56623104⟩, 21, false⟩, ⟨⟨290107, 3981312⟩, 14, true⟩]⟩,
  ⟨298, 1024, 19, [⟨⟨387028, 1327104⟩, 14, false⟩, ⟨⟨24769810, 84934656⟩, 20, false⟩, ⟨⟨1741627, 5971968⟩, 13, true⟩, ⟨⟨43003, 147456⟩, 14, true⟩, ⟨⟨12385108, 42467328⟩, 19, false⟩, ⟨⟨2752219, 9437184⟩, 20, true⟩, ⟨⟨1102132, 3779136⟩, 6, true⟩, ⟨⟨435412, 1492992⟩, 11, true⟩, ⟨⟨217684, 746496⟩, 10, false⟩, ⟨⟨33023476, 113246208⟩, 22, true⟩, ⟨⟨687988, 2359296⟩, 18, true⟩]⟩,
  ⟨746, 1024, 19, [⟨⟨110093140, 150994944⟩, 24, false⟩, ⟨⟨123854779, 169869312⟩, 21, false⟩, ⟨⟨11611378, 15925248⟩, 16, false⟩, ⟨⟨22043476, 30233088⟩, 9, true⟩, ⟨⟨61926868, 84934656⟩, 20, false⟩, ⟨⟨10321138, 14155776⟩, 19, false⟩, ⟨⟨19594036, 26873856⟩, 12, true⟩, ⟨⟨41284468, 56623104⟩, 21, false⟩, ⟨⟨16532434, 22674816⟩, 7, true⟩, ⟨⟨61926706, 84934656⟩, 20, true⟩, ⟨⟨82568692, 113246208⟩, 22, false⟩, ⟨⟨30963259, 42467328⟩, 19, false⟩, ⟨⟨330274747, 452984832⟩, 24, false⟩, ⟨⟨544276, 746496⟩, 10, true⟩]⟩,
  ⟨410, 1024, 19, [⟨⟨354772, 884736⟩, 15, false⟩, ⟨⟨153260884, 382205952⟩, 19, false⟩, ⟨⟨12771739, 31850496⟩, 17, false⟩, ⟨⟨172418482, 429981696⟩, 16, true⟩, ⟨⟨136231858, 339738624⟩, 22, true⟩, ⟨⟨28736434, 71663616⟩, 15, false⟩, ⟨⟨136232020, 339738624⟩, 22, true⟩]⟩,
  ⟨698, 1024, 19, [⟨⟨905428, 1327104⟩, 14, false⟩, ⟨⟨51508756, 75497472⟩, 23, false⟩, ⟨⟨77262706, 113246208⟩, 22, false⟩, ⟨⟨21730132, 31850496⟩, 17, true⟩]⟩,
  ⟨442, 1024, 19, [⟨⟨286804, 663552⟩, 13, false⟩, ⟨⟨24473908, 56623104⟩, 21, false⟩, ⟨⟨34846642, 80621568⟩, 12, true⟩, ⟨⟨8157970, 18874368⟩, 21, true⟩, ⟨⟨12237202, 28311552⟩, 20, false⟩, ⟨⟨48948724, 113246208⟩, 22, false⟩, ⟨⟨4588948, 10616832⟩, 17, true⟩, ⟨⟨4589074, 10616832⟩, 17, false⟩, ⟨⟨61952500, 143327232⟩, 16, true⟩, ⟨⟨36712594, 84934656⟩, 20, false⟩, ⟨⟨242002, 559872⟩, 8, true⟩, ⟨⟨24475348, 56623104⟩, 21, true⟩]⟩,
  ⟨122, 1024, 19, [⟨⟨105940, 884736⟩, 15, false⟩, ⟨⟨1271188, 10616832⟩, 17, false⟩, ⟨⟨201106, 1679616⟩, 8, true⟩, ⟨⟨13559284, 113246208⟩, 22, false⟩, ⟨⟨282484, 2359296⟩, 18, true⟩]⟩,
  ⟨634, 1024, 19, [⟨⟨822484, 1327104⟩, 14, false⟩, ⟨⟨91387, 147456⟩, 14, true⟩, ⟨⟨46790578, 75497472⟩, 23, false⟩, ⟨⟨23395186, 37748736⟩, 22, false⟩, ⟨⟨5848795, 9437184⟩, 20, false⟩]⟩,
  ⟨1018, 1024, 19, []⟩,
  ⟨38, 1024, 19, [⟨⟨33364, 884736⟩, 15, false⟩, ⟨⟨2135314, 56623104⟩, 21, false⟩, ⟨⟨17082514, 452984832⟩, 24, true⟩, ⟨⟨1423540, 37748736⟩, 22, true⟩, ⟨⟨6406066, 169869312⟩, 21, false⟩, ⟨⟨51248530, 1358954496⟩, 24, false⟩, ⟨⟨22777012, 603979776⟩, 26, false⟩, ⟨⟨12161458, 322486272⟩, 14, true⟩, ⟨⟨2702548, 71663616⟩, 15, true⟩]⟩,
  ⟨422, 1024, 19, [⟨⟨365140, 884736⟩, 15, false⟩, ⟨⟨1643131, 3981312⟩, 14, false⟩, ⟨⟨15579316, 37748736⟩, 22, true⟩, ⟨⟨70107058, 169869312⟩, 21, false⟩, ⟨⟨44364628, 107495424⟩, 14, true⟩]⟩,
  ⟨22, 1024, 19, [⟨⟨19540, 884736⟩, 15, false⟩, ⟨⟨1875826, 84934656⟩, 20, false⟩, ⟨⟨468955, 21233664⟩, 18, false⟩, ⟨⟨222580, 10077696⟩, 9, false⟩, ⟨⟨2813851, 127401984⟩, 19, true⟩, ⟨⟨87931, 3981312⟩, 14, false⟩, ⟨⟨791380, 35831808⟩, 14, true⟩]⟩,
  ⟨406, 1024, 19, [⟨⟨702676, 1769472⟩, 16, false⟩, ⟨⟨889300, 2239488⟩, 10, false⟩, ⟨⟨7495003, 18874368⟩, 21, false⟩, ⟨⟨74107, 186624⟩, 8, false⟩, ⟨⟨29979442, 75497472⟩, 23, false⟩]⟩
]

def leaves : List Leaf := leaves1 ++ leaves2 ++ leaves3 ++ leaves4

def common : ℕ := 1024

/-- The exact 131 residual residues of `t mod 1024` not covered by any of the 105 leaves. -/
def residual : List ℕ :=
  [25,30,42,50,54,58,66,86,94,106,114,118,119,126,145,147,150,158,182,186,193,194,202,214,234,246,247,272,278,281,286,294,306,310,314,321,330,342,350,362,374,382,400,401,402,403,407,409,414,425,426,434,438,450,470,478,490,498,502,503,504,506,534,537,542,550,554,562,566,570,578,586,598,606,618,626,630,631,638,656,657,658,659,662,670,690,694,705,706,714,726,758,759,784,786,790,793,798,806,810,822,826,833,842,854,862,874,886,894,913,914,915,918,919,921,922,926,934,937,938,946,950,954,962,982,990,1002,1010,1014,1015,1016]

def covered (t : ℕ) : Bool :=
  leaves.any (fun l => decide (t % l.period = l.seed))

private theorem checkLeaves1 :
    leaves1.all (fun l => decide (Leaf.Valid' l ∧ l.seed < l.period ∧ l.period ∣ common)) = true := by
  decide +kernel

private theorem checkLeaves2 :
    leaves2.all (fun l => decide (Leaf.Valid' l ∧ l.seed < l.period ∧ l.period ∣ common)) = true := by
  decide +kernel

private theorem checkLeaves3 :
    leaves3.all (fun l => decide (Leaf.Valid' l ∧ l.seed < l.period ∧ l.period ∣ common)) = true := by
  decide +kernel

private theorem checkLeaves4 :
    leaves4.all (fun l => decide (Leaf.Valid' l ∧ l.seed < l.period ∧ l.period ∣ common)) = true := by
  decide +kernel

theorem leaf_valid {l : Leaf} (mem : l ∈ leaves) :
    Leaf.Valid' l ∧ l.seed < l.period ∧ l.period ∣ common := by
  unfold leaves at mem
  simp only [List.mem_append] at mem
  rcases mem with ((h | h) | h) | h
  · exact of_decide_eq_true (List.all_eq_true.mp checkLeaves1 _ h)
  · exact of_decide_eq_true (List.all_eq_true.mp checkLeaves2 _ h)
  · exact of_decide_eq_true (List.all_eq_true.mp checkLeaves3 _ h)
  · exact of_decide_eq_true (List.all_eq_true.mp checkLeaves4 _ h)

private theorem checkMod1024 :
    ∀ r : Fin 1024, covered r.val = decide (r.val ∉ residual) := by
  decide +kernel

private theorem covered_mod (t : ℕ) : covered (t % common) = covered t := by
  apply Bool.eq_iff_iff.mpr
  simp only [covered, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨l, mem, h⟩
    refine ⟨l, mem, ?_⟩
    rwa [Nat.mod_mod_of_dvd t (leaf_valid mem).2.2] at h
  · rintro ⟨l, mem, h⟩
    refine ⟨l, mem, ?_⟩
    rwa [Nat.mod_mod_of_dvd t (leaf_valid mem).2.2]

theorem covered_exact (t : ℕ) : covered t = true ↔ t % 1024 ∉ residual := by
  rw [← covered_mod t]
  have h := checkMod1024 ⟨t % 1024, Nat.mod_lt _ (by decide)⟩
  change covered (t % 1024) = decide (t % 1024 ∉ residual) at h
  change covered (t % 1024) = true ↔ t % 1024 ∉ residual
  rw [h, decide_eq_true_iff]

#print axioms safe_at'
#print axioms Leaf.sound'
#print axioms leaf_valid
#print axioms covered_exact
end CollatzConjecture.ThreeRow224HeightSixCertificates

namespace CollatzConjecture.ThreeRow224HeightSixRank
open TriplingNineStackedThree
open ThreeHeightFourNineRank (Nine)
open ThreeCompanionSevenRank (Cheap7 K)
open ThreeHeightSixGateCertificates (Height6 value)
open ThreeRow224HeightSixCertificates (H224six leaves covered leaf_valid)
open private full prior_below cheap7_imp_cheap w_cheap7_le
  from Collatz.Community.Ledger.ThreeCompanionSevenRank
open private cap_bound off_price earlier_floor
  from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private full_mark full_nine full314_of_ns nine_full_mark nine_full314 nine_prior_below
  from Collatz.Community.Ledger.ThreeAllRowsDropRank
open private all_prior_below nc_mark nc_nine nc_seed from Collatz.Community.Ledger.ThreeDeepDropRank
open private nine_paid from Collatz.Community.Ledger.ThreeHeightFourNineRank
open private scale314 original_below selected_paid from Collatz.Community.Ledger.ThreeHeightFourTransferRank
open private seed_paid from Collatz.Community.Ledger.ThreeSharedEndpointRank

set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

private instance height6Decidable (b : ℕ) : Decidable (Height6 b) := by
  unfold Height6
  infer_instance

private instance h224sixDecidable (b : ℕ) : Decidable (H224six b) := by
  unfold H224six
  infer_instance

/-- One-step K-lift of `ThreeHeightSixRank.W` on `H224six` (row 224 exact height 6), keeping
every helper class in `Cheap7 ∧ ¬Height6 ∧ ¬H224six` at its `ThreeCompanionSevenRank.W` tariff. -/
def W (b : ℕ) : ℕ :=
  if Cheap7 b ∧ ¬ Height6 b ∧ ¬ H224six b then ThreeHeightSixRank.W b
  else K * ThreeHeightSixRank.W b

private theorem raised {b : ℕ} (scope : ¬ Cheap7 b ∨ Height6 b ∨ H224six b) :
    W b = K * ThreeHeightSixRank.W b := by
  apply ite_eq_right
  intro stay
  rcases scope with bad | yes | yes
  · exact bad stay.1
  · exact stay.2.1 yes
  · exact stay.2.2 yes

private theorem bound (b : ℕ) : W b ≤ K * ThreeHeightSixRank.W b := by
  unfold W
  split
  · exact Nat.le_mul_of_pos_left _ (by decide)
  · exact le_rfl

theorem earlier_below {P : ℕ → Prop} {b : ℕ} (scope : ¬ Cheap7 b ∨ Height6 b ∨ H224six b)
    (below : TriplingAgreementBelowWith W P b) :
    TriplingAgreementBelowWith ThreeHeightSixRank.W P b := by
  intro c pos unit lt
  apply below c pos unit
  rw [raised scope]
  exact (bound c).trans_lt (Nat.mul_lt_mul_of_pos_left lt (by decide : 0 < K))

private abbrev cap : ℕ :=
  K * (K * 221464253713733114084818657377881155357234379651943905422706614710235088513393768792064)

private theorem cap_bound' (b : ℕ) : W b ≤ cap * rank b := by
  exact (bound b).trans ((Nat.mul_le_mul_left K (cap_bound b)).trans_eq (Nat.mul_assoc ..).symm)

private theorem off_price' (b : ℕ) (off : ¬ Bottom b) : W b = cap * rank b := by
  have no : ¬ Cheap7 b := by
    rintro (⟨row, _⟩ | ⟨row, _, _, _⟩ | ⟨row, _, _, _⟩)
    · exact off (Or.inl row)
    · exact off (Or.inr (Or.inl row))
    · exact off (Or.inr (Or.inr row))
  rw [raised (Or.inl no), off_price b off]
  exact (Nat.mul_assoc ..).symm

private theorem h6_ge_comp (b : ℕ) : ThreeCompanionSevenRank.W b ≤ ThreeHeightSixRank.W b := by
  unfold ThreeHeightSixRank.W
  split
  · exact le_rfl
  · exact Nat.le_mul_of_pos_left _ (by decide)

private theorem new_receipt {b c : ℕ} (hb : Bottom b) (pos : 0 < b) (height : H224six b)
    (cheap : Cheap7 c) (no6 : ¬ Height6 c) (no224 : ¬ H224six c) (size : c ≤ 2 ^ 34 * b) :
    W c < W b := by
  have fixed : W c = ThreeCompanionSevenRank.W c := by
    unfold W
    rw [ite_eq_left ⟨cheap, no6, no224⟩]
    unfold ThreeHeightSixRank.W
    exact ite_eq_left ⟨cheap, no6⟩
  have big : 81 * K * b ≤ W b := by
    rw [raised (Or.inr (Or.inr height)), show 81 * K * b = K * (81 * b) by ring]
    exact Nat.mul_le_mul_left _ ((earlier_floor b hb).trans (h6_ge_comp b))
  have factor : (2102928824402888884224 : ℕ) * 2 ^ 34 < 81 * K := by decide +kernel
  calc
    W c = ThreeCompanionSevenRank.W c := fixed
    _ ≤ 2102928824402888884224 * c := w_cheap7_le c cheap
    _ ≤ 2102928824402888884224 * (2 ^ 34 * b) := Nat.mul_le_mul_left _ size
    _ = (2102928824402888884224 * 2 ^ 34) * b := (Nat.mul_assoc ..).symm
    _ < 81 * K * b := Nat.mul_lt_mul_of_pos_right factor pos
    _ ≤ W b := big

/-- Every covered cofactor `t` of row 224 exact height 6 (`B = 2836 + 4608 * t`) is paid at `W`. -/
theorem h224six_covered_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (hit : covered t = true)
    (below : TriplingAgreementBelowWith W P (2836 + 4608 * t)) :
    P (2836 + 4608 * t) ↔ P (9 * (2836 + 4608 * t) - 1) := by
  obtain ⟨l, mem, hmod⟩ := List.any_eq_true.mp hit
  have eqMod : t % l.period = l.seed := of_decide_eq_true hmod
  have tEq : t = l.seed + l.period * (t / l.period) := by
    have hdiv := Nat.mod_add_div t l.period
    rw [eqMod] at hdiv
    exact hdiv.symm
  have bEq : 2836 + 4608 * t = value (ThreeRow224HeightSixCertificates.Leaf.source' l) (t / l.period) := by
    unfold value ThreeRow224HeightSixCertificates.Leaf.source'; dsimp only
    conv_lhs => rw [tEq]
    ring
  have hH : H224six (2836 + 4608 * t) := by
    have hquot : (2836 + 4608 * t) / 288 = 9 + 16 * t := by omega
    refine ⟨by omega, ?_, ?_⟩
    · rw [hquot]
      refine ⟨11 + 18 * t, ?_⟩
      change 56 + 72 * (9 + 16 * t) = 64 * (11 + 18 * t)
      omega
    · rw [hquot]
      rintro ⟨u, hu⟩
      change 56 + 72 * (9 + 16 * t) = 128 * u at hu
      omega
  have hbot : Bottom (2836 + 4608 * t) := Or.inl (by omega)
  rw [bEq] at below ⊢
  apply ThreeRow224HeightSixCertificates.Leaf.sound' inv (leaf_valid mem).1 (t / l.period)
  intro n cheap no224 no6 npos n9 nle
  apply below n npos n9
  rw [← bEq] at nle ⊢
  exact new_receipt hbot (by omega) hH cheap no6 no224 nle

/-- Global residue agreement at `W` reduces strictly to the three remaining callbacks of
`ThreeHeightSixRank`, with the 893/1024 covered cofactors of row 224 exact height 6 removed. -/
theorem residue_agreement_iff_remaining {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → (P n ↔ P (9 * n - 1))) ↔
    ((∀ k : ℕ, ¬ 2 ^ 8 ∣ 56 + 72 * k →
        ¬ (∃ t : ℕ, k = 9 + 16 * t ∧ covered t = true) →
        TriplingAgreementBelowWith W P (244 + 288 * k) →
        (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1))) ∧
     (∀ i : ℕ, ¬ 2 ^ 6 ∣ 272 + 432 * i → i % 576 ≠ 76 → ¬ Nine (91 + 144 * i) →
        TriplingAgreementBelowWith W P (91 + 144 * i) →
        (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1))) ∧
     (∀ h : ℕ, ¬ ((2 ^ 6 ∣ 46 + 162 * h) ∨ (2 ^ 7 ∣ 56 + 216 * h) ∨
          (∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4 ^ (g + 11) * w ∧ (3 ^ (g + 8) * w) % 32 = 19)) →
        TriplingAgreementBelowWith W P (82 + 288 * h) →
        (P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1)))) := by
  constructor
  · intro all
    exact ⟨fun k _ _ _ => all _ (by omega) (by omega),
      fun i _ _ _ _ => all _ (by omega) (by omega),
      fun h _ _ => all _ (by omega) (by omega)⟩
  rintro ⟨row224, row303, row314⟩ n positive unit
  apply agreement_of_rank_change inv (W := W) (M := cap) (by decide +kernel)
    (fun c _ _ => cap_bound' c) (fun b _ _ off => off_price' b off) ?_ positive unit
  intro b _ _ _ bottom below
  rcases bottom with row | row | row
  · obtain ⟨k, rfl⟩ : ∃ k, b = 244 + 288 * k := ⟨b / 288, by omega⟩
    by_cases high : 2 ^ 8 ∣ 56 + 72 * k
    · have outside : ¬ Cheap7 (244 + 288 * k) := by
        rintro (⟨_, lo⟩ | ⟨bad, _, _, _⟩ | ⟨bad, _, _, _⟩)
        · apply lo
          simpa only [show (244 + 288 * k) / 288 = k by omega] using high
        · omega
        · omega
      obtain ⟨m, e⟩ := high
      exact ThreeDeepDropRank.q224_from8 inv k 8 m le_rfl e
        (prior_below (full _ outside)
          (ThreeHeightSixRank.earlier_below (Or.inl outside)
            (earlier_below (Or.inl outside) below)))
    · by_cases hcov : ∃ t : ℕ, k = 9 + 16 * t ∧ covered t = true
      · obtain ⟨t, hk, hit⟩ := hcov
        have hb : 244 + 288 * k = 2836 + 4608 * t := by rw [hk]; ring
        rw [hb] at below ⊢
        exact h224six_covered_paid inv t hit below
      · exact row224 k high hcov below
  · obtain ⟨i, rfl⟩ : ∃ i, b = 91 + 144 * i := ⟨b / 144, by omega⟩
    by_cases top : 2 ^ 7 ∣ 272 + 432 * i
    · have outside : ¬ Cheap7 (91 + 144 * i) := by
        rintro (⟨bad, _⟩ | ⟨_, lo, _, _⟩ | ⟨bad, _, _, _⟩)
        · omega
        · apply lo
          simpa only [show 3 * (91 + 144 * i) - 1 = 272 + 432 * i by omega] using top
        · omega
      obtain ⟨m, e⟩ := top
      exact ThreeDeepShiftRank.q303_from7 inv i 7 m le_rfl e
        (prior_below (full _ outside)
          (ThreeHeightSixRank.earlier_below (Or.inl outside)
            (earlier_below (Or.inl outside) below)))
    · by_cases mid : 2 ^ 6 ∣ 272 + 432 * i
      · have shape : 3 * (91 + 144 * i) - 1 = 272 + 432 * i := by omega
        have h6 : Height6 (91 + 144 * i) := ⟨by omega, by rwa [shape], by rwa [shape]⟩
        exact ThreeHeightSixRank.height6_paid inv h6
          (earlier_below (Or.inr (Or.inl h6)) below)
      · by_cases mark : i % 576 = 76
        · have outside := fun hc => nc_mark i mark (cheap7_imp_cheap _ hc)
          have bd := prior_below (full _ outside)
            (ThreeHeightSixRank.earlier_below (Or.inl outside)
              (earlier_below (Or.inl outside) below))
          have ba := ThreeDeepShiftRank.prior_below (ThreeDeepShiftRank.full _ (nc_mark i mark)) bd
          have b9 := all_prior_below (full_mark i mark) ba
          have bt := nine_prior_below (nine_full_mark i mark) b9
          obtain ⟨u, hu⟩ : ∃ u, i = 76 + 576 * u := ⟨i / 576, by omega⟩
          have hb : 91 + 144 * i = 11035 + 82944 * u := by omega
          rw [hb] at bt ⊢
          exact selected_paid inv u bt
        · by_cases nine : Nine (91 + 144 * i)
          · have outside := fun hc => nc_nine i nine (cheap7_imp_cheap _ hc)
            have bd := prior_below (full _ outside)
              (ThreeHeightSixRank.earlier_below (Or.inl outside)
                (earlier_below (Or.inl outside) below))
            have ba := ThreeDeepShiftRank.prior_below (ThreeDeepShiftRank.full _ (nc_nine i nine)) bd
            have b9 := all_prior_below (full_nine i nine) ba
            exact nine_paid inv _ nine b9
          · exact row303 i mid mark nine below
  · obtain ⟨h, rfl⟩ : ∃ h, b = 82 + 288 * h := ⟨b / 288, by omega⟩
    have cursor : (82 + 288 * h) / 288 = h := by omega
    by_cases own : 2 ^ 6 ∣ 46 + 162 * h
    · have outside : ¬ Cheap7 (82 + 288 * h) := by
        rintro (⟨bad, _⟩ | ⟨bad, _, _, _⟩ | ⟨_, lo, _, _⟩)
        · omega
        · omega
        · exact lo (by rwa [cursor])
      obtain ⟨m, e⟩ := own
      exact ThreeDeepShiftRank.q314_from6 inv h 6 m le_rfl e
        (prior_below (full _ outside)
          (ThreeHeightSixRank.earlier_below (Or.inl outside)
            (earlier_below (Or.inl outside) below)))
    · by_cases comp : 2 ^ 7 ∣ 56 + 216 * h
      · have outside : ¬ Cheap7 (82 + 288 * h) := by
          rintro (⟨bad, _⟩ | ⟨bad, _, _, _⟩ | ⟨_, _, lo, _⟩)
          · omega
          · omega
          · exact lo (by rwa [cursor])
        obtain ⟨m, e⟩ := comp
        exact ThreeCompanionSevenRank.companion_from7 inv h 7 m le_rfl e
          (ThreeHeightSixRank.earlier_below (Or.inl outside)
            (earlier_below (Or.inl outside) below))
      · by_cases seed : ∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4 ^ (g + 11) * w ∧ (3 ^ (g + 8) * w) % 32 = 19
        · rcases seed with ⟨g, w, e, phase⟩
          have notSeed : (82 + 288 * h) % 9437184 ≠ 6010930 := by
            have div : 256 ∣ 4 ^ (g + 11) := by
              have d := Nat.pow_dvd_pow (4 : ℕ) (by omega : 4 ≤ g + 11)
              norm_num at d
              exact d
            obtain ⟨z, hz⟩ := div
            rw [hz, Nat.mul_assoc] at e
            omega
          have outside := fun hc => nc_seed h g w e (cheap7_imp_cheap _ hc)
          have bd := prior_below (full _ outside)
            (ThreeHeightSixRank.earlier_below (Or.inl outside)
              (earlier_below (Or.inl outside) below))
          have ba := ThreeDeepShiftRank.prior_below (ThreeDeepShiftRank.full _ (nc_seed h g w e)) bd
          have b9 := all_prior_below (full314_of_ns h notSeed) ba
          have bt := nine_prior_below (nine_full314 h notSeed) b9
          have bs := original_below (scale314 h) bt
          exact seed_paid inv h g w e phase bs
        · exact row314 h (fun bad => bad.elim own (fun rest => rest.elim comp seed)) below

#print axioms earlier_below
#print axioms h224six_covered_paid
#print axioms residue_agreement_iff_remaining
end CollatzConjecture.ThreeRow224HeightSixRank
