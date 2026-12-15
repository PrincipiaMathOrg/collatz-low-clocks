import Collatz.Community.Ledger.ThreeRow314OwnHeightFiveRank
import Collatz.Community.Ledger.ThreeRow224HeightSixFullRank

/-! # Row 314 own height 4: 52 pure-dyadic gate-list leaves covering all of it, and a one-step K-lift rank

Row 314 is `B = 82 + 288 * h` with own clause `46 + 162 * h`. Exact own height 4
(`2^4 ∥ 46 + 162 * h`) is `h = 1 + 16 * t`, i.e. `B = 370 + 4608 * t`.

The 52 leaves below (periods 16..256, all dividing 256) cover every class of `t mod 256`,
so the whole of row 314 own height 4 is paid. Each leaf is an exact chain of dyadic gates in the
`ThreeHeightSixGateCertificates` framework. Every gate helper is in `Cheap7`, avoids `Height6`,
`H224six` and row 314 own height at least 4 (`Safe4`: `9 c ≢ 2 mod 256`), and is at most `2^34`
times the source.

The rank `ThreeRow314OwnHeightFourRank.W` K-lifts `ThreeRow314OwnHeightFiveRank.W` on `H314own4`.
`residue_agreement_iff_remaining` lowers the row 314 own clause from `2^5` to `2^4`, and (using
`ThreeRow224HeightSixFullRank.h224six_all_paid`) replaces the covered row 224 clause by all of
exact height 6. Row 303 is unchanged.

Credit: the certificate framework is by the authors of `ThreeHeightSixGateCertificates`,
`ThreeHeightSixFullRank`, `ThreeRow224HeightSixRank` and `ThreeRow224HeightSixFullRank`. The
leaves were found by an exact two-sided meet search.
-/

namespace CollatzConjecture.ThreeRow314OwnHeightFourCertificates
open Function TriplingNineStackedThree
open ThreeCompanionSevenRank (Cheap7)
open ThreeHeightSixGateCertificates (Form value upper endpoint Avoids Height6 Gate connects Leaf)
open ThreeRow224HeightSixCertificates (H224six Safe' safe_at')
open ThreeRow314OwnHeightFiveCertificates (H314own5)
open private endpoint_value upper_value mod_val avoids_at label endpoints_labels
  from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

/-- Exact own height 4 on row 314: `c % 288 = 82` and `2^4 ∥ 46 + 162 * (c / 288)`. -/
def H314own4 (c : ℕ) : Prop :=
  c % 288 = 82 ∧ 2 ^ 4 ∣ 46 + 162 * (c / 288) ∧ ¬ 2 ^ 5 ∣ 46 + 162 * (c / 288)

/-- `Safe'`, and on row 314 the helper also has own height below 4 (`9 c ≢ 2 mod 256`). -/
def Safe4 (f : Form) : Prop :=
  Safe' f ∧ (f.constant % 288 = 82 → Avoids (9 * f.constant) (9 * f.slope) 256 2)

instance (f : Form) : Decidable (Safe4 f) := by
  unfold Safe4
  infer_instance

theorem safe_at4 {f : Form} (safe : Safe4 f) (k : ℕ) :
    Cheap7 (value f k) ∧ ¬ H224six (value f k) ∧ ¬ Height6 (value f k) ∧
      ¬ H314own5 (value f k) ∧ ¬ H314own4 (value f k) ∧ value f k % 9 = 1 := by
  obtain ⟨s, extra⟩ := safe
  obtain ⟨cheap, n224, n6, _, unit⟩ := safe_at' s k
  let c := value f k
  have mul (x : ℕ) : x * c = x * f.constant + (x * f.slope) * k := by
    unfold c value
    ring
  have low : c % 288 = 82 → ¬ 16 ∣ 46 + 162 * (c / 288) := by
    rintro row ⟨u, hu⟩
    rcases s with ⟨start, stride, _⟩ | ⟨start, stride, _⟩ | ⟨start, stride, _⟩
    · have r := mod_val f k _ _ start stride
      change c % 288 = 244 at r
      omega
    · have r := mod_val f k _ _ start stride
      change c % 144 = 91 at r
      omega
    · have am := avoids_at (extra start) k
      rw [← mul 9] at am
      exact am (by omega)
  refine ⟨cheap, n224, n6, ?_, ?_, unit⟩
  · rintro ⟨row, ⟨u, hu⟩, _⟩
    exact low row ⟨2 * u, by change 46 + 162 * (c / 288) = 32 * u at hu; omega⟩
  · rintro ⟨row, hd, _⟩
    exact low row hd

def Gate.Valid4 (source : Form) (g : Gate) : Prop :=
  0 < g.form.constant ∧ 2 ^ g.clocks ∣ g.form.slope ∧ Safe4 g.form ∧
    g.form.constant ≤ 2 ^ 34 * source.constant ∧ g.form.slope ≤ 2 ^ 34 * source.slope

instance (source : Form) (g : Gate) : Decidable (Gate.Valid4 source g) := by
  unfold Gate.Valid4
  infer_instance

private theorem gate_sound4 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {source : Form} {g : Gate} (ok : Gate.Valid4 source g) (k : ℕ)
    (buy : ∀ n, Cheap7 n → ¬ H224six n → ¬ Height6 n → ¬ H314own5 n → ¬ H314own4 n → 0 < n → n % 9 = 1 →
      n ≤ 2 ^ 34 * value source k → (P n ↔ P (9 * n - 1))) :
    P (value g.entry k) ↔ P (value g.exit k) := by
  obtain ⟨pos, precise, safe, base, step⟩ := ok
  obtain ⟨cheap, no224, no6, no5, no4, unit⟩ := safe_at4 safe k
  have bound : value g.form k ≤ 2 ^ 34 * value source k := calc
    _ ≤ 2 ^ 34 * source.constant + (2 ^ 34 * source.slope) * k :=
      Nat.add_le_add base (Nat.mul_le_mul_right k step)
    _ = _ := by unfold value; ring
  have pay := buy (value g.form k) cheap no224 no6 no5 no4 (by unfold value; omega) unit bound
  obtain ⟨low, high⟩ := endpoints_labels inv (k := k) pos precise
  have same := low.symm.trans (pay.trans high)
  cases h : g.backwards
  · simpa [Gate.entry, Gate.exit, h] using same
  · simpa [Gate.entry, Gate.exit, h] using same.symm

private theorem connects_sound4 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {source : Form} {gs : List Gate} {x y : Form}
    (safe : gs.all (fun g => decide (Gate.Valid4 source g)) = true) (path : connects x gs y = true)
    (k : ℕ) (buy : ∀ n, Cheap7 n → ¬ H224six n → ¬ Height6 n → ¬ H314own5 n → ¬ H314own4 n → 0 < n → n % 9 = 1 →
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
    exact (gate_sound4 inv (of_decide_eq_true first) k buy).trans (ih rest next)

/-- Source form for row 314 own height 4: `B = 370 + 4608 * (seed + period * v)`. -/
def Leaf.source4 (l : Leaf) : Form := ⟨370 + 4608 * l.seed, 4608 * l.period⟩

def Leaf.Valid4 (l : Leaf) : Prop :=
  2 ^ l.clocks ∣ (Leaf.source4 l).slope ∧
  (l.gates.all fun g => decide (Gate.Valid4 (Leaf.source4 l) g)) = true ∧
  connects (endpoint (Leaf.source4 l) l.clocks) l.gates
    (endpoint (upper (Leaf.source4 l)) l.clocks) = true

instance (l : Leaf) : Decidable (Leaf.Valid4 l) := by
  unfold Leaf.Valid4
  infer_instance

theorem Leaf.sound4 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {l : Leaf} (valid : Leaf.Valid4 l) (v : ℕ)
    (buy : ∀ n, Cheap7 n → ¬ H224six n → ¬ Height6 n → ¬ H314own5 n → ¬ H314own4 n → 0 < n → n % 9 = 1 →
      n ≤ 2 ^ 34 * value (Leaf.source4 l) v → (P n ↔ P (9 * n - 1))) :
    P (value (Leaf.source4 l) v) ↔ P (9 * value (Leaf.source4 l) v - 1) := by
  obtain ⟨precise, checked, path⟩ := valid
  have hpos : 0 < (Leaf.source4 l).constant := by
    change 0 < 370 + 4608 * l.seed; omega
  obtain ⟨left, right⟩ := endpoints_labels inv (k := v) hpos precise
  exact left.trans ((connects_sound4 inv checked path v buy).trans right.symm)

/-! ## The 52 verified leaves (all of row 314 own height 4) -/

def leaves1 : List Leaf := [
  ⟨8, 16, 13, [⟨⟨297874, 589824⟩, 16, false⟩, ⟨⟨10723474, 21233664⟩, 18, true⟩, ⟨⟨2382994, 4718592⟩, 19, true⟩]⟩,
  ⟨4, 32, 14, [⟨⟨57768148, 452984832⟩, 24, false⟩, ⟨⟨14442004, 113246208⟩, 22, false⟩, ⟨⟨6092722, 47775744⟩, 16, true⟩, ⟨⟨11899, 93312⟩, 7, false⟩, ⟨⟨150427, 1179648⟩, 17, true⟩, ⟨⟨225595, 1769472⟩, 16, false⟩, ⟨⟨19250578, 150994944⟩, 24, true⟩, ⟨⟨2406322, 18874368⟩, 21, true⟩]⟩,
  ⟨7, 32, 14, [⟨⟨33411412, 150994944⟩, 24, false⟩, ⟨⟨3344914, 15116544⟩, 8, true⟩, ⟨⟨66822868, 301989888⟩, 25, true⟩, ⟨⟨50115412, 226492416⟩, 23, false⟩]⟩,
  ⟨10, 32, 14, [⟨⟨5945140, 18874368⟩, 21, false⟩, ⟨⟨71341723, 226492416⟩, 23, false⟩, ⟨⟨120389140, 382205952⟩, 19, false⟩, ⟨⟨8917714, 28311552⟩, 20, true⟩, ⟨⟨142680916, 452984832⟩, 24, false⟩, ⟨⟨743122, 2359296⟩, 18, false⟩, ⟨⟨5944987, 18874368⟩, 21, false⟩, ⟨⟨11611, 36864⟩, 12, true⟩, ⟨⟨23781844, 75497472⟩, 23, false⟩, ⟨⟨53509042, 169869312⟩, 21, false⟩, ⟨⟨11890900, 37748736⟩, 22, true⟩, ⟨⟨107020594, 339738624⟩, 22, true⟩, ⟨⟨1785691, 5668704⟩, 5, false⟩, ⟨⟨26755156, 84934656⟩, 20, true⟩]⟩,
  ⟨13, 32, 14, [⟨⟨5786452, 14155776⟩, 19, false⟩, ⟨⟨482203, 1179648⟩, 17, true⟩, ⟨⟨61720948, 150994944⟩, 24, false⟩, ⟨⟨1029844, 2519424⟩, 7, true⟩, ⟨⟨15067, 36864⟩, 12, true⟩]⟩,
  ⟨15, 32, 14, [⟨⟨71160148, 150994944⟩, 24, false⟩, ⟨⟨7124050, 15116544⟩, 8, true⟩, ⟨⟨142320340, 301989888⟩, 25, true⟩, ⟨⟨106738516, 226492416⟩, 23, false⟩, ⟨⟨5003380, 10616832⟩, 17, true⟩, ⟨⟨555922, 1179648⟩, 17, false⟩, ⟨⟨20013202, 42467328⟩, 19, true⟩, ⟨⟨4447378, 9437184⟩, 20, true⟩, ⟨⟨35579188, 75497472⟩, 23, true⟩, ⟨⟨35579323, 75497472⟩, 23, false⟩, ⟨⟨135090235, 286654464⟩, 17, false⟩, ⟨⟨213475924, 452984832⟩, 24, true⟩]⟩,
  ⟨18, 32, 14, [⟨⟨170648020, 301989888⟩, 25, false⟩, ⟨⟨80991154, 143327232⟩, 16, true⟩, ⟨⟨63992530, 113246208⟩, 22, false⟩, ⟨⟨42661684, 75497472⟩, 23, true⟩, ⟨⟨999892, 1769472⟩, 16, true⟩, ⟨⟨85333204, 150994944⟩, 24, false⟩, ⟨⟨158203, 279936⟩, 7, true⟩, ⟨⟨21333394, 37748736⟩, 22, false⟩, ⟨⟨421876, 746496⟩, 10, true⟩, ⟨⟨128003284, 226492416⟩, 23, true⟩, ⟨⟨24000724, 42467328⟩, 19, true⟩, ⟨⟨21329236, 37748736⟩, 22, false⟩, ⟨⟨121476628, 214990848⟩, 15, false⟩, ⟨⟨107979220, 191102976⟩, 18, true⟩, ⟨⟨10664596, 18874368⟩, 21, false⟩, ⟨⟨3999124, 7077888⟩, 18, false⟩]⟩,
  ⟨19, 32, 14, [⟨⟨222580, 373248⟩, 9, false⟩, ⟨⟨2813851, 4718592⟩, 19, true⟩, ⟨⟨87931, 147456⟩, 14, false⟩, ⟨⟨791380, 1327104⟩, 14, true⟩, ⟨⟨263764, 442368⟩, 14, false⟩, ⟨⟨101285524, 169869312⟩, 21, true⟩, ⟨⟨180063154, 301989888⟩, 25, false⟩, ⟨⟨16880914, 28311552⟩, 20, false⟩, ⟨⟨135047314, 226492416⟩, 23, true⟩, ⟨⟨227892340, 382205952⟩, 19, false⟩, ⟨⟨1186939, 1990656⟩, 13, true⟩, ⟨⟨151928443, 254803968⟩, 20, false⟩, ⟨⟨37982107, 63700992⟩, 18, false⟩, ⟨⟨90031636, 150994944⟩, 24, true⟩, ⟨⟨90031762, 150994944⟩, 24, true⟩, ⟨⟨270095860, 452984832⟩, 24, true⟩, ⟨⟨90032050, 150994944⟩, 24, true⟩]⟩,
  ⟨21, 32, 14, [⟨⟨291412, 442368⟩, 14, false⟩, ⟨⟨99468820, 150994944⟩, 24, true⟩, ⟨⟨1311355, 1990656⟩, 13, false⟩, ⟨⟨18650386, 28311552⟩, 20, true⟩, ⟨⟨15736276, 23887872⟩, 15, true⟩, ⟨⟨12433492, 18874368⟩, 21, false⟩, ⟨⟨377667316, 573308928⟩, 18, false⟩, ⟨⟨298403794, 452984832⟩, 24, false⟩, ⟨⟨59748148, 90699264⟩, 9, true⟩, ⟨⟨39832084, 60466176⟩, 10, false⟩, ⟨⟨49733947, 75497472⟩, 23, true⟩, ⟨⟨198935956, 301989888⟩, 25, true⟩]⟩
]

def leaves2 : List Leaf := [
  ⟨22, 32, 14, [⟨⟨78144724, 113246208⟩, 22, false⟩, ⟨⟨351651250, 509607936⟩, 21, false⟩, ⟨⟨208383922, 301989888⟩, 25, false⟩, ⟨⟨52095988, 75497472⟩, 23, true⟩, ⟨⟨2060434, 2985984⟩, 12, false⟩, ⟨⟨13023892, 18874368⟩, 21, true⟩, ⟨⟨234430651, 339738624⟩, 22, true⟩, ⟨⟨52095700, 75497472⟩, 23, true⟩, ⟨⟨813970, 1179648⟩, 17, false⟩, ⟨⟨29302930, 42467328⟩, 19, true⟩, ⟨⟨6511762, 9437184⟩, 20, true⟩]⟩,
  ⟨23, 32, 14, [⟨⟨33652, 46656⟩, 6, false⟩, ⟨⟨163361620, 226492416⟩, 23, false⟩, ⟨⟨122521492, 169869312⟩, 21, true⟩, ⟨⟨40840498, 56623104⟩, 21, false⟩, ⟨⟨275673403, 382205952⟩, 19, true⟩, ⟨⟨850843, 1179648⟩, 17, true⟩, ⟨⟨81680500, 113246208⟩, 22, false⟩, ⟨⟨8614738, 11943936⟩, 14, false⟩, ⟨⟨116298964, 161243136⟩, 13, true⟩, ⟨⟨206753851, 286654464⟩, 17, false⟩, ⟨⟨326722132, 452984832⟩, 24, true⟩]⟩,
  ⟨28, 32, 14, [⟨⟨1035154, 1179648⟩, 17, false⟩, ⟨⟨37265554, 42467328⟩, 19, true⟩, ⟨⟨8281234, 9437184⟩, 20, true⟩]⟩,
  ⟨31, 32, 14, [⟨⟨146657620, 150994944⟩, 24, false⟩, ⟨⟨14682322, 15116544⟩, 8, true⟩, ⟨⟨293315284, 301989888⟩, 25, true⟩, ⟨⟨219984724, 226492416⟩, 23, false⟩, ⟨⟨3262708, 3359232⟩, 9, false⟩, ⟨⟨293312539, 301989888⟩, 25, false⟩, ⟨⟨73328050, 75497472⟩, 23, false⟩, ⟨⟨73328059, 75497472⟩, 23, false⟩, ⟨⟨278417467, 286654464⟩, 17, false⟩, ⟨⟨439968340, 452984832⟩, 24, true⟩]⟩,
  ⟨0, 64, 15, [⟨⟨24283, 18874368⟩, 21, true⟩, ⟨⟨777106, 603979776⟩, 26, false⟩, ⟨⟨291412, 226492416⟩, 23, true⟩, ⟨⟨48628, 37748736⟩, 22, false⟩, ⟨⟨109396, 84934656⟩, 20, true⟩, ⟨⟨779572, 603979776⟩, 26, false⟩, ⟨⟨23122, 17915904⟩, 13, false⟩, ⟨⟨97435, 75497472⟩, 23, true⟩, ⟨⟨1522, 1179648⟩, 17, true⟩, ⟨⟨2962, 2359296⟩, 18, false⟩, ⟨⟨106642, 84934656⟩, 20, true⟩, ⟨⟨23698, 18874368⟩, 21, true⟩]⟩,
  ⟨1, 64, 15, [⟨⟨19954, 1179648⟩, 17, false⟩, ⟨⟨5108212, 301989888⟩, 25, true⟩, ⟨⟨33652, 1990656⟩, 13, false⟩, ⟨⟨5105044, 301989888⟩, 25, false⟩, ⟨⟨807634, 47775744⟩, 16, true⟩, ⟨⟨134578, 7962624⟩, 15, false⟩]⟩,
  ⟨2, 64, 15, [⟨⟨7357780, 226492416⟩, 23, false⟩, ⟨⟨873019, 26873856⟩, 12, true⟩, ⟨⟨9810388, 301989888⟩, 25, true⟩, ⟨⟨2395, 73728⟩, 13, true⟩, ⟨⟨76690, 2359296⟩, 18, false⟩, ⟨⟨2760850, 84934656⟩, 20, true⟩, ⟨⟨613522, 18874368⟩, 21, true⟩]⟩,
  ⟨3, 64, 15, [⟨⟨1362772, 28311552⟩, 20, false⟩, ⟨⟨818587, 17006112⟩, 5, false⟩, ⟨⟨6132475, 127401984⟩, 19, false⟩, ⟨⟨113563, 2359296⟩, 18, true⟩, ⟨⟨21803860, 452984832⟩, 24, false⟩]⟩,
  ⟨5, 64, 15, [⟨⟨1234, 15552⟩, 6, false⟩, ⟨⟨2995444, 37748736⟩, 22, true⟩, ⟨⟨47928754, 603979776⟩, 26, true⟩, ⟨⟨11982484, 150994944⟩, 24, true⟩, ⟨⟨29620, 373248⟩, 9, true⟩]⟩
]

def leaves3 : List Leaf := [
  ⟨6, 64, 15, [⟨⟨4035412, 42467328⟩, 19, false⟩, ⟨⟨12106162, 127401984⟩, 19, false⟩, ⟨⟨672562, 7077888⟩, 18, true⟩, ⟨⟨2553778, 26873856⟩, 12, false⟩, ⟨⟨43046290, 452984832⟩, 24, false⟩, ⟨⟨168148, 1769472⟩, 16, true⟩, ⟨⟨3585844, 37748736⟩, 22, false⟩, ⟨⟨7003, 73728⟩, 13, true⟩]⟩,
  ⟨9, 64, 15, [⟨⟨105940, 746496⟩, 10, false⟩, ⟨⟨1339282, 9437184⟩, 20, false⟩, ⟨⟨30510514, 214990848⟩, 15, false⟩, ⟨⟨476722, 3359232⟩, 9, false⟩, ⟨⟨27120187, 191102976⟩, 18, true⟩, ⟨⟨24106843, 169869312⟩, 21, false⟩, ⟨⟨3813778, 26873856⟩, 12, true⟩, ⟨⟨9039988, 63700992⟩, 18, false⟩, ⟨⟨16071058, 113246208⟩, 22, false⟩, ⟨⟨2008882, 14155776⟩, 19, true⟩, ⟨⟨188308, 1327104⟩, 14, false⟩, ⟨⟨36155314, 254803968⟩, 20, true⟩, ⟨⟨24102964, 169869312⟩, 21, false⟩, ⟨⟨5356180, 37748736⟩, 22, false⟩]⟩,
  ⟨11, 64, 15, [⟨⟨52285780, 301989888⟩, 25, false⟩, ⟨⟨5234482, 30233088⟩, 9, true⟩, ⟨⟨104571604, 603979776⟩, 26, true⟩, ⟨⟨2757268, 15925248⟩, 16, false⟩, ⟨⟨35332948, 204073344⟩, 7, false⟩, ⟨⟨52286068, 301989888⟩, 25, true⟩]⟩,
  ⟨12, 64, 15, [⟨⟨3563227, 18874368⟩, 21, false⟩, ⟨⟨171034930, 905969664⟩, 25, false⟩, ⟨⟨48103570, 254803968⟩, 20, false⟩, ⟨⟨42758740, 226492416⟩, 23, true⟩, ⟨⟨1781650, 9437184⟩, 20, true⟩, ⟨⟨30441394, 161243136⟩, 13, false⟩, ⟨⟨128279764, 679477248⟩, 23, true⟩, ⟨⟨445330, 2359296⟩, 18, false⟩, ⟨⟨16031890, 84934656⟩, 20, true⟩, ⟨⟨3562642, 18874368⟩, 21, true⟩]⟩,
  ⟨14, 64, 15, [⟨⟨519058, 2359296⟩, 18, false⟩, ⟨⟨18686098, 84934656⟩, 20, true⟩, ⟨⟨4152466, 18874368⟩, 21, true⟩]⟩,
  ⟨17, 64, 15, [⟨⟨236116, 884736⟩, 15, false⟩, ⟨⟨204004468, 764411904⟩, 20, false⟩, ⟨⟨1062523, 3981312⟩, 14, true⟩, ⟨⟨4250107, 15925248⟩, 16, false⟩, ⟨⟨4250098, 15925248⟩, 16, false⟩, ⟨⟨136003195, 509607936⟩, 21, true⟩, ⟨⟨944434, 3538944⟩, 17, false⟩, ⟨⟨161184178, 603979776⟩, 26, true⟩, ⟨⟨6374962, 23887872⟩, 15, true⟩, ⟨⟨135999316, 509607936⟩, 21, true⟩, ⟨⟨80592274, 301989888⟩, 25, true⟩, ⟨⟨10074034, 37748736⟩, 22, true⟩]⟩,
  ⟨20, 64, 15, [⟨⟨142132564, 452984832⟩, 24, false⟩, ⟨⟨71066260, 226492416⟩, 23, false⟩, ⟨⟨26649748, 84934656⟩, 20, false⟩, ⟨⟨189507547, 603979776⟩, 26, true⟩, ⟨⟨319794004, 1019215872⟩, 22, true⟩, ⟨⟨179884603, 573308928⟩, 18, true⟩, ⟨⟨71065522, 226492416⟩, 23, true⟩, ⟨⟨189508402, 603979776⟩, 26, false⟩, ⟨⟨16864210, 53747712⟩, 13, false⟩, ⟨⟨75888946, 241864704⟩, 12, true⟩, ⟨⟨284262580, 905969664⟩, 25, true⟩, ⟨⟨702676, 2239488⟩, 10, true⟩, ⟨⟨1110331, 3538944⟩, 17, false⟩, ⟨⟨94748050, 301989888⟩, 25, true⟩, ⟨⟨11843506, 37748736⟩, 22, true⟩]⟩,
  ⟨25, 64, 15, [⟨⟨346708, 884736⟩, 15, false⟩, ⟨⟨299555956, 764411904⟩, 20, false⟩, ⟨⟨1560187, 3981312⟩, 14, true⟩, ⟨⟨1386802, 3538944⟩, 17, false⟩, ⟨⟨14792635, 37748736⟩, 22, false⟩, ⟨⟨118341010, 301989888⟩, 25, true⟩, ⟨⟨14792626, 37748736⟩, 22, true⟩]⟩,
  ⟨26, 64, 15, [⟨⟨92300500, 226492416⟩, 23, false⟩, ⟨⟨415352242, 1019215872⟩, 22, false⟩, ⟨⟨304210, 746496⟩, 10, false⟩, ⟨⟨46149778, 113246208⟩, 22, true⟩, ⟨⟨77877748, 191102976⟩, 18, false⟩, ⟨⟨5768722, 14155776⟩, 19, true⟩, ⟨⟨123062644, 301989888⟩, 25, false⟩, ⟨⟨467253460, 1146617856⟩, 19, true⟩]⟩
]

def leaves4 : List Leaf := [
  ⟨27, 64, 15, [⟨⟨127783252, 301989888⟩, 25, false⟩, ⟨⟨95837428, 226492416⟩, 23, true⟩, ⟨⟨255566548, 603979776⟩, 26, true⟩, ⟨⟨6738580, 15925248⟩, 16, false⟩, ⟨⟨23959252, 56623104⟩, 21, false⟩, ⟨⟨3369268, 7962624⟩, 15, true⟩]⟩,
  ⟨29, 64, 15, [⟨⟨4287700, 9437184⟩, 20, false⟩, ⟨⟨308715067, 679477248⟩, 23, false⟩, ⟨⟨308715058, 679477248⟩, 23, false⟩, ⟨⟨520956658, 1146617856⟩, 19, false⟩, ⟨⟨411620059, 905969664⟩, 25, true⟩, ⟨⟨7235506, 15925248⟩, 16, true⟩, ⟨⟨9647506, 21233664⟩, 18, true⟩, ⟨⟨102906802, 226492416⟩, 23, true⟩, ⟨⟨65120788, 143327232⟩, 16, true⟩, ⟨⟨205813972, 452984832⟩, 24, true⟩, ⟨⟨154364338, 339738624⟩, 22, true⟩, ⟨⟨463093138, 1019215872⟩, 22, true⟩, ⟨⟨57886642, 127401984⟩, 19, true⟩, ⟨⟨56530, 124416⟩, 9, true⟩]⟩,
  ⟨30, 64, 15, [⟨⟨319384468, 679477248⟩, 23, false⟩, ⟨⟨212922964, 452984832⟩, 24, true⟩, ⟨⟨14971195, 31850496⟩, 17, true⟩, ⟨⟨4736980, 10077696⟩, 9, false⟩, ⟨⟨3326932, 7077888⟩, 18, true⟩, ⟨⟨311860, 663552⟩, 13, false⟩, ⟨⟨141930964, 301989888⟩, 25, true⟩, ⟨⟨34651, 73728⟩, 13, true⟩]⟩,
  ⟨32, 64, 15, [⟨⟨9461467, 18874368⟩, 21, true⟩, ⟨⟨302766994, 603979776⟩, 26, false⟩, ⟨⟨113537620, 226492416⟩, 23, true⟩, ⟨⟨151384276, 301989888⟩, 25, true⟩, ⟨⟨28384660, 56623104⟩, 21, true⟩, ⟨⟨1182610, 2359296⟩, 18, false⟩, ⟨⟨42573970, 84934656⟩, 20, true⟩, ⟨⟨9460882, 18874368⟩, 21, true⟩]⟩,
  ⟨33, 64, 15, [⟨⟨14633812, 28311552⟩, 20, false⟩, ⟨⟨1219483, 2359296⟩, 18, true⟩, ⟨⟨11720404, 22674816⟩, 7, false⟩, ⟨⟨197558740, 382205952⟩, 19, true⟩, ⟨⟨87803956, 169869312⟩, 21, true⟩]⟩,
  ⟨34, 64, 15, [⟨⟨353332, 663552⟩, 13, false⟩, ⟨⟨20100628, 37748736⟩, 22, false⟩, ⟨⟨10050292, 18874368⟩, 21, false⟩, ⟨⟨482413780, 905969664⟩, 25, true⟩, ⟨⟨39259, 73728⟩, 13, true⟩, ⟨⟨1256338, 2359296⟩, 18, false⟩, ⟨⟨45228178, 84934656⟩, 20, true⟩, ⟨⟨10050706, 18874368⟩, 21, true⟩]⟩,
  ⟨35, 64, 15, [⟨⟨165528244, 301989888⟩, 25, false⟩, ⟨⟨149143636, 272097792⟩, 9, true⟩, ⟨⟨662113108, 1207959552⟩, 27, true⟩, ⟨⟨235684180, 429981696⟩, 16, false⟩, ⟨⟨165528532, 301989888⟩, 25, true⟩, ⟨⟨82765108, 150994944⟩, 24, false⟩, ⟨⟨124147666, 226492416⟩, 23, false⟩, ⟨⟨1293202, 2359296⟩, 18, true⟩, ⟨⟨248296276, 452984832⟩, 24, false⟩]⟩,
  ⟨37, 64, 15, [⟨⟨512596, 884736⟩, 15, false⟩, ⟨⟨5190004, 8957952⟩, 12, false⟩, ⟨⟨524895220, 905969664⟩, 25, true⟩, ⟨⟨576667, 995328⟩, 12, true⟩, ⟨⟨349930900, 603979776⟩, 26, true⟩]⟩,
  ⟨38, 64, 15, [⟨⟨269532244, 452984832⟩, 24, false⟩, ⟨⟨359375860, 603979776⟩, 26, false⟩, ⟨⟨9475732, 15925248⟩, 16, true⟩]⟩
]

def leaves5 : List Leaf := [
  ⟨41, 64, 15, [⟨⟨18174196, 28311552⟩, 20, false⟩, ⟨⟨327135547, 509607936⟩, 21, true⟩, ⟨⟨6815188, 10616832⟩, 17, false⟩, ⟨⟨539092, 839808⟩, 7, true⟩, ⟨⟨47323, 73728⟩, 13, true⟩]⟩,
  ⟨43, 64, 15, [⟨⟨203280724, 301989888⟩, 25, false⟩, ⟨⟨20351026, 30233088⟩, 9, true⟩, ⟨⟨101640340, 150994944⟩, 24, false⟩, ⟨⟨771831316, 1146617856⟩, 19, true⟩, ⟨⟨13567348, 20155392⟩, 10, true⟩, ⟨⟨38115028, 56623104⟩, 21, false⟩, ⟨⟨114345010, 169869312⟩, 21, false⟩, ⟨⟨192957202, 286654464⟩, 17, false⟩, ⟨⟨50819995, 75497472⟩, 23, false⟩, ⟨⟨5359924, 7962624⟩, 15, true⟩, ⟨⟨304919380, 452984832⟩, 24, false⟩, ⟨⟨45789652, 68024448⟩, 7, false⟩, ⟨⟨686070100, 1019215872⟩, 22, true⟩]⟩,
  ⟨44, 64, 15, [⟨⟨3250036, 4718592⟩, 19, false⟩, ⟨⟨78000859, 113246208⟩, 22, true⟩, ⟨⟨234002548, 339738624⟩, 22, true⟩, ⟨⟨4875058, 7077888⟩, 18, true⟩, ⟨⟨1218772, 1769472⟩, 16, true⟩, ⟨⟨609364, 884736⟩, 15, false⟩, ⟨⟨350993620, 509607936⟩, 21, false⟩, ⟨⟨623988667, 905969664⟩, 25, true⟩, ⟨⟨15617332, 22674816⟩, 7, true⟩, ⟨⟨58498939, 84934656⟩, 20, false⟩, ⟨⟨14624731, 21233664⟩, 18, false⟩, ⟨⟨296150356, 429981696⟩, 16, false⟩, ⟨⟨207995860, 301989888⟩, 25, true⟩, ⟨⟨50779, 73728⟩, 13, false⟩, ⟨⟨25998994, 37748736⟩, 22, false⟩, ⟨⟨116995474, 169869312⟩, 21, true⟩, ⟨⟨155994004, 226492416⟩, 23, true⟩, ⟨⟨14624443, 21233664⟩, 18, true⟩, ⟨⟨25998868, 37748736⟩, 22, true⟩, ⟨⟨457012, 663552⟩, 13, true⟩, ⟨⟨1624978, 2359296⟩, 18, false⟩, ⟨⟨58499218, 84934656⟩, 20, true⟩, ⟨⟨12999826, 18874368⟩, 21, true⟩]⟩,
  ⟨46, 64, 15, [⟨⟨7256404, 10077696⟩, 9, false⟩, ⟨⟨5096404, 7077888⟩, 18, true⟩, ⟨⟨27178804, 37748736⟩, 22, false⟩, ⟨⟨53083, 73728⟩, 13, true⟩]⟩,
  ⟨49, 64, 15, [⟨⟨1357012, 1769472⟩, 16, false⟩, ⟨⟨879346738, 1146617856⟩, 19, false⟩, ⟨⟨130273588, 169869312⟩, 21, true⟩, ⟨⟨694792756, 905969664⟩, 25, true⟩]⟩,
  ⟨52, 64, 15, [⟨⟨1919890, 2359296⟩, 18, false⟩, ⟨⟨69116050, 84934656⟩, 20, true⟩, ⟨⟨15359122, 18874368⟩, 21, true⟩]⟩,
  ⟨57, 64, 15, [⟨⟨65755, 73728⟩, 13, true⟩]⟩,
  ⟨58, 64, 15, [⟨⟨137025748, 150994944⟩, 24, false⟩, ⟨⟨548102962, 603979776⟩, 26, false⟩, ⟨⟨102769300, 113246208⟩, 22, true⟩, ⟨⟨274051540, 301989888⟩, 25, true⟩, ⟨⟨66907, 73728⟩, 13, true⟩, ⟨⟨274057588, 301989888⟩, 25, false⟩, ⟨⟨1040562388, 1146617856⟩, 19, true⟩]⟩,
  ⟨59, 64, 15, [⟨⟨836363764, 905969664⟩, 25, false⟩, ⟨⟨5513140, 5971968⟩, 13, true⟩, ⟨⟨156818548, 169869312⟩, 21, false⟩, ⟨⟨557577010, 603979776⟩, 26, true⟩, ⟨⟨627274162, 679477248⟩, 23, true⟩, ⟨⟨139394260, 150994944⟩, 24, true⟩, ⟨⟨1089010, 1179648⟩, 17, false⟩, ⟨⟨68059, 73728⟩, 13, false⟩, ⟨⟨139387348, 150994944⟩, 24, true⟩, ⟨⟨156811483, 169869312⟩, 21, true⟩, ⟨⟨836327899, 905969664⟩, 25, true⟩, ⟨⟨775252, 839808⟩, 7, true⟩]⟩
]

def leaves6 : List Leaf := [
  ⟨61, 64, 15, [⟨⟨27020116, 28311552⟩, 20, false⟩, ⟨⟨2251675, 2359296⟩, 18, true⟩]⟩,
  ⟨62, 64, 15, [⟨⟨41194324, 42467328⟩, 19, false⟩, ⟨⟨123582898, 127401984⟩, 19, false⟩, ⟨⟨6865714, 7077888⟩, 18, true⟩, ⟨⟨271540, 279936⟩, 7, false⟩, ⟨⟨82387252, 84934656⟩, 20, true⟩]⟩,
  ⟨48, 128, 16, [⟨⟨5842, 15552⟩, 6, true⟩, ⟨⟨443188, 1179648⟩, 17, false⟩, ⟨⟨287186068, 764411904⟩, 20, true⟩, ⟨⟨85091860, 226492416⟩, 23, false⟩, ⟨⟨56727892, 150994944⟩, 24, true⟩, ⟨⟨1772434, 4718592⟩, 19, false⟩, ⟨⟨63807634, 169869312⟩, 21, true⟩, ⟨⟨14179474, 37748736⟩, 22, true⟩]⟩,
  ⟨80, 128, 16, [⟨⟨1476091, 2359296⟩, 18, false⟩, ⟨⟨59781691, 95551488⟩, 17, false⟩, ⟨⟨13284820, 21233664⟩, 18, true⟩, ⟨⟨47235835, 75497472⟩, 23, false⟩, ⟨⟨8406964, 13436928⟩, 11, true⟩, ⟨⟨53140402, 84934656⟩, 20, true⟩, ⟨⟨29891602, 47775744⟩, 16, false⟩, ⟨⟨566833339, 905969664⟩, 25, false⟩, ⟨⟨755777908, 1207959552⟩, 27, true⟩, ⟨⟨755779636, 1207959552⟩, 27, true⟩, ⟨⟨2952082, 4718592⟩, 19, false⟩, ⟨⟨106274962, 169869312⟩, 21, true⟩, ⟨⟨23616658, 37748736⟩, 22, true⟩]⟩,
  ⟨112, 128, 16, [⟨⟨24790834, 28311552⟩, 20, false⟩, ⟨⟨198326674, 226492416⟩, 23, true⟩, ⟨⟨148745044, 169869312⟩, 21, true⟩, ⟨⟨516475, 589824⟩, 16, false⟩, ⟨⟨125503444, 143327232⟩, 16, false⟩, ⟨⟨594979282, 679477248⟩, 23, true⟩, ⟨⟨264435220, 301989888⟩, 25, true⟩, ⟨⟨4648276, 5308416⟩, 16, true⟩, ⟨⟨1549396, 1769472⟩, 16, false⟩, ⟨⟨892452052, 1019215872⟩, 22, false⟩, ⟨⟨41833684, 47775744⟩, 16, true⟩, ⟨⟨892454194, 1019215872⟩, 22, false⟩, ⟨⟨18592795, 21233664⟩, 18, true⟩, ⟨⟨223113556, 254803968⟩, 20, true⟩, ⟨⟨4131730, 4718592⟩, 19, false⟩, ⟨⟨148742290, 169869312⟩, 21, true⟩, ⟨⟨33053842, 37748736⟩, 22, true⟩]⟩,
  ⟨16, 256, 17, [⟨⟨96050260, 1528823808⟩, 21, false⟩, ⟨⟨8004187, 127401984⟩, 19, true⟩, ⟨⟨2849140, 45349632⟩, 8, false⟩, ⟨⟨37945684, 603979776⟩, 26, true⟩, ⟨⟨1778356, 28311552⟩, 20, false⟩, ⟨⟨4742290, 75497472⟩, 23, true⟩]⟩,
  ⟨144, 256, 17, [⟨⟨42491314, 75497472⟩, 23, false⟩, ⟨⟨31868308, 56623104⟩, 21, false⟩, ⟨⟨339928498, 603979776⟩, 26, false⟩, ⟨⟨68062420, 120932352⟩, 11, false⟩, ⟨⟨254946196, 452984832⟩, 24, true⟩]⟩
]

def leaves : List Leaf := leaves1 ++ leaves2 ++ leaves3 ++ leaves4 ++ leaves5 ++ leaves6

def common : ℕ := 256

def covers (t : ℕ) : Bool :=
  leaves.any (fun l => decide (t % l.period = l.seed))

private theorem checkLeaves1 :
    leaves1.all (fun l => decide (Leaf.Valid4 l ∧ l.seed < l.period ∧ l.period ∣ common)) = true := by
  decide +kernel

private theorem checkLeaves2 :
    leaves2.all (fun l => decide (Leaf.Valid4 l ∧ l.seed < l.period ∧ l.period ∣ common)) = true := by
  decide +kernel

private theorem checkLeaves3 :
    leaves3.all (fun l => decide (Leaf.Valid4 l ∧ l.seed < l.period ∧ l.period ∣ common)) = true := by
  decide +kernel

private theorem checkLeaves4 :
    leaves4.all (fun l => decide (Leaf.Valid4 l ∧ l.seed < l.period ∧ l.period ∣ common)) = true := by
  decide +kernel

private theorem checkLeaves5 :
    leaves5.all (fun l => decide (Leaf.Valid4 l ∧ l.seed < l.period ∧ l.period ∣ common)) = true := by
  decide +kernel

private theorem checkLeaves6 :
    leaves6.all (fun l => decide (Leaf.Valid4 l ∧ l.seed < l.period ∧ l.period ∣ common)) = true := by
  decide +kernel

theorem leaf_valid {l : Leaf} (mem : l ∈ leaves) :
    Leaf.Valid4 l ∧ l.seed < l.period ∧ l.period ∣ common := by
  unfold leaves at mem
  simp only [List.mem_append] at mem
  rcases mem with (((((h | h) | h) | h) | h) | h)
  · exact of_decide_eq_true (List.all_eq_true.mp checkLeaves1 _ h)
  · exact of_decide_eq_true (List.all_eq_true.mp checkLeaves2 _ h)
  · exact of_decide_eq_true (List.all_eq_true.mp checkLeaves3 _ h)
  · exact of_decide_eq_true (List.all_eq_true.mp checkLeaves4 _ h)
  · exact of_decide_eq_true (List.all_eq_true.mp checkLeaves5 _ h)
  · exact of_decide_eq_true (List.all_eq_true.mp checkLeaves6 _ h)

private theorem checkMod256 : ∀ r : Fin 256, covers r.val = true := by
  decide +kernel

private theorem covers_mod (t : ℕ) : covers (t % common) = covers t := by
  apply Bool.eq_iff_iff.mpr
  simp only [covers, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨l, mem, h⟩
    refine ⟨l, mem, ?_⟩
    rwa [Nat.mod_mod_of_dvd t (leaf_valid mem).2.2] at h
  · rintro ⟨l, mem, h⟩
    refine ⟨l, mem, ?_⟩
    rwa [Nat.mod_mod_of_dvd t (leaf_valid mem).2.2]

/-- Every cofactor `t` of row 314 own height 4 lies in some leaf's class. -/
theorem covers_all (t : ℕ) : covers t = true := by
  rw [← covers_mod t]
  exact checkMod256 ⟨t % 256, Nat.mod_lt _ (by decide)⟩

#print axioms safe_at4
#print axioms Leaf.sound4
#print axioms leaf_valid
#print axioms covers_all
end CollatzConjecture.ThreeRow314OwnHeightFourCertificates

namespace CollatzConjecture.ThreeRow314OwnHeightFourRank
open TriplingNineStackedThree
open ThreeHeightFourNineRank (Nine)
open ThreeCompanionSevenRank (Cheap7 K)
open ThreeHeightSixGateCertificates (Height6 value)
open ThreeRow224HeightSixCertificates (H224six covered)
open ThreeRow314OwnHeightFiveCertificates (H314own5)
open ThreeRow314OwnHeightFourCertificates (H314own4 leaves covers covers_all leaf_valid)
open private full prior_below cheap7_imp_cheap w_cheap7_le
  from Collatz.Community.Ledger.ThreeCompanionSevenRank
open private earlier_floor from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private cap_bound5 off_price5 h224_ge_comp from Collatz.Community.Ledger.ThreeRow314OwnHeightFiveRank
open private full_mark full_nine full314_of_ns nine_full_mark nine_full314 nine_prior_below
  from Collatz.Community.Ledger.ThreeAllRowsDropRank
open private all_prior_below nc_mark nc_nine nc_seed from Collatz.Community.Ledger.ThreeDeepDropRank
open private nine_paid from Collatz.Community.Ledger.ThreeHeightFourNineRank
open private scale314 original_below selected_paid from Collatz.Community.Ledger.ThreeHeightFourTransferRank
open private seed_paid from Collatz.Community.Ledger.ThreeSharedEndpointRank

set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

private instance height6Decidable5 (b : ℕ) : Decidable (Height6 b) := by
  unfold Height6
  infer_instance

private instance h224sixDecidable5 (b : ℕ) : Decidable (H224six b) := by
  unfold H224six
  infer_instance

private instance h314own5Decidable (b : ℕ) : Decidable (H314own5 b) := by
  unfold H314own5
  infer_instance

private instance h314own4Decidable (b : ℕ) : Decidable (H314own4 b) := by
  unfold H314own4
  infer_instance

/-- One-step K-lift of `ThreeRow314OwnHeightFiveRank.W` on `H314own4` (row 314 own height 4). -/
def W (b : ℕ) : ℕ :=
  if Cheap7 b ∧ ¬ Height6 b ∧ ¬ H224six b ∧ ¬ H314own5 b ∧ ¬ H314own4 b then
    ThreeRow314OwnHeightFiveRank.W b
  else K * ThreeRow314OwnHeightFiveRank.W b

private theorem raised {b : ℕ}
    (scope : ¬ Cheap7 b ∨ Height6 b ∨ H224six b ∨ H314own5 b ∨ H314own4 b) :
    W b = K * ThreeRow314OwnHeightFiveRank.W b := by
  apply ite_eq_right
  intro stay
  rcases scope with bad | yes | yes | yes | yes
  · exact bad stay.1
  · exact stay.2.1 yes
  · exact stay.2.2.1 yes
  · exact stay.2.2.2.1 yes
  · exact stay.2.2.2.2 yes

private theorem bound (b : ℕ) : W b ≤ K * ThreeRow314OwnHeightFiveRank.W b := by
  unfold W
  split
  · exact Nat.le_mul_of_pos_left _ (by decide)
  · exact le_rfl

theorem earlier_below {P : ℕ → Prop} {b : ℕ}
    (scope : ¬ Cheap7 b ∨ Height6 b ∨ H224six b ∨ H314own5 b ∨ H314own4 b)
    (below : TriplingAgreementBelowWith W P b) :
    TriplingAgreementBelowWith ThreeRow314OwnHeightFiveRank.W P b := by
  intro c pos unit lt
  apply below c pos unit
  rw [raised scope]
  exact (bound c).trans_lt (Nat.mul_lt_mul_of_pos_left lt (by decide : 0 < K))

/-- From `W` down to `ThreeCompanionSevenRank.W`, for a cofactor outside `Cheap7`. -/
private theorem outside_below {P : ℕ → Prop} {b : ℕ} (outside : ¬ Cheap7 b)
    (below : TriplingAgreementBelowWith W P b) :
    TriplingAgreementBelowWith ThreeCompanionSevenRank.W P b :=
  ThreeHeightSixRank.earlier_below (Or.inl outside)
    (ThreeRow224HeightSixRank.earlier_below (Or.inl outside)
      (ThreeRow314OwnHeightFiveRank.earlier_below (Or.inl outside)
        (earlier_below (Or.inl outside) below)))

private abbrev cap4 : ℕ :=
  K * (K * (K * (K * 221464253713733114084818657377881155357234379651943905422706614710235088513393768792064)))

private theorem cap_bound4 (b : ℕ) : W b ≤ cap4 * rank b := by
  exact (bound b).trans ((Nat.mul_le_mul_left K (cap_bound5 b)).trans_eq (Nat.mul_assoc ..).symm)

private theorem off_price4 (b : ℕ) (off : ¬ Bottom b) : W b = cap4 * rank b := by
  have no : ¬ Cheap7 b := by
    rintro (⟨row, _⟩ | ⟨row, _, _, _⟩ | ⟨row, _, _, _⟩)
    · exact off (Or.inl row)
    · exact off (Or.inr (Or.inl row))
    · exact off (Or.inr (Or.inr row))
  rw [raised (Or.inl no), off_price5 b off]
  exact (Nat.mul_assoc ..).symm

private theorem own5_ge_comp (b : ℕ) :
    ThreeCompanionSevenRank.W b ≤ ThreeRow314OwnHeightFiveRank.W b := by
  refine (h224_ge_comp b).trans ?_
  unfold ThreeRow314OwnHeightFiveRank.W
  split
  · exact le_rfl
  · exact Nat.le_mul_of_pos_left _ (by decide)

private theorem new_receipt {b c : ℕ} (hb : Bottom b) (pos : 0 < b) (height : H314own4 b)
    (cheap : Cheap7 c) (no6 : ¬ Height6 c) (no224 : ¬ H224six c) (no5 : ¬ H314own5 c)
    (no4 : ¬ H314own4 c) (size : c ≤ 2 ^ 34 * b) : W c < W b := by
  have fixed : W c = ThreeCompanionSevenRank.W c := by
    unfold W
    rw [ite_eq_left ⟨cheap, no6, no224, no5, no4⟩]
    unfold ThreeRow314OwnHeightFiveRank.W
    rw [ite_eq_left ⟨cheap, no6, no224, no5⟩]
    unfold ThreeRow224HeightSixRank.W
    rw [ite_eq_left ⟨cheap, no6, no224⟩]
    unfold ThreeHeightSixRank.W
    exact ite_eq_left ⟨cheap, no6⟩
  have big : 81 * K * b ≤ W b := by
    rw [raised (Or.inr (Or.inr (Or.inr (Or.inr height)))),
      show 81 * K * b = K * (81 * b) by ring]
    exact Nat.mul_le_mul_left _ ((earlier_floor b hb).trans (own5_ge_comp b))
  have factor : (2102928824402888884224 : ℕ) * 2 ^ 34 < 81 * K := by decide +kernel
  calc
    W c = ThreeCompanionSevenRank.W c := fixed
    _ ≤ 2102928824402888884224 * c := w_cheap7_le c cheap
    _ ≤ 2102928824402888884224 * (2 ^ 34 * b) := Nat.mul_le_mul_left _ size
    _ = (2102928824402888884224 * 2 ^ 34) * b := (Nat.mul_assoc ..).symm
    _ < 81 * K * b := Nat.mul_lt_mul_of_pos_right factor pos
    _ ≤ W b := big

/-- Every cofactor of row 314 own height 4 (`B = 370 + 4608 * t`) is paid at `W`. -/
theorem h314own4_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (below : TriplingAgreementBelowWith W P (370 + 4608 * t)) :
    P (370 + 4608 * t) ↔ P (9 * (370 + 4608 * t) - 1) := by
  obtain ⟨l, mem, hmod⟩ := List.any_eq_true.mp (covers_all t)
  have eqMod : t % l.period = l.seed := of_decide_eq_true hmod
  have tEq : t = l.seed + l.period * (t / l.period) := by
    have hdiv := Nat.mod_add_div t l.period
    rw [eqMod] at hdiv
    exact hdiv.symm
  have bEq : 370 + 4608 * t =
      value (ThreeRow314OwnHeightFourCertificates.Leaf.source4 l) (t / l.period) := by
    unfold value ThreeRow314OwnHeightFourCertificates.Leaf.source4; dsimp only
    conv_lhs => rw [tEq]
    ring
  have hH : H314own4 (370 + 4608 * t) := by
    have hquot : (370 + 4608 * t) / 288 = 1 + 16 * t := by omega
    refine ⟨by omega, ?_, ?_⟩
    · rw [hquot]
      refine ⟨13 + 162 * t, ?_⟩
      change 46 + 162 * (1 + 16 * t) = 16 * (13 + 162 * t)
      omega
    · rw [hquot]
      rintro ⟨u, hu⟩
      change 46 + 162 * (1 + 16 * t) = 32 * u at hu
      omega
  have hbot : Bottom (370 + 4608 * t) := Or.inr (Or.inr (by omega))
  rw [bEq] at below ⊢
  apply ThreeRow314OwnHeightFourCertificates.Leaf.sound4 inv (leaf_valid mem).1 (t / l.period)
  intro n cheap no224 no6 no5 no4 npos n9 nle
  apply below n npos n9
  rw [← bEq] at nle ⊢
  exact new_receipt hbot (by omega) hH cheap no6 no224 no5 no4 nle

/-- Global residue agreement at `W` reduces to three remaining callbacks: row 224 without exact
height 6 (all of it paid by `ThreeRow224HeightSixFullRank`), row 303 unchanged, and row 314 with
the own clause lowered from `2^5` to `2^4`. -/
theorem residue_agreement_iff_remaining {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → (P n ↔ P (9 * n - 1))) ↔
    ((∀ k : ℕ, ¬ 2 ^ 8 ∣ 56 + 72 * k →
        ¬ (2 ^ 6 ∣ 56 + 72 * k ∧ ¬ 2 ^ 7 ∣ 56 + 72 * k) →
        TriplingAgreementBelowWith W P (244 + 288 * k) →
        (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1))) ∧
     (∀ i : ℕ, ¬ 2 ^ 6 ∣ 272 + 432 * i → i % 576 ≠ 76 → ¬ Nine (91 + 144 * i) →
        TriplingAgreementBelowWith W P (91 + 144 * i) →
        (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1))) ∧
     (∀ h : ℕ, ¬ ((2 ^ 4 ∣ 46 + 162 * h) ∨ (2 ^ 7 ∣ 56 + 216 * h) ∨
          (∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4 ^ (g + 11) * w ∧ (3 ^ (g + 8) * w) % 32 = 19)) →
        TriplingAgreementBelowWith W P (82 + 288 * h) →
        (P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1)))) := by
  constructor
  · intro all
    exact ⟨fun k _ _ _ => all _ (by omega) (by omega),
      fun i _ _ _ _ => all _ (by omega) (by omega),
      fun h _ _ => all _ (by omega) (by omega)⟩
  rintro ⟨row224, row303, row314⟩ n positive unit
  apply agreement_of_rank_change inv (W := W) (M := cap4) (by decide +kernel)
    (fun c _ _ => cap_bound4 c) (fun b _ _ off => off_price4 b off) ?_ positive unit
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
        (prior_below (full _ outside) (outside_below outside below))
    · by_cases h6 : 2 ^ 6 ∣ 56 + 72 * k ∧ ¬ 2 ^ 7 ∣ 56 + 72 * k
      · obtain ⟨⟨u, hu⟩, h7⟩ := h6
        change 56 + 72 * k = 64 * u at hu
        have not128 : ¬ (56 + 72 * k) % 128 = 0 := fun z => h7 (Nat.dvd_of_mod_eq_zero z)
        obtain ⟨t, ht⟩ : ∃ t, k = 9 + 16 * t := ⟨k / 16, by omega⟩
        have hH : H224six (244 + 288 * k) := by
          have hquot : (244 + 288 * k) / 288 = k := by omega
          refine ⟨by omega, ?_, ?_⟩
          · rw [hquot]; exact ⟨u, hu⟩
          · rw [hquot]; exact h7
        have lower := ThreeRow314OwnHeightFiveRank.earlier_below (Or.inr (Or.inr (Or.inl hH)))
          (earlier_below (Or.inr (Or.inr (Or.inl hH))) below)
        have hb : 244 + 288 * k = 2836 + 4608 * t := by rw [ht]; ring
        rw [hb] at lower ⊢
        exact ThreeRow224HeightSixFullRank.h224six_all_paid inv t lower
      · exact row224 k high h6 below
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
        (prior_below (full _ outside) (outside_below outside below))
    · by_cases mid : 2 ^ 6 ∣ 272 + 432 * i
      · have shape : 3 * (91 + 144 * i) - 1 = 272 + 432 * i := by omega
        have h6 : Height6 (91 + 144 * i) := ⟨by omega, by rwa [shape], by rwa [shape]⟩
        exact ThreeHeightSixRank.height6_paid inv h6
          (ThreeRow224HeightSixRank.earlier_below (Or.inr (Or.inl h6))
            (ThreeRow314OwnHeightFiveRank.earlier_below (Or.inr (Or.inl h6))
              (earlier_below (Or.inr (Or.inl h6)) below)))
      · by_cases mark : i % 576 = 76
        · have outside := fun hc => nc_mark i mark (cheap7_imp_cheap _ hc)
          have bd := prior_below (full _ outside) (outside_below outside below)
          have ba := ThreeDeepShiftRank.prior_below (ThreeDeepShiftRank.full _ (nc_mark i mark)) bd
          have b9 := all_prior_below (full_mark i mark) ba
          have bt := nine_prior_below (nine_full_mark i mark) b9
          obtain ⟨u, hu⟩ : ∃ u, i = 76 + 576 * u := ⟨i / 576, by omega⟩
          have hb : 91 + 144 * i = 11035 + 82944 * u := by omega
          rw [hb] at bt ⊢
          exact selected_paid inv u bt
        · by_cases nine : Nine (91 + 144 * i)
          · have outside := fun hc => nc_nine i nine (cheap7_imp_cheap _ hc)
            have bd := prior_below (full _ outside) (outside_below outside below)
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
        (prior_below (full _ outside) (outside_below outside below))
    · have not64 : ¬ (46 + 162 * h) % 64 = 0 := fun z => own (Nat.dvd_of_mod_eq_zero z)
      by_cases own5 : 2 ^ 5 ∣ 46 + 162 * h
      · obtain ⟨u, hu⟩ := own5
        have hmod : h % 32 = 9 := by
          change 46 + 162 * h = 32 * u at hu
          omega
        obtain ⟨t, ht⟩ : ∃ t, h = 9 + 32 * t := ⟨h / 32, by omega⟩
        have hb : 82 + 288 * h = 2674 + 9216 * t := by rw [ht]; ring
        have hH : H314own5 (2674 + 9216 * t) := by
          have hquot : (2674 + 9216 * t) / 288 = 9 + 32 * t := by omega
          refine ⟨by omega, ?_, ?_⟩
          · rw [hquot]
            refine ⟨47 + 162 * t, ?_⟩
            change 46 + 162 * (9 + 32 * t) = 32 * (47 + 162 * t)
            omega
          · rw [hquot]
            rintro ⟨v, hv⟩
            change 46 + 162 * (9 + 32 * t) = 64 * v at hv
            omega
        rw [hb] at below ⊢
        exact ThreeRow314OwnHeightFiveRank.h314own5_paid inv t
          (earlier_below (Or.inr (Or.inr (Or.inr (Or.inl hH)))) below)
      · by_cases own4 : 2 ^ 4 ∣ 46 + 162 * h
        · obtain ⟨u, hu⟩ := own4
          have not32 : ¬ (46 + 162 * h) % 32 = 0 := fun z => own5 (Nat.dvd_of_mod_eq_zero z)
          have hmod : h % 16 = 1 := by
            change 46 + 162 * h = 16 * u at hu
            omega
          obtain ⟨t, ht⟩ : ∃ t, h = 1 + 16 * t := ⟨h / 16, by omega⟩
          have hb : 82 + 288 * h = 370 + 4608 * t := by rw [ht]; ring
          rw [hb] at below ⊢
          exact h314own4_paid inv t below
        · by_cases comp : 2 ^ 7 ∣ 56 + 216 * h
          · have outside : ¬ Cheap7 (82 + 288 * h) := by
              rintro (⟨bad, _⟩ | ⟨bad, _, _, _⟩ | ⟨_, _, lo, _⟩)
              · omega
              · omega
              · exact lo (by rwa [cursor])
            obtain ⟨m, e⟩ := comp
            exact ThreeCompanionSevenRank.companion_from7 inv h 7 m le_rfl e
              (outside_below outside below)
          · by_cases seed : ∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4 ^ (g + 11) * w ∧
                (3 ^ (g + 8) * w) % 32 = 19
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
              have bd := prior_below (full _ outside) (outside_below outside below)
              have ba := ThreeDeepShiftRank.prior_below (ThreeDeepShiftRank.full _ (nc_seed h g w e)) bd
              have b9 := all_prior_below (full314_of_ns h notSeed) ba
              have bt := nine_prior_below (nine_full314 h notSeed) b9
              have bs := original_below (scale314 h) bt
              exact seed_paid inv h g w e phase bs
            · exact row314 h (fun bad => bad.elim own4 (fun rest => rest.elim comp seed)) below

#print axioms earlier_below
#print axioms h314own4_paid
#print axioms residue_agreement_iff_remaining
end CollatzConjecture.ThreeRow314OwnHeightFourRank
