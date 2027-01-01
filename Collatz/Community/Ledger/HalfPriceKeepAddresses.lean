/-!
Four literal Keep addresses on the half-price owner: arithmetic core
(part `lean-491b0b127aa2`, triage classification `n-0b16f3c3b0`,
findings `n-1ddc221a2e`, kelvinleung).

Plain version: for `b(t) = 256978 + 497664*t` and owner
`O(t) = 1156402 + 2239488*t` (so `2*O = 9*b + 2`), kelvinleung's
279-row literal catalogue projection leaves only four possible
parameter classes for an old Keep address whose upper arm `9*b-1`
has no positive ordinary representative `<= 2*b`.  This standalone
file (no imports) kernel-checks the 275 supplied rows: on each row
class `t = r + period*s`, the supplied clock (at most 31) on `9*b-1`,
with the optional inverse step `y = (2*x-1)/3`, produces an affine
representative `0 < y <= 2*b` uniformly in `s`.  Hence, given the
explicit incidence hypothesis that a Keep address lies in one of the
279 rows or in one of the four remaining classes, and given that
every positive ordinary representative of `9*b-1` exceeds `2*b`,
`t` lies in one of

  `570 mod 8192`, `62304 mod 65536`, `392012 mod 524288`,
  `17445388 mod 33554432`

(total `4673/33554432` of the `t` parameter, cross-multiplied).
It also proves the raw upper contact
`T^11 (9*b-1) = T^10 (9*O-1)` and `T^9 O < b` uniformly in `t`.

Explicit remaining inputs, not proved here: the incidence of an
actual `Row314TwoFamilyIndependentPointed.Keep O` address in the
279-row literal catalogue (Foot/Interior/raw-Called, with raw Called
dropping Foot and positive-only Called/Virtual distinguished from
modular Foot/Interior), the singleton DAG reduction and selector
phase, and the original-rank integration.  Those enter only through
the explicit hypotheses of `four_congruences`.  This file alone
discharges neither callback and does not prove Collatz.
-/

set_option maxRecDepth 16384

namespace HalfPriceKeepAddresses

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Iterated shortcut step. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iter k (T n)

/-- The half-price buyer parameter family. -/
def b (t : Nat) : Nat := 256978 + 497664 * t

/-- The selected owner. -/
def O (t : Nat) : Nat := 1156402 + 2239488 * t

theorem two_O (t : Nat) : 2 * O t = 9 * b t + 2 := by
  unfold O b; omega

/-- One affine simulation step on `(intercept, slope)`. -/
def stepAff (p : Nat × Nat) : Nat × Nat :=
  if p.1 % 2 = 0 then (p.1 / 2, p.2 / 2)
  else ((3 * p.1 + 1) / 2, 3 * p.2 / 2)

/-- Simulate `k` affine steps. -/
def sim : Nat → Nat × Nat → Nat × Nat
  | 0, p => p
  | k + 1, p => sim k (stepAff p)

/-- Slope stays even at every simulated step, so parity is constant
in the refinement parameter. -/
def affineOk : Nat → Nat × Nat → Bool
  | 0, _ => true
  | k + 1, p => (p.2 % 2 == 0) && affineOk k (stepAff p)

theorem iter_affine (k A B s : Nat) (h : affineOk k (A, B) = true) :
    iter k (A + B * s) = (sim k (A, B)).1 + (sim k (A, B)).2 * s := by
  induction k generalizing A B with
  | zero => rfl
  | succ k ih =>
      simp only [affineOk, Bool.and_eq_true, beq_iff_eq] at h
      have hB : B % 2 = 0 := h.1
      have hstep : T (A + B * s) =
          (stepAff (A, B)).1 + (stepAff (A, B)).2 * s := by
        unfold T stepAff
        by_cases hA : A % 2 = 0
        · have hBs : (B * s) % 2 = 0 := by rw [Nat.mul_mod, hB]; simp
          have hpar : (A + B * s) % 2 = 0 := by omega
          rw [ite_eq_left hpar, ite_eq_left hA]
          obtain ⟨B', rfl⟩ : ∃ B', B = 2 * B' := ⟨B / 2, by omega⟩
          obtain ⟨A', rfl⟩ : ∃ A', A = 2 * A' := ⟨A / 2, by omega⟩
          simp only []
          rw [show 2 * A' + 2 * B' * s = 2 * (A' + B' * s) from by rw [Nat.mul_assoc]; omega,
            Nat.mul_div_cancel_left _ (by decide : 0 < 2),
            Nat.mul_div_cancel_left _ (by decide : 0 < 2),
            Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
        · have hBs : (B * s) % 2 = 0 := by rw [Nat.mul_mod, hB]; simp
          have hpar : ¬ (A + B * s) % 2 = 0 := by omega
          rw [ite_eq_right hpar, ite_eq_right hA]
          obtain ⟨B', rfl⟩ : ∃ B', B = 2 * B' := ⟨B / 2, by omega⟩
          obtain ⟨A', rfl⟩ : ∃ A', A = 2 * A' + 1 := ⟨A / 2, by omega⟩
          simp only []
          rw [show 3 * (2 * A' + 1 + 2 * B' * s) + 1 =
              2 * (3 * A' + 2 + 3 * B' * s) from by
                rw [Nat.mul_assoc 2 B' s, Nat.mul_assoc 3 B' s]; omega,
            show 3 * (2 * A' + 1) + 1 = 2 * (3 * A' + 2) from by omega,
            show 3 * (2 * B') = 2 * (3 * B') from by omega,
            Nat.mul_div_cancel_left _ (by decide : 0 < 2),
            Nat.mul_div_cancel_left _ (by decide : 0 < 2),
            Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      show iter k (T (A + B * s)) = _
      rw [hstep]
      exact ih _ _ h.2

/-- A positive ordinary representative of the upper arm `9*b-1`:
either a forward iterate, or one inverse step `(2*x-1)/3` from a
forward iterate (written `3*y + 1 = 2*x`). -/
def Rep (t y : Nat) : Prop :=
  (∃ k, y = iter k (9 * b t - 1)) ∨
  (∃ k x, x = iter k (9 * b t - 1) ∧ 3 * y + 1 = 2 * x)

/-- One supplied catalogue row: `t = r + period*s`, clock on `9*b-1`,
optional inverse step. -/
structure Row where
  r : Nat
  period : Nat
  clock : Nat
  inv : Bool
deriving DecidableEq

/-- Kernel-checkable row certificate: affine simulation is valid and
the resulting representative is positive and at most `2*b`,
uniformly in `s`. -/
def rowOk (row : Row) : Bool :=
  let A0 := 9 * (256978 + 497664 * row.r) - 1
  let B0 := 9 * 497664 * row.period
  let fin := sim row.clock (A0, B0)
  let C := 2 * (256978 + 497664 * row.r)
  let D := 2 * 497664 * row.period
  affineOk row.clock (A0, B0) &&
  (if row.inv then
     ((2 * fin.1 - 1) % 3 == 0) && ((2 * fin.2) % 3 == 0) &&
     (0 < (2 * fin.1 - 1) / 3) && ((2 * fin.1 - 1) / 3 ≤ C) &&
     ((2 * fin.2) / 3 ≤ D)
   else
     (0 < fin.1) && (fin.1 ≤ C) && (fin.2 ≤ D))

/-- The 275 supplied non-null rows of `n-1ddc221a2e`
(`r, period, clock, inverse`). -/
def rows : List Row :=
  [
⟨2168471, 4194304, 12, false⟩,
  ⟨586607, 2097152, 12, false⟩,
  ⟨25327019, 31850496, 12, false⟩,
  ⟨469991, 524288, 12, false⟩,
  ⟨3437251, 4194304, 12, false⟩,
  ⟨300258, 524288, 15, false⟩,
  ⟨427598, 524288, 14, false⟩,
  ⟨3688507, 4194304, 12, false⟩,
  ⟨12385, 16384, 12, false⟩,
  ⟨205975, 1048576, 12, false⟩,
  ⟨30443, 32768, 12, false⟩,
  ⟨654379, 2097152, 12, false⟩,
  ⟨723034, 1048576, 20, false⟩,
  ⟨36645, 65536, 12, false⟩,
  ⟨103298, 524288, 15, false⟩,
  ⟨42613, 131072, 12, false⟩,
  ⟨60448, 1048576, 18, true⟩,
  ⟨110188, 524288, 21, true⟩,
  ⟨7923, 8192, 12, false⟩,
  ⟨57767, 131072, 12, false⟩,
  ⟨210491, 262144, 12, false⟩,
  ⟨619659, 1048576, 12, false⟩,
  ⟨311759, 4194304, 12, false⟩,
  ⟨278459, 524288, 12, false⟩,
  ⟨48581, 65536, 12, false⟩,
  ⟨112928, 1048576, 18, true⟩,
  ⟨1424568, 4194304, 15, false⟩,
  ⟨90732, 131072, 21, true⟩,
  ⟨1607822, 2097152, 14, false⟩,
  ⟨108379, 2097152, 12, false⟩,
  ⟨1866446, 2097152, 14, false⟩,
  ⟨138775, 262144, 12, false⟩,
  ⟨7618160, 8388608, 19, false⟩,
  ⟨3137, 8192, 12, false⟩,
  ⟨553807, 1048576, 12, false⟩,
  ⟨833397, 1048576, 12, false⟩,
  ⟨18891, 1048576, 12, false⟩,
  ⟨226027, 262144, 12, false⟩,
  ⟨172301, 262144, 12, false⟩,
  ⟨12539, 32768, 12, false⟩,
  ⟨24542, 65536, 14, false⟩,
  ⟨71200, 262144, 18, true⟩,
  ⟨979910, 1048576, 14, false⟩,
  ⟨28507, 65536, 12, false⟩,
  ⟨9476, 12288, 20, false⟩,
  ⟨30147, 65536, 12, false⟩,
  ⟨1853731, 2097152, 12, false⟩,
  ⟨170054, 524288, 14, false⟩,
  ⟨31145, 65536, 12, false⟩,
  ⟨24871, 524288, 12, false⟩,
  ⟨2063655, 2097152, 12, false⟩,
  ⟨75419, 262144, 12, false⟩,
  ⟨13273, 16384, 12, false⟩,
  ⟨1060446, 2097152, 14, false⟩,
  ⟨836379, 2097152, 12, false⟩,
  ⟨152993, 524288, 12, false⟩,
  ⟨630979, 1048576, 12, false⟩,
  ⟨398947, 2097152, 12, false⟩,
  ⟨1897704, 2097152, 15, false⟩,
  ⟨143984, 4194304, 19, false⟩,
  ⟨24843, 131072, 12, false⟩,
  ⟨1035, 16384, 12, false⟩,
  ⟨4165967, 4194304, 12, false⟩,
  ⟨121040, 131072, 17, false⟩,
  ⟨76700, 131072, 25, false⟩,
  ⟨31310, 1048576, 14, false⟩,
  ⟨1032757, 1048576, 12, false⟩,
  ⟨4069, 4096, 12, false⟩,
  ⟨281408, 524288, 23, false⟩,
  ⟨124475, 262144, 12, false⟩,
  ⟨215106, 262144, 15, false⟩,
  ⟨83883, 131072, 12, false⟩,
  ⟨6038, 16384, 14, false⟩,
  ⟨1325479, 2097152, 12, false⟩,
  ⟨188164, 1048576, 20, false⟩,
  ⟨60414, 262144, 14, false⟩,
  ⟨57729, 131072, 12, false⟩,
  ⟨78259, 1048576, 12, false⟩,
  ⟨657571, 2097152, 12, false⟩,
  ⟨15683, 32768, 12, false⟩,
  ⟨36009, 1048576, 12, false⟩,
  ⟨134734, 524288, 14, false⟩,
  ⟨50464, 131072, 18, true⟩,
  ⟨531024, 2097152, 17, false⟩,
  ⟨524424, 1048576, 15, false⟩,
  ⟨2005489, 2097152, 12, false⟩,
  ⟨355791, 524288, 12, false⟩,
  ⟨906444, 1048576, 31, false⟩,
  ⟨166987, 262144, 12, false⟩,
  ⟨1831, 4096, 12, false⟩,
  ⟨16571, 65536, 12, false⟩,
  ⟨13615, 16384, 12, false⟩,
  ⟨1046211, 1048576, 12, false⟩,
  ⟨225, 2048, 12, false⟩,
  ⟨3587, 131072, 12, false⟩,
  ⟨976443, 4194304, 12, false⟩,
  ⟨1213743, 2097152, 12, false⟩,
  ⟨189582, 262144, 14, false⟩,
  ⟨106940, 262144, 23, false⟩,
  ⟨236711, 262144, 12, false⟩,
  ⟨1743923, 2097152, 12, false⟩,
  ⟨1369, 2048, 12, false⟩,
  ⟨1044285, 2097152, 12, false⟩,
  ⟨1553889, 4194304, 12, false⟩,
  ⟨1150951, 2097152, 12, false⟩,
  ⟨899051, 4194304, 12, false⟩,
  ⟨149875, 262144, 12, false⟩,
  ⟨444447, 1048576, 12, false⟩,
  ⟨60491, 2097152, 12, false⟩,
  ⟨181414, 262144, 14, false⟩,
  ⟨101499, 131072, 12, false⟩,
  ⟨161001, 262144, 12, false⟩,
  ⟨368232, 1048576, 15, false⟩,
  ⟨710629, 2097152, 12, false⟩,
  ⟨389159, 4194304, 12, false⟩,
  ⟨32699, 524288, 12, false⟩,
  ⟨11071, 65536, 12, false⟩,
  ⟨761511, 4194304, 12, false⟩,
  ⟨141035, 1048576, 12, false⟩,
  ⟨51238, 65536, 14, false⟩,
  ⟨987792, 1048576, 17, false⟩,
  ⟨799727, 1048576, 12, false⟩,
  ⟨91742, 131072, 14, false⟩,
  ⟨9063, 131072, 12, false⟩,
  ⟨1550899, 4194304, 12, false⟩,
  ⟨982831, 4194304, 12, false⟩,
  ⟨9927677, 33554432, 12, false⟩,
  ⟨57652, 1048576, 16, true⟩,
  ⟨3322475, 4194304, 12, false⟩,
  ⟨97915, 131072, 12, false⟩,
  ⟨2408544, 4194304, 26, false⟩,
  ⟨28643, 262144, 12, false⟩,
  ⟨121663, 131072, 12, false⟩,
  ⟨7792, 16384, 19, false⟩,
  ⟨76139, 262144, 12, false⟩,
  ⟨410821, 2097152, 12, false⟩,
  ⟨10473, 32768, 12, false⟩,
  ⟨49572, 524288, 18, true⟩,
  ⟨3643, 32768, 12, false⟩,
  ⟨7568, 65536, 17, false⟩,
  ⟨434037, 524288, 12, false⟩,
  ⟨382085, 1048576, 12, false⟩,
  ⟨507275, 1048576, 12, false⟩,
  ⟨344469, 524288, 12, false⟩,
  ⟨1093675, 2097152, 12, false⟩,
  ⟨663, 16384, 12, false⟩,
  ⟨163993, 262144, 12, false⟩,
  ⟨337496, 1048576, 15, false⟩,
  ⟨100827, 131072, 12, false⟩,
  ⟨151272, 262144, 15, false⟩,
  ⟨680974, 1048576, 14, false⟩,
  ⟨48059, 524288, 12, false⟩,
  ⟨44973, 1048576, 12, false⟩,
  ⟨86643, 524288, 12, false⟩,
  ⟨358837, 1048576, 12, false⟩,
  ⟨1940294, 2097152, 14, false⟩,
  ⟨139601, 1048576, 12, false⟩,
  ⟨999317, 1048576, 12, false⟩,
  ⟨27162027, 31850496, 12, false⟩,
  ⟨304322, 2097152, 15, false⟩,
  ⟨1830914, 2097152, 15, false⟩,
  ⟨56507, 2097152, 12, false⟩,
  ⟨30671, 32768, 12, false⟩,
  ⟨62095, 65536, 12, false⟩,
  ⟨1787471, 2097152, 12, false⟩,
  ⟨88075, 131072, 12, false⟩,
  ⟨129345, 131072, 12, false⟩,
  ⟨665655, 1048576, 12, false⟩,
  ⟨2036851, 2097152, 12, false⟩,
  ⟨5238747, 33554432, 12, false⟩,
  ⟨896296, 4194304, 15, false⟩,
  ⟨2765591, 4194304, 12, false⟩,
  ⟨6537315, 8388608, 12, false⟩,
  ⟨9392571, 16777216, 12, false⟩,
  ⟨7642079, 8388608, 12, false⟩,
  ⟨46032, 65536, 17, false⟩,
  ⟨29280720, 33554432, 17, false⟩,
  ⟨32334430, 33554432, 14, false⟩,
  ⟨17857763, 33554432, 12, false⟩,
  ⟨16928283, 33554432, 12, false⟩,
  ⟨14769981, 16777216, 12, false⟩,
  ⟨1844629, 16777216, 12, false⟩,
  ⟨30474161, 33554432, 12, false⟩,
  ⟨15390507, 16777216, 12, false⟩,
  ⟨6730703, 16777216, 12, false⟩,
  ⟨591995, 1048576, 12, false⟩,
  ⟨4869125, 16777216, 12, false⟩,
  ⟨1447421, 4194304, 12, false⟩,
  ⟨972320, 8388608, 18, true⟩,
  ⟨15183665, 16777216, 12, false⟩,
  ⟨484455, 4194304, 12, false⟩,
  ⟨11642064, 16777216, 17, false⟩,
  ⟨1741208, 16777216, 15, false⟩,
  ⟨8091, 65536, 12, false⟩,
  ⟨466075, 4194304, 12, false⟩,
  ⟨57243, 65536, 12, false⟩,
  ⟨3611803, 4194304, 12, false⟩,
  ⟨24475, 65536, 12, false⟩,
  ⟨270250, 524288, 20, false⟩,
  ⟨21336790, 33554432, 14, false⟩,
  ⟨1484870, 16777216, 14, false⟩,
  ⟨4539747, 8388608, 12, false⟩,
  ⟨27902103, 33554432, 12, false⟩,
  ⟨360, 512, 15, false⟩,
  ⟨4047, 4096, 12, false⟩,
  ⟨19499, 65536, 12, false⟩,
  ⟨201411, 524288, 12, false⟩,
  ⟨3082023, 4194304, 12, false⟩,
  ⟨321319, 8388608, 12, false⟩,
  ⟨27821863, 33554432, 12, false⟩,
  ⟨15505191, 16777216, 12, false⟩,
  ⟨15501095, 268435456, 12, false⟩,
  ⟨31094735, 33554432, 12, false⟩,
  ⟨26122023, 134217728, 12, false⟩,
  ⟨10975015, 33554432, 12, false⟩,
  ⟨70436647, 134217728, 12, false⟩,
  ⟨9275175, 67108864, 12, false⟩,
  ⟨27395879, 134217728, 12, false⟩,
  ⟨118572839, 134217728, 12, false⟩,
  ⟨13727695, 67108864, 12, false⟩,
  ⟨109246415, 134217728, 12, false⟩,
  ⟨239499215, 268435456, 12, false⟩,
  ⟨8943567, 1073741824, 12, false⟩,
  ⟨923989967, 1073741824, 12, false⟩,
  ⟨224524239, 268435456, 12, false⟩,
  ⟨447903695, 1073741824, 12, false⟩,
  ⟨372144079, 536870912, 12, false⟩,
  ⟨1117551310, 2147483648, 14, false⟩,
  ⟨1868986319, 2147483648, 12, false⟩,
  ⟨11673111, 268435456, 12, false⟩,
  ⟨886863823, 1073741824, 12, false⟩,
  ⟨3820780238, 8589934592, 14, false⟩,
  ⟨349576727, 1073741824, 12, false⟩,
  ⟨16200268494, 17179869184, 14, false⟩,
  ⟨823270935, 2147483648, 12, false⟩,
  ⟨886549043, 4294967296, 12, false⟩,
  ⟨2187098830, 4294967296, 14, false⟩,
  ⟨145366551, 536870912, 12, false⟩,
  ⟨61198858958, 137438953472, 14, false⟩,
  ⟨4674690583, 8589934592, 12, false⟩,
  ⟨1599580723, 8589934592, 12, false⟩,
  ⟨3579190807, 8589934592, 12, false⟩,
  ⟨292691479, 8589934592, 12, false⟩,
  ⟨4500626967, 8589934592, 12, false⟩,
  ⟨781884467, 2147483648, 12, false⟩,
  ⟨15872433687, 17179869184, 12, false⟩,
  ⟨17005259315, 17179869184, 12, false⟩,
  ⟨13805005363, 34359738368, 12, false⟩,
  ⟨14184905422, 17179869184, 14, false⟩,
  ⟨571350551, 2147483648, 12, false⟩,
  ⟨12651887310, 68719476736, 14, false⟩,
  ⟨19052395214, 34359738368, 14, false⟩,
  ⟨3887889102, 68719476736, 14, false⟩,
  ⟨1179786775, 4294967296, 12, false⟩,
  ⟨102233832142, 137438953472, 14, false⟩,
  ⟨46315371214, 68719476736, 14, false⟩,
  ⟨11259378382, 68719476736, 14, false⟩,
  ⟨1008183859, 34359738368, 12, false⟩,
  ⟨11439417907, 137438953472, 12, false⟩,
  ⟨1616550963, 4294967296, 12, false⟩,
  ⟨61519407667, 68719476736, 12, false⟩,
  ⟨102137047603, 137438953472, 12, false⟩,
  ⟨5615819827, 8589934592, 12, false⟩,
  ⟨16535690291, 17179869184, 12, false⟩,
  ⟨5596752435, 137438953472, 12, false⟩,
  ⟨125507709491, 137438953472, 12, false⟩,
  ⟨162786683443, 274877906944, 12, false⟩,
  ⟨97890507827, 137438953472, 12, false⟩,
  ⟨16141425715, 68719476736, 12, false⟩,
  ⟨41365969971, 137438953472, 12, false⟩,
  ⟨24488090675, 34359738368, 12, false⟩,
  ⟨58059299891, 68719476736, 12, false⟩,
  ⟨31257697331, 68719476736, 12, false⟩,
  ⟨60980632627, 68719476736, 12, false⟩,
  ⟨14402886707, 17179869184, 12, false⟩
  ]

theorem rows_length : rows.length = 275 := by decide

theorem all_rows_ok : rows.all rowOk = true := by decide +kernel

theorem row_representative {row : Row} (hrow : row ∈ rows) (s : Nat) :
    ∃ y, 0 < y ∧ y ≤ 2 * b (row.r + row.period * s) ∧
      Rep (row.r + row.period * s) y := by
  have hok : rowOk row = true := by
    have h := all_rows_ok
    rw [List.all_eq_true] at h
    exact h row hrow
  unfold rowOk at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨haff, hbound⟩ := hok
  generalize hfin : sim row.clock
    (9 * (256978 + 497664 * row.r) - 1, 9 * 497664 * row.period) = fin
  rw [hfin] at hbound
  have hstart : 9 * b (row.r + row.period * s) - 1 =
      (9 * (256978 + 497664 * row.r) - 1) + (9 * 497664 * row.period) * s := by
    unfold b
    rw [show 9 * 497664 * row.period = 4478976 * row.period from rfl,
      Nat.mul_assoc]
    omega
  have hiter : iter row.clock (9 * b (row.r + row.period * s) - 1) =
      fin.1 + fin.2 * s := by
    rw [hstart, iter_affine row.clock _ _ s haff, hfin]
  by_cases hinv : row.inv = true
  · rw [ite_eq_left hinv] at hbound
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbound
    obtain ⟨⟨⟨⟨hm1, hm2⟩, hpos⟩, hle1⟩, hle2⟩ := hbound
    refine ⟨(2 * fin.1 - 1) / 3 + (2 * fin.2 / 3) * s, by omega, ?_, ?_⟩
    · unfold b
      have hle2' : (2 * fin.2) / 3 ≤ 2 * 497664 * row.period := hle2
      have hmul := Nat.mul_le_mul_right s hle2'
      have hper : (2 * 497664 * row.period) * s = 995328 * (row.period * s) := by
        rw [show 2 * 497664 * row.period = 995328 * row.period from rfl,
          Nat.mul_assoc]
      omega
    · apply Or.inr
      refine ⟨row.clock, fin.1 + fin.2 * s, hiter.symm, ?_⟩
      have hdiv : 3 * ((2 * fin.2) / 3) = 2 * fin.2 := by omega
      have h3 : 3 * (((2 * fin.2) / 3) * s) = 2 * (fin.2 * s) := by
        rw [← Nat.mul_assoc, hdiv, Nat.mul_assoc]
      omega
  · have hinv' : row.inv = false := by
      cases h : row.inv with
      | false => rfl
      | true => exact absurd h hinv
    rw [ite_eq_right (by simp [hinv'])] at hbound
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbound
    obtain ⟨⟨hpos, hle1⟩, hle2⟩ := hbound
    refine ⟨fin.1 + fin.2 * s, by omega, ?_, ?_⟩
    · unfold b
      have hle2' : fin.2 ≤ 2 * 497664 * row.period := hle2
      have hmul := Nat.mul_le_mul_right s hle2'
      have hper : (2 * 497664 * row.period) * s = 995328 * (row.period * s) := by
        rw [show 2 * 497664 * row.period = 995328 * row.period from rfl,
          Nat.mul_assoc]
      omega
    · apply Or.inl
      exact ⟨row.clock, hiter.symm⟩

/-- The four remaining parameter classes. -/
def FourClasses (t : Nat) : Prop :=
  t % 8192 = 570 ∨ t % 65536 = 62304 ∨
  t % 524288 = 392012 ∨ t % 33554432 = 17445388

/-- Total share of the four classes, cross-multiplied:
`4673 / 33554432` of the `t` parameter. -/
theorem four_density_numerator :
    33554432 / 8192 + 33554432 / 65536 + 33554432 / 524288 +
      33554432 / 33554432 = 4673 := by decide

/-- Consumer: given the explicit 279-row incidence hypothesis for a
Keep address and no positive ordinary representative of `9*b-1`
at most `2*b`, only the four classes remain.  The incidence
hypothesis is exactly where the literal catalogue, singleton DAG
reduction, selector phase and original-rank integration enter. -/
theorem four_congruences {Keep : Nat → Prop} {t : Nat}
    (hkeep : Keep t)
    (hrep : ∀ y, 0 < y → Rep t y → 2 * b t < y)
    (hinc : Keep t →
      (∃ row ∈ rows, ∃ s, t = row.r + row.period * s) ∨ FourClasses t) :
    FourClasses t := by
  rcases hinc hkeep with ⟨row, hrow, s, ht⟩ | hfour
  · obtain ⟨y, hypos, hyle, hyrep⟩ := row_representative hrow s
    rw [← ht] at hyle hyrep
    have := hrep y hypos hyrep
    omega
  · exact hfour

/-- Raw upper contact, uniformly in `t`. -/
theorem upper_contact (t : Nat) :
    iter 11 (9 * b t - 1) = iter 10 (9 * O t - 1) := by
  have h1 : iter 11 (9 * b t - 1) = 823259 + 1594323 * t := by
    have hstart : 9 * b t - 1 = (9 * 256978 - 1) + (9 * 497664) * t := by
      unfold b; omega
    rw [hstart, iter_affine 11 _ _ t (by decide)]
    have hsim : sim 11 (9 * 256978 - 1, 9 * 497664) = (823259, 1594323) := by
      decide
    rw [hsim]
  have h2 : iter 10 (9 * O t - 1) = 823259 + 1594323 * t := by
    have hstart : 9 * O t - 1 = (9 * 1156402 - 1) + (9 * 2239488) * t := by
      unfold O; omega
    rw [hstart, iter_affine 10 _ _ t (by decide)]
    have hsim : sim 10 (9 * 1156402 - 1, 9 * 2239488) = (823259, 1594323) := by
      decide
    rw [hsim]
  rw [h1, h2]

/-- The owner lower arm drops below the buyer in nine steps. -/
theorem owner_drops (t : Nat) : iter 9 (O t) < b t := by
  have h : iter 9 (O t) = 182947 + 354294 * t := by
    have hstart : O t = 1156402 + 2239488 * t := rfl
    rw [hstart, iter_affine 9 _ _ t (by decide)]
    have hsim : sim 9 (1156402, 2239488) = (182947, 354294) := by decide
    rw [hsim]
  rw [h]
  unfold b
  omega

#print axioms all_rows_ok
#print axioms four_congruences
#print axioms upper_contact
#print axioms owner_drops

end HalfPriceKeepAddresses
