import Collatz.Community.Ledger.HeightTwoChainBook
import Collatz.Community.Ledger.HeightTwoWideBook

namespace CollatzConjecture.HeightTwoPureCounts

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private abbrev Strip := ℕ × ℕ

private def accepts (strips : List Strip) (q : ℕ) : Bool :=
  strips.any fun s => decide (q % s.2 = s.1)

private def compatible (r m : ℕ) (s : Strip) : Bool :=
  decide (r % m.gcd s.2 = s.1 % m.gcd s.2)

private theorem restrict {strips : List Strip} {r m q : ℕ} (phase : q % m = r) :
    accepts (strips.filter (compatible r m)) q = accepts strips q := by
  apply Bool.eq_iff_iff.mpr
  simp only [accepts, List.any_eq_true, List.mem_filter]
  constructor
  · rintro ⟨s, ⟨mem, _⟩, hit⟩
    exact ⟨s, mem, hit⟩
  · rintro ⟨s, mem, hit⟩
    have left := Nat.mod_mod_of_dvd q (Nat.gcd_dvd_left m s.2)
    have right := Nat.mod_mod_of_dvd q (Nat.gcd_dvd_right m s.2)
    rw [phase] at left
    rw [of_decide_eq_true hit] at right
    exact ⟨s, ⟨mem, decide_eq_true (left.trans right.symm)⟩, hit⟩

def countOn (guard : ℕ → Bool) (r m : ℕ) : ℕ :=
  ((List.range (HeightTwoWideBook.common / m)).filter (fun j => guard (r+m*j))).length

/-- Indexing a residue progression through exactly one full common block. -/
theorem block_class {r m q : ℕ} (hr : r < m) (hd : m ∣ HeightTwoWideBook.common) :
    q < HeightTwoWideBook.common ∧ q % m = r ↔
      ∃ j < HeightTwoWideBook.common / m, q = r + m*j := by
  have pm : 0 < m := by omega
  have blocks := Nat.mul_div_cancel_left' hd
  have split := Nat.mod_add_div q m
  constructor
  · rintro ⟨bound, phase⟩
    refine ⟨q / m, (Nat.div_lt_iff_lt_mul pm).mpr ?_, by simpa only [phase] using split.symm⟩
    rw [Nat.mul_comm, blocks]
    exact bound
  · rintro ⟨j, bound, rfl⟩
    refine ⟨?_, by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]⟩
    have next := Nat.mul_le_mul_left m (Nat.succ_le_of_lt bound)
    rw [Nat.mul_succ, blocks] at next
    omega

private def countRestricted (strips : List Strip) (r m : ℕ) : ℕ :=
  countOn (accepts (strips.filter (compatible r m))) r m

private theorem count_eq {strips : List Strip} {r m : ℕ} (hr : r < m) :
    countOn (accepts strips) r m = countRestricted strips r m := by
  unfold countRestricted countOn
  congr 1
  apply List.filter_congr
  intro j _
  exact (restrict (by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr])).symm

private def large : List Strip := HeightTwoLargeBook.book.map fun s => (s.phase,s.modulus)

private def chain : List Strip := HeightTwoChainBook.book.map fun l => (l.seed,l.period)

private def wide : List Strip := HeightTwoWideBook.book.map fun l => (l.seed,l.period)

private def small : List Strip := [(103,128)]

def before (q : ℕ) : Bool :=
  HeightTwoLargeBook.accepted q || HeightTwoChainBook.accepts q

def after (q : ℕ) : Bool := before q || HeightTwoWideBook.accepts q

def beforeSmall (q : ℕ) : Bool := before q || decide (q % 128 = 103)

def afterSmall (q : ℕ) : Bool := after q || decide (q % 128 = 103)

private theorem before_eq : before = accepts (large ++ chain) := by
  funext q
  simp [before, large, chain, accepts, HeightTwoLargeBook.accepted, HeightTwoChainBook.accepts,
    Function.comp_def]

private theorem after_eq : after = accepts ((large ++ chain) ++ wide) := by
  funext q
  simp [after, before_eq, wide, accepts, HeightTwoWideBook.accepts, Function.comp_def, Bool.or_assoc]

private theorem beforeSmall_eq : beforeSmall = accepts ((large ++ chain) ++ small) := by
  funext q
  simp [beforeSmall, before_eq, small, accepts, Bool.or_assoc]

private theorem afterSmall_eq : afterSmall = accepts (((large ++ chain) ++ wide) ++ small) := by
  funext q
  simp [afterSmall, after_eq, small, accepts, Bool.or_assoc]

/-- The four disjoint fully closed pure ternary progressions, and the still-open
625 progression. -/
def populations : List (ℕ × ℕ) := [(69,243), (417,2187), (975,2187), (1209,2187), (625,2187)]

theorem population_sizes :
    populations.map (fun c => HeightTwoWideBook.common / c.2) = [6912,768,768,768,768] := by
  decide +kernel

theorem closed_pairwise :
    (populations.take 4).Pairwise
      (fun a b => a.1 % a.2.gcd b.2 ≠ b.1 % a.2.gcd b.2) := by
  decide +kernel

/-- Exact old and new counts on the entire 69 mod 243 population. -/
theorem counts_69 :
    countOn before 69 243 = 1536 ∧ countOn beforeSmall 69 243 = 1578 ∧
    countOn after 69 243 = 6912 ∧ countOn afterSmall 69 243 = 6912 := by
  rw [before_eq, beforeSmall_eq, after_eq, afterSmall_eq]
  simp only [count_eq (by decide : 69 < 243)]
  unfold countRestricted
  have priorLarge : large.filter (compatible 69 243) = [(1284,2187), (2013,2187)] := by
    decide +kernel
  have priorChain : chain.filter (compatible 69 243) = [] := by
    decide +kernel
  have added : wide.filter (compatible 69 243) = [
    (96,128), (69,243), (50,256), (114,256), (199,256), (218,256),
    (244,256), (210,768), (4848,6912)
  ] := by
    decide +kernel
  simp only [List.filter_append, priorLarge, priorChain, added]
  decide +kernel

/-- Exact old and new counts on the entire 417 mod 2187 population. -/
theorem counts_417 :
    countOn before 417 2187 = 512 ∧ countOn beforeSmall 417 2187 = 514 ∧
    countOn after 417 2187 = 768 ∧ countOn afterSmall 417 2187 = 768 := by
  rw [before_eq, beforeSmall_eq, after_eq, afterSmall_eq]
  simp only [count_eq (by decide : 417 < 2187)]
  unfold countRestricted
  have priorLarge : large.filter (compatible 417 2187) = [] := by
    decide +kernel
  have priorChain : chain.filter (compatible 417 2187) = [(2604,13122), (4791,13122), (9165,13122), (11352,13122)] := by
    decide +kernel
  have added : wide.filter (compatible 417 2187) = [
    (96,128), (50,256), (114,256), (199,256), (218,256), (244,256),
    (3,288), (93,576), (183,576), (219,576), (210,768), (39,1152),
    (363,1152), (813,1152), (930,1152), (876,1728), (1884,2304), (228,6912),
    (417,13122), (6978,13122)
  ] := by
    decide +kernel
  simp only [List.filter_append, priorLarge, priorChain, added]
  decide +kernel

/-- Exact old and new counts on the entire 975 mod 2187 population. -/
theorem counts_975 :
    countOn before 975 2187 = 512 ∧ countOn beforeSmall 975 2187 = 512 ∧
    countOn after 975 2187 = 768 ∧ countOn afterSmall 975 2187 = 768 := by
  rw [before_eq, beforeSmall_eq, after_eq, afterSmall_eq]
  simp only [count_eq (by decide : 975 < 2187)]
  unfold countRestricted
  have priorLarge : large.filter (compatible 975 2187) = [] := by
    decide +kernel
  have priorChain : chain.filter (compatible 975 2187) = [(975,4374), (11910,13122)] := by
    decide +kernel
  have added : wide.filter (compatible 975 2187) = [
    (96,128), (50,256), (114,256), (199,256), (218,256), (244,256),
    (3,288), (381,432), (93,576), (183,576), (219,576), (210,768),
    (39,1152), (363,1152), (813,1152), (930,1152), (1884,2304), (1596,3456),
    (1785,3456), (3324,3456), (4755,6912), (3162,13122), (7536,13122)
  ] := by
    decide +kernel
  simp only [List.filter_append, priorLarge, priorChain, added]
  decide +kernel

/-- Exact old and new counts on the entire 1209 mod 2187 population. -/
theorem counts_1209 :
    countOn before 1209 2187 = 640 ∧ countOn beforeSmall 1209 2187 = 642 ∧
    countOn after 1209 2187 = 768 ∧ countOn afterSmall 1209 2187 = 768 := by
  rw [before_eq, beforeSmall_eq, after_eq, afterSmall_eq]
  simp only [count_eq (by decide : 1209 < 2187)]
  unfold countRestricted
  have priorLarge : large.filter (compatible 1209 2187) = [] := by
    decide +kernel
  have priorChain : chain.filter (compatible 1209 2187) = [(3396,4374), (5583,13122), (9957,13122)] := by
    decide +kernel
  have added : wide.filter (compatible 1209 2187) = [
    (96,128), (50,256), (114,256), (199,256), (218,256), (244,256),
    (3,288), (93,576), (183,576), (219,576), (210,768), (372,864),
    (39,1152), (363,1152), (813,1152), (930,1152), (804,1296), (912,1728),
    (1587,1728), (1884,2304), (156,2592), (1128,2592), (2424,2592), (588,3456),
    (1722,3456), (2586,3456), (1344,6912), (6312,6912), (1209,13122)
  ] := by
    decide +kernel
  simp only [List.filter_append, priorLarge, priorChain, added]
  decide +kernel

/-- Exact old and new counts on the entire 625 mod 2187 population. -/
theorem counts_625 :
    countOn before 625 2187 = 384 ∧ countOn beforeSmall 625 2187 = 390 ∧
    countOn after 625 2187 = 675 ∧ countOn afterSmall 625 2187 = 681 := by
  rw [before_eq, beforeSmall_eq, after_eq, afterSmall_eq]
  simp only [count_eq (by decide : 625 < 2187)]
  unfold countRestricted
  have priorLarge : large.filter (compatible 625 2187) = [] := by
    decide +kernel
  have priorChain : chain.filter (compatible 625 2187) = [(2812,4374)] := by
    decide +kernel
  have added : wide.filter (compatible 625 2187) = [
    (96,128), (50,256), (114,256), (199,256), (218,256), (244,256),
    (301,324), (28,384), (76,384), (91,384), (58,648), (139,648),
    (130,768), (322,768), (496,768), (706,864), (436,1728), (220,3456),
    (1084,6912), (5296,6912)
  ] := by
    decide +kernel
  simp only [List.filter_append, priorLarge, priorChain, added]
  decide +kernel

#print axioms counts_625
end CollatzConjecture.HeightTwoPureCounts
