import Mathlib
import Collatz.Community.Ledger.GuardedCounterEncoding
import Collatz.Community.Ledger.OneFamilyGivenParentGraph

/-! # A finite decision procedure for the given-parent graph (part lean-d862378f7c4a)

`OneFamilyGivenParentGraph.Path a J (lowerMark a) (upperMark a)` is encoded as reachability in a
guarded counter system (`GuardedCounterEncoding.Sys`) on the counter `m = U - counter`:

* controls: the finitely many graph states (`T^c(parent j)`, `T^c(upper j)` for affordable `j`
  and `4 ≤ c ≤ J`, `T^c y` for wallet values `y` and `c ≤ J`, the two marks), a wallet `wal`,
  and `start`, `fin`;
* a gate `(j,c)` is two guarded transitions (up and down) whose guard is the exact threshold of
  `scaledLE` (`thr_spec`); a paid edge is label → `wal` → label, with free ±1 loops at `wal`;
* `start → lowerMark` loads `U - 3`, `upperMark → fin` unloads `U - 7`.

`givenParent_search_iff : search (sys a J) start fin = true ↔ Path a J (lowerMark a) (upperMark a)`.
With `GuardedCounterEncoding.search_iff` (and @mali's `OneCounterHeightBound.reach_iff`) this is
a finite search, sound and complete, for the given-parent criterion at the capped clock `J`.
-/

namespace CollatzConjecture.GivenParentSearch
open Relation OneFamilyGivenParentGraph GuardedCounterEncoding

/-! ## The exact threshold of `scaledLE` -/

instance (m c : ℕ) (e : ℤ) : Decidable (scaledLE m c e) := by unfold scaledLE; infer_instance

theorem scaledLE_anti {m c : ℕ} {e e' : ℤ} (h : e' ≤ e) (hs : scaledLE m c e) :
    scaledLE m c e' := by
  unfold scaledLE at *
  have h1 : (3:ℕ)^e'.toNat ≤ 3^e.toNat := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : (3:ℕ)^(-e).toNat ≤ 3^(-e').toNat := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc m*3^e'.toNat ≤ m*3^e.toNat := Nat.mul_le_mul_left _ h1
    _ ≤ c*3^(-e).toNat := hs
    _ ≤ c*3^(-e').toNat := Nat.mul_le_mul_left _ h2

theorem scaledLE_low {m c : ℕ} (hc : 1 ≤ c) : scaledLE m c (-(m:ℤ)) := by
  unfold scaledLE
  have h1 : (-(m:ℤ)).toNat = 0 := by omega
  have h2 : (-(-(m:ℤ))).toNat = m := by omega
  rw [h1, h2, pow_zero, mul_one]
  have : m < 3^m := Nat.lt_pow_self (by norm_num)
  calc m ≤ 3^m := this.le
    _ = 1*3^m := (one_mul _).symm
    _ ≤ c*3^m := Nat.mul_le_mul_right _ hc

theorem not_scaledLE_high {m c : ℕ} (hm : 1 ≤ m) : ¬ scaledLE m c (c:ℤ) := by
  unfold scaledLE
  have h1 : ((c:ℤ)).toNat = c := by omega
  have h2 : (-(c:ℤ)).toNat = 0 := by omega
  rw [h1, h2, pow_zero, mul_one]
  have : c < 3^c := Nat.lt_pow_self (by norm_num)
  intro h
  have : 1*3^c ≤ m*3^c := Nat.mul_le_mul_right _ hm
  omega

/-- The first failing offset (or `m + c`). -/
def thrN (m c : ℕ) : ℕ :=
  Nat.find (⟨m+c, Or.inr rfl⟩ : ∃ k : ℕ, ¬ scaledLE m c (-(m:ℤ) + ((k:ℤ)+1)) ∨ k = m + c)

/-- The exact threshold: `scaledLE m c e ↔ e ≤ thr m c` (`thr_spec`). -/
def thr (m c : ℕ) : ℤ := -(m:ℤ) + thrN m c

theorem thr_spec {m c : ℕ} (hm : 1 ≤ m) (hc : 1 ≤ c) (e : ℤ) :
    scaledLE m c e ↔ e ≤ thr m c := by
  have ex : ∃ k : ℕ, ¬ scaledLE m c (-(m:ℤ) + ((k:ℤ)+1)) ∨ k = m + c := ⟨m+c, Or.inr rfl⟩
  have hspec := Nat.find_spec ex
  have hmin : ∀ k < thrN m c, scaledLE m c (-(m:ℤ) + ((k:ℤ)+1)) := by
    intro k hk
    have := Nat.find_min ex hk
    push_neg at this
    exact this.1
  have hfail : ¬ scaledLE m c (-(m:ℤ) + ((thrN m c : ℤ) + 1)) := by
    rcases hspec with h | h
    · exact h
    · intro hs
      have : thrN m c = m + c := h
      exact not_scaledLE_high hm (scaledLE_anti (by omega) hs)
  unfold thr
  constructor
  · intro hs
    by_contra hlt
    push_neg at hlt
    exact hfail (scaledLE_anti (by omega) hs)
  · intro hle
    by_cases hlow : e ≤ -(m:ℤ)
    · exact scaledLE_anti hlow (scaledLE_low hc)
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, e = -(m:ℤ) + ((k:ℤ)+1) := ⟨(e + m - 1).toNat, by omega⟩
      subst hk
      exact hmin k (by omega)

theorem gate_fits_iff (c j : ℕ) (e : ℤ) :
    scaledLE (2^c) 144 (e - oddCount c (parent j)) ↔
      e ≤ thr (2^c) 144 + oddCount c (parent j) := by
  rw [thr_spec (Nat.one_le_two_pow) (by norm_num)]
  omega

theorem label_fits_iff (c y : ℕ) (e : ℤ) :
    scaledLE (196609 * 2^c) 144 (e - oddCount c y) ↔
      e ≤ thr (196609 * 2^c) 144 + oddCount c y := by
  rw [thr_spec (by have := Nat.one_le_two_pow (n := c); omega) (by norm_num)]
  omega

/-! ## The finite system -/

section System
variable (a J : ℕ)

instance (a : ℕ) : DecidablePred (Affordable a) := fun j => by unfold Affordable; infer_instance

/-- Gate indices `(j, clock)`. -/
def gateL : List (ℕ × ℕ) :=
  ((List.range a).filter (fun j => decide (Affordable a j))).flatMap
    (fun j => ((List.range (J+1)).filter (fun c => decide (4 ≤ c))).map (fun c => (j, c)))

/-- Label indices `(y, clock)`. -/
def labelL : List (ℕ × ℕ) :=
  ((List.range (parent a + 1)).filter (fun y => decide (0 < y ∧ 196609*y ≤ parent a))).flatMap
    (fun y => (List.range (J+1)).map (fun c => (y, c)))

variable {a J}

theorem mem_gateL {p : ℕ × ℕ} :
    p ∈ gateL a J ↔ Affordable a p.1 ∧ 4 ≤ p.2 ∧ p.2 ≤ J := by
  obtain ⟨j, c⟩ := p
  simp only [gateL, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨j', ⟨_, hj⟩, c', ⟨hc, h4⟩, rfl, rfl⟩
    exact ⟨hj, h4, by omega⟩
  · rintro ⟨hj, h4, hc⟩
    exact ⟨j, ⟨hj.1, hj⟩, c, ⟨by omega, h4⟩, rfl, rfl⟩

theorem mem_labelL {p : ℕ × ℕ} :
    p ∈ labelL a J ↔ 0 < p.1 ∧ 196609*p.1 ≤ parent a ∧ p.2 ≤ J := by
  obtain ⟨y, c⟩ := p
  simp only [labelL, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨y', ⟨_, hy, hw⟩, c', hc, rfl, rfl⟩
    exact ⟨hy, hw, by omega⟩
  · rintro ⟨hy, hw, hc⟩
    exact ⟨y, ⟨by omega, hy, hw⟩, c, by omega, rfl, rfl⟩

/-- Gate data. -/
def lowS (p : ℕ × ℕ) : ℕ := shortcutStep^[p.2] (parent p.1)
def highS (p : ℕ × ℕ) : ℕ := shortcutStep^[p.2] (upper p.1)
def gG (p : ℕ × ℕ) : ℤ := thr (2^p.2) 144 + oddCount p.2 (parent p.1)
def gD (p : ℕ × ℕ) : ℤ := 2 + (oddCount p.2 (upper p.1) : ℤ) - oddCount p.2 (parent p.1)
/-- Label data. -/
def labS (p : ℕ × ℕ) : ℕ := shortcutStep^[p.2] p.1
def lG (p : ℕ × ℕ) : ℤ := thr (196609 * 2^p.2) 144 + oddCount p.2 p.1

def low4 (a : ℕ) : ℕ := shortcutStep^[4] (parent a)
def up4 (a : ℕ) : ℕ := shortcutStep^[4] (upper a)

variable (a J)

def stList : List ℕ :=
  (gateL a J).map lowS ++ (gateL a J).map highS ++ (labelL a J).map labS ++ [low4 a, up4 a]

/-- The graph states. -/
def St : Finset ℕ := (stList a J).toFinset

variable {a J}

theorem lowS_mem {p} (hp : p ∈ gateL a J) : lowS p ∈ St a J :=
  List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_map_of_mem hp))))
theorem highS_mem {p} (hp : p ∈ gateL a J) : highS p ∈ St a J :=
  List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map_of_mem hp))))
theorem labS_mem {p} (hp : p ∈ labelL a J) : labS p ∈ St a J :=
  List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map_of_mem hp)))
theorem low4_mem : low4 a ∈ St a J :=
  List.mem_toFinset.mpr (List.mem_append_right _ (by simp))
theorem up4_mem : up4 a ∈ St a J :=
  List.mem_toFinset.mpr (List.mem_append_right _ (by simp))

variable (a J)

/-- Extra controls. -/
inductive Ctl
  | start
  | fin
  | wal
  deriving DecidableEq

instance : Fintype Ctl := ⟨{.start, .fin, .wal}, by intro x; cases x <;> simp⟩

/-- Controls of the encoded system. -/
abbrev Ct := Ctl ⊕ {x // x ∈ St a J}

/-- A height above every guard and every post-value. -/
def Uz : ℤ :=
  7 + ((((gateL a J).map (fun p => (gG p).toNat + (gG p + gD p).toNat)).sum +
    ((labelL a J).map (fun p => (lG p).toNat)).sum : ℕ) : ℤ)

variable {a J}

theorem gG_le {p} (hp : p ∈ gateL a J) : gG p ≤ Uz a J ∧ gG p + gD p ≤ Uz a J := by
  have h := List.le_sum_of_mem (List.mem_map_of_mem (f := fun p => (gG p).toNat +
    (gG p + gD p).toNat) hp)
  unfold Uz
  constructor <;> omega

theorem lG_le {p} (hp : p ∈ labelL a J) : lG p ≤ Uz a J := by
  have h := List.le_sum_of_mem (List.mem_map_of_mem (f := fun p => (lG p).toNat) hp)
  unfold Uz
  omega

theorem seven_le : 7 ≤ Uz a J := by unfold Uz; omega

/-- A transition record. -/
structure Tr (a J : ℕ) where
  src : Ct a J
  dst : Ct a J
  pop : ℕ
  push : ℕ

def stc (x : ℕ) (h : x ∈ St a J) : Ct a J := .inr ⟨x, h⟩

variable (a J)

def upL : List (Tr a J) := (gateL a J).attach.map fun p =>
  ⟨stc (lowS p.1) (lowS_mem p.2), stc (highS p.1) (highS_mem p.2),
    (Uz a J - gG p.1).toNat, (Uz a J - gG p.1 - gD p.1).toNat⟩
def downL : List (Tr a J) := (gateL a J).attach.map fun p =>
  ⟨stc (highS p.1) (highS_mem p.2), stc (lowS p.1) (lowS_mem p.2),
    (Uz a J - gG p.1 - gD p.1).toNat, (Uz a J - gG p.1).toNat⟩
def inL : List (Tr a J) := (labelL a J).attach.map fun p =>
  ⟨stc (labS p.1) (labS_mem p.2), .inl .wal, (Uz a J - lG p.1).toNat, (Uz a J - lG p.1).toNat⟩
def outL : List (Tr a J) := (labelL a J).attach.map fun p =>
  ⟨.inl .wal, stc (labS p.1) (labS_mem p.2), (Uz a J - lG p.1).toNat, (Uz a J - lG p.1).toNat⟩
def miscL : List (Tr a J) :=
  [⟨.inl .wal, .inl .wal, 0, 1⟩, ⟨.inl .wal, .inl .wal, 1, 0⟩,
   ⟨.inl .start, stc (low4 a) low4_mem, 0, (Uz a J - 3).toNat⟩,
   ⟨stc (up4 a) up4_mem, .inl .fin, (Uz a J - 7).toNat, 0⟩]

def trs : List (Tr a J) := upL a J ++ downL a J ++ inL a J ++ outL a J ++ miscL a J

/-- The guarded counter system of the given-parent graph. -/
def sys : Sys (Ct a J) :=
  ⟨(trs a J).length, fun i => ((trs a J).get i).src, fun i => ((trs a J).get i).dst,
    fun i => ((trs a J).get i).pop, fun i => ((trs a J).get i).push⟩

variable {a J}

theorem step_iff {x y : Ct a J × ℕ} : (sys a J).Step x y ↔
    ∃ tr ∈ trs a J, tr.src = x.1 ∧ tr.dst = y.1 ∧ tr.pop ≤ x.2 ∧
      y.2 = x.2 - tr.pop + tr.push := by
  constructor
  · rintro ⟨i, h1, h2, h3, h4⟩
    exact ⟨(trs a J).get i, List.get_mem _ _, h1, h2, h3, h4⟩
  · rintro ⟨tr, htr, h1, h2, h3, h4⟩
    obtain ⟨i, rfl⟩ := List.get_of_mem htr
    exact ⟨i, h1, h2, h3, h4⟩

theorem fire {tr : Tr a J} (htr : tr ∈ trs a J) {m : ℕ} (hm : tr.pop ≤ m) :
    (sys a J).Step (tr.src, m) (tr.dst, m - tr.pop + tr.push) :=
  step_iff.mpr ⟨tr, htr, rfl, rfl, hm, rfl⟩

theorem fire' {tr : Tr a J} (htr : tr ∈ trs a J) {s d : Ct a J} {P Q m : ℕ} (hs : tr.src = s)
    (hd : tr.dst = d) (hP : tr.pop = P) (hQ : tr.push = Q) (hm : P ≤ m) :
    (sys a J).Step (s, m) (d, m - P + Q) := by
  subst hs hd hP hQ
  exact fire htr hm

end System

/-! ## Forward simulation -/

section Forward
variable {a J : ℕ}

theorem wal_moves (m k : ℕ) :
    ReflTransGen (sys a J).Step (.inl .wal, m) (.inl .wal, m + k) ∧
      ReflTransGen (sys a J).Step (.inl .wal, m + k) (.inl .wal, m) := by
  have hup : (⟨.inl .wal, .inl .wal, 0, 1⟩ : Tr a J) ∈ trs a J := by simp [trs, miscL]
  have hdn : (⟨.inl .wal, .inl .wal, 1, 0⟩ : Tr a J) ∈ trs a J := by simp [trs, miscL]
  induction k with
  | zero => exact ⟨ReflTransGen.refl, ReflTransGen.refl⟩
  | succ k ih =>
    constructor
    · refine ih.1.tail ?_
      have := fire' hup (P := 0) (Q := 1) (m := m + k) rfl rfl rfl rfl (Nat.zero_le _)
      rwa [show m + k - 0 + 1 = m + (k+1) by omega] at this
    · refine ReflTransGen.head ?_ ih.2
      have := fire' hdn (P := 1) (Q := 0) (m := m + (k+1)) rfl rfl rfl rfl (by omega)
      rwa [show m + (k+1) - 1 + 0 = m + k by omega] at this

theorem wal_any (m m' : ℕ) : ReflTransGen (sys a J).Step (.inl .wal, m) (.inl .wal, m') := by
  rcases le_total m m' with h | h
  · have := (wal_moves (a := a) (J := J) m (m' - m)).1
    rwa [show m + (m' - m) = m' by omega] at this
  · have := (wal_moves (a := a) (J := J) m' (m - m')).2
    rwa [show m' + (m - m') = m by omega] at this

theorem forward {x z : Node} (h : Path a J x z) (hz : z = upperMark a) (hx : x.state ∈ St a J)
    (hU : x.counter ≤ Uz a J) :
    ReflTransGen (sys a J).Step (stc x.state hx, (Uz a J - x.counter).toNat) (.inl .fin, 0) := by
  induction h with
  | nil x =>
    subst hz
    have htr : (⟨stc (up4 a) up4_mem, .inl .fin, (Uz a J - 7).toNat, 0⟩ : Tr a J) ∈ trs a J := by
      simp [trs, miscL]
    have h7 := seven_le (a := a) (J := J)
    have st := fire' htr (P := (Uz a J - 7).toNat) (Q := 0) (m := (Uz a J - 7).toNat) rfl rfl rfl rfl le_rfl
    rw [show (Uz a J - 7).toNat - (Uz a J - 7).toNat + 0 = 0 by omega] at st
    exact ReflTransGen.single st
  | @cons x y z e p ih =>
    cases e with
    | up g =>
      have hp : (g.j, g.clock) ∈ gateL a J := mem_gateL.mpr ⟨g.affordable, g.four_le, g.clock_le⟩
      have hg := (gate_fits_iff g.clock g.j g.counter).mp g.fits
      obtain ⟨h1, h2⟩ := gG_le hp
      have hgG : gG (g.j, g.clock) = thr (2^g.clock) 144 + oddCount g.clock (parent g.j) := rfl
      have hgD : gD (g.j, g.clock) = 2 + (oddCount g.clock (upper g.j) : ℤ) -
          oddCount g.clock (parent g.j) := rfl
      have htr : (⟨stc (lowS (g.j, g.clock)) (lowS_mem hp), stc (highS (g.j, g.clock))
          (highS_mem hp), (Uz a J - gG (g.j, g.clock)).toNat,
          (Uz a J - gG (g.j, g.clock) - gD (g.j, g.clock)).toNat⟩ : Tr a J) ∈ trs a J := by
        simp only [trs, upL, List.mem_append, List.mem_map, List.mem_attach, true_and]
        exact Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨_, hp⟩, rfl⟩)))
      have hlc : g.low.counter = g.counter := rfl
      have hhc : g.high.counter = g.counter + 2 + (oddCount g.clock (upper g.j) : ℤ) -
          oddCount g.clock (parent g.j) := rfl
      have st := fire' htr (s := stc g.low.state hx) (d := stc g.high.state (highS_mem hp))
        (P := (Uz a J - gG (g.j, g.clock)).toNat)
        (Q := (Uz a J - gG (g.j, g.clock) - gD (g.j, g.clock)).toNat)
        (m := (Uz a J - g.low.counter).toNat) rfl rfl rfl rfl (by rw [hlc]; omega)
      rw [show (Uz a J - g.low.counter).toNat - (Uz a J - gG (g.j, g.clock)).toNat +
        (Uz a J - gG (g.j, g.clock) - gD (g.j, g.clock)).toNat = (Uz a J - g.high.counter).toNat
        by rw [hlc, hhc]; omega] at st
      exact ReflTransGen.head st (ih hz (highS_mem hp) (by rw [hhc]; omega))
    | down g =>
      have hp : (g.j, g.clock) ∈ gateL a J := mem_gateL.mpr ⟨g.affordable, g.four_le, g.clock_le⟩
      have hg := (gate_fits_iff g.clock g.j g.counter).mp g.fits
      obtain ⟨h1, h2⟩ := gG_le hp
      have hgG : gG (g.j, g.clock) = thr (2^g.clock) 144 + oddCount g.clock (parent g.j) := rfl
      have hgD : gD (g.j, g.clock) = 2 + (oddCount g.clock (upper g.j) : ℤ) -
          oddCount g.clock (parent g.j) := rfl
      have htr : (⟨stc (highS (g.j, g.clock)) (highS_mem hp), stc (lowS (g.j, g.clock))
          (lowS_mem hp), (Uz a J - gG (g.j, g.clock) - gD (g.j, g.clock)).toNat,
          (Uz a J - gG (g.j, g.clock)).toNat⟩ : Tr a J) ∈ trs a J := by
        simp only [trs, downL, List.mem_append, List.mem_map, List.mem_attach, true_and]
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨_, hp⟩, rfl⟩)))
      have hlc : g.low.counter = g.counter := rfl
      have hhc : g.high.counter = g.counter + 2 + (oddCount g.clock (upper g.j) : ℤ) -
          oddCount g.clock (parent g.j) := rfl
      have st := fire' htr (s := stc g.high.state hx) (d := stc g.low.state (lowS_mem hp))
        (P := (Uz a J - gG (g.j, g.clock) - gD (g.j, g.clock)).toNat)
        (Q := (Uz a J - gG (g.j, g.clock)).toNat)
        (m := (Uz a J - g.high.counter).toNat) rfl rfl rfl rfl (by rw [hhc]; omega)
      rw [show (Uz a J - g.high.counter).toNat - (Uz a J - gG (g.j, g.clock) -
        gD (g.j, g.clock)).toNat + (Uz a J - gG (g.j, g.clock)).toNat =
        (Uz a J - g.low.counter).toNat by rw [hlc, hhc]; omega] at st
      exact ReflTransGen.head st (ih hz (lowS_mem hp) (by rw [hlc]; omega))
    | paid l r =>
      have hp : (l.y, l.clock) ∈ labelL a J := mem_labelL.mpr ⟨l.positive, l.wallet, l.clock_le⟩
      have hq : (r.y, r.clock) ∈ labelL a J := mem_labelL.mpr ⟨r.positive, r.wallet, r.clock_le⟩
      have hl := (label_fits_iff l.clock l.y l.counter).mp l.fits
      have hr := (label_fits_iff r.clock r.y r.counter).mp r.fits
      have hl' := lG_le hp
      have hr' := lG_le hq
      have hlG : lG (l.y, l.clock) = thr (196609 * 2^l.clock) 144 + oddCount l.clock l.y := rfl
      have hrG : lG (r.y, r.clock) = thr (196609 * 2^r.clock) 144 + oddCount r.clock r.y := rfl
      have tin : (⟨stc (labS (l.y, l.clock)) (labS_mem hp), .inl .wal,
          (Uz a J - lG (l.y, l.clock)).toNat, (Uz a J - lG (l.y, l.clock)).toNat⟩ : Tr a J) ∈
          trs a J := by
        simp only [trs, inL, List.mem_append, List.mem_map, List.mem_attach, true_and]
        exact Or.inl (Or.inl (Or.inr ⟨⟨_, hp⟩, rfl⟩))
      have tout : (⟨.inl .wal, stc (labS (r.y, r.clock)) (labS_mem hq),
          (Uz a J - lG (r.y, r.clock)).toNat, (Uz a J - lG (r.y, r.clock)).toNat⟩ : Tr a J) ∈
          trs a J := by
        simp only [trs, outL, List.mem_append, List.mem_map, List.mem_attach, true_and]
        exact Or.inl (Or.inr ⟨⟨_, hq⟩, rfl⟩)
      have hlc : l.mark.counter = l.counter := rfl
      have hrc : r.mark.counter = r.counter := rfl
      have s1 := fire' tin (s := stc l.mark.state hx) (d := .inl .wal)
        (P := (Uz a J - lG (l.y, l.clock)).toNat) (Q := (Uz a J - lG (l.y, l.clock)).toNat)
        (m := (Uz a J - l.mark.counter).toNat) rfl rfl rfl rfl (by rw [hlc]; omega)
      have s2 := fire' tout (s := .inl .wal) (d := stc r.mark.state (labS_mem hq))
        (P := (Uz a J - lG (r.y, r.clock)).toNat) (Q := (Uz a J - lG (r.y, r.clock)).toNat)
        (m := (Uz a J - r.mark.counter).toNat) rfl rfl rfl rfl (by rw [hrc]; omega)
      rw [show (Uz a J - r.mark.counter).toNat - (Uz a J - lG (r.y, r.clock)).toNat +
        (Uz a J - lG (r.y, r.clock)).toNat = (Uz a J - r.mark.counter).toNat by
        rw [hrc]; omega] at s2
      have rest := ih hz (labS_mem hq) (by rw [hrc]; omega)
      exact ReflTransGen.head s1 ((wal_any _ _).trans (ReflTransGen.head s2 rest))

end Forward

/-! ## Backward simulation -/

section Backward
variable {a J : ℕ}

/-- The projection invariant. -/
def Inv (a J : ℕ) : Ct a J × ℕ → Prop
  | (.inl .start, m) => m = 0 → Path a J (lowerMark a) (upperMark a)
  | (.inl .fin, m) => m = 0
  | (.inl .wal, _) => ∃ r : Label a J, Path a J r.mark (upperMark a)
  | (.inr x, m) => Path a J ⟨x.val, Uz a J - m⟩ (upperMark a)

theorem mem_trs {tr : Tr a J} (h : tr ∈ trs a J) :
    (∃ p hp, tr = ⟨stc (lowS p) (lowS_mem hp), stc (highS p) (highS_mem hp),
        (Uz a J - gG p).toNat, (Uz a J - gG p - gD p).toNat⟩) ∨
    (∃ p hp, tr = ⟨stc (highS p) (highS_mem hp), stc (lowS p) (lowS_mem hp),
        (Uz a J - gG p - gD p).toNat, (Uz a J - gG p).toNat⟩) ∨
    (∃ p hp, tr = ⟨stc (labS p) (labS_mem hp), .inl .wal,
        (Uz a J - lG p).toNat, (Uz a J - lG p).toNat⟩) ∨
    (∃ p hp, tr = ⟨.inl .wal, stc (labS p) (labS_mem hp),
        (Uz a J - lG p).toNat, (Uz a J - lG p).toNat⟩) ∨
    tr = ⟨.inl .wal, .inl .wal, 0, 1⟩ ∨ tr = ⟨.inl .wal, .inl .wal, 1, 0⟩ ∨
    tr = ⟨.inl .start, stc (low4 a) low4_mem, 0, (Uz a J - 3).toNat⟩ ∨
    tr = ⟨stc (up4 a) up4_mem, .inl .fin, (Uz a J - 7).toNat, 0⟩ := by
  simp only [trs, upL, downL, inL, outL, miscL, List.mem_append, List.mem_map, List.mem_attach,
    true_and, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
  rcases h with (((⟨⟨p, hp⟩, rfl⟩ | ⟨⟨p, hp⟩, rfl⟩) | ⟨⟨p, hp⟩, rfl⟩) | ⟨⟨p, hp⟩, rfl⟩) |
    h | h | h | h
  · exact Or.inl ⟨p, hp, rfl⟩
  · exact Or.inr (Or.inl ⟨p, hp, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨p, hp, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))

theorem backward {z : Ct a J × ℕ} (h : ReflTransGen (sys a J).Step z (.inl .fin, 0)) :
    Inv a J z := by
  induction h using ReflTransGen.head_induction_on with
  | refl => rfl
  | @head z w e _ ih =>
    obtain ⟨zs, zm⟩ := z
    obtain ⟨ws, wm⟩ := w
    obtain ⟨tr, htr, hs, hd, hpop, hw⟩ := step_iff.mp e
    rcases mem_trs htr with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ |
      rfl | rfl | rfl | rfl <;> dsimp only at hs hd hpop hw
    · -- gate up
      subst hs; subst hd
      obtain ⟨haff, h4, hJ⟩ := mem_gateL.mp hp
      obtain ⟨h1, h2⟩ := gG_le hp
      have hgG : gG p = thr (2^p.2) 144 + oddCount p.2 (parent p.1) := rfl
      have hgD : gD p = 2 + (oddCount p.2 (upper p.1) : ℤ) - oddCount p.2 (parent p.1) := rfl
      have fits : scaledLE (2^p.2) 144 ((Uz a J - zm) - oddCount p.2 (parent p.1)) :=
        (gate_fits_iff p.2 p.1 _).mpr (by omega)
      let g : Gate a J := ⟨p.1, p.2, Uz a J - zm, h4, hJ, haff, fits⟩
      have hhi : g.high = ⟨highS p, Uz a J - wm⟩ := by
        simp only [Gate.high, g, highS, Node.mk.injEq, true_and]
        omega
      show Path a J ⟨lowS p, Uz a J - zm⟩ (upperMark a)
      exact Path.cons (Edge.up g) (hhi ▸ ih)
    · -- gate down
      subst hs; subst hd
      obtain ⟨haff, h4, hJ⟩ := mem_gateL.mp hp
      obtain ⟨h1, h2⟩ := gG_le hp
      have hgG : gG p = thr (2^p.2) 144 + oddCount p.2 (parent p.1) := rfl
      have hgD : gD p = 2 + (oddCount p.2 (upper p.1) : ℤ) - oddCount p.2 (parent p.1) := rfl
      have fits : scaledLE (2^p.2) 144 ((Uz a J - wm) - oddCount p.2 (parent p.1)) :=
        (gate_fits_iff p.2 p.1 _).mpr (by omega)
      let g : Gate a J := ⟨p.1, p.2, Uz a J - wm, h4, hJ, haff, fits⟩
      have hhi : g.high = ⟨highS p, Uz a J - zm⟩ := by
        simp only [Gate.high, g, highS, Node.mk.injEq, true_and]
        omega
      show Path a J ⟨highS p, Uz a J - zm⟩ (upperMark a)
      exact hhi ▸ Path.cons (Edge.down g) ih
    · -- label into the wallet
      subst hs; subst hd
      obtain ⟨hy, hw', hJ⟩ := mem_labelL.mp hp
      have hl := lG_le hp
      have hlG : lG p = thr (196609 * 2^p.2) 144 + oddCount p.2 p.1 := rfl
      have fits : scaledLE (196609 * 2^p.2) 144 ((Uz a J - zm) - oddCount p.2 p.1) :=
        (label_fits_iff p.2 p.1 _).mpr (by omega)
      let l : Label a J := ⟨p.1, p.2, Uz a J - zm, hJ, hy, hw', fits⟩
      obtain ⟨r, hr⟩ := ih
      show Path a J ⟨labS p, Uz a J - zm⟩ (upperMark a)
      exact Path.cons (Edge.paid l r) hr
    · -- wallet out to a label
      subst hs; subst hd
      obtain ⟨hy, hw', hJ⟩ := mem_labelL.mp hp
      have hl := lG_le hp
      have hlG : lG p = thr (196609 * 2^p.2) 144 + oddCount p.2 p.1 := rfl
      have fits : scaledLE (196609 * 2^p.2) 144 ((Uz a J - wm) - oddCount p.2 p.1) :=
        (label_fits_iff p.2 p.1 _).mpr (by omega)
      exact ⟨⟨p.1, p.2, Uz a J - wm, hJ, hy, hw', fits⟩, ih⟩
    · subst hs; subst hd; exact ih
    · subst hs; subst hd; exact ih
    · -- start
      subst hs; subst hd
      intro h0
      have h7 := seven_le (a := a) (J := J)
      have hwm : (wm : ℤ) = Uz a J - 3 := by omega
      have e : lowerMark a = ⟨low4 a, Uz a J - wm⟩ := by
        simp only [lowerMark, low4, Node.mk.injEq, true_and]; omega
      rw [e]; exact ih
    · -- finish
      subst hs; subst hd
      have h7 := seven_le (a := a) (J := J)
      have h0 : wm = 0 := ih
      have hz : (zm : ℤ) = Uz a J - 7 := by omega
      have e : (⟨up4 a, Uz a J - zm⟩ : Node) = upperMark a := by
        simp only [upperMark, up4, Node.mk.injEq, true_and]; omega
      show Path a J ⟨up4 a, Uz a J - zm⟩ (upperMark a)
      rw [e]; exact Path.nil _

end Backward

/-! ## The decision procedure -/

theorem reach_iff_path (a J : ℕ) :
    ReflTransGen (sys a J).Step (.inl .start, 0) (.inl .fin, 0) ↔
      Path a J (lowerMark a) (upperMark a) := by
  constructor
  · intro h
    exact (backward h : Inv a J (.inl .start, 0)) rfl
  · intro h
    have htr : (⟨.inl .start, stc (low4 a) low4_mem, 0, (Uz a J - 3).toNat⟩ : Tr a J) ∈
        trs a J := by simp [trs, miscL]
    have h7 := seven_le (a := a) (J := J)
    have s := fire' htr (s := .inl .start) (d := stc (lowerMark a).state low4_mem)
      (P := 0) (Q := (Uz a J - 3).toNat) (m := 0) rfl rfl rfl rfl le_rfl
    have f := forward h rfl (low4_mem (a := a) (J := J)) (by simp only [lowerMark]; omega)
    rw [show 0 - 0 + (Uz a J - 3).toNat = (Uz a J - (lowerMark a).counter).toNat by
      simp only [lowerMark]; omega] at s
    exact ReflTransGen.head s f

/-- **The given-parent criterion is a finite search**, sound and complete at the capped clock
`J`: `search (sys a J) start fin` decides `Path a J (lowerMark a) (upperMark a)`. -/
theorem givenParent_search_iff (a J : ℕ) :
    search (sys a J) (.inl .start) (.inl .fin) = true ↔ Path a J (lowerMark a) (upperMark a) :=
  (search_iff _ _ _).trans (reach_iff_path a J)

end CollatzConjecture.GivenParentSearch

#print axioms CollatzConjecture.GivenParentSearch.givenParent_search_iff
