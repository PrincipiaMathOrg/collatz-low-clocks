import Collatz.Community.Ledger.NegativePrefix

namespace CollatzConjecture.NegativePrefixGrowth
open NegativePrefix Finset

/-! ## Computable description of `NegativePrefix.Path` -/

def val : List Bool → ℕ
  | [] => 1
  | true :: w => 2 * val w
  | false :: w => (2 * val w + 1) / 3

def dbls : List Bool → ℕ
  | [] => 0
  | true :: w => dbls w + 1
  | false :: w => dbls w

def odds : List Bool → ℕ
  | [] => 0
  | true :: w => odds w
  | false :: w => odds w + 1

def Valid : List Bool → Prop
  | [] => True
  | true :: w => Valid w
  | false :: w => Valid w ∧ 1 < val w ∧ (2 * val w + 1) % 3 = 0

theorem path_iff : ∀ {w : List Bool} {e u : ℕ}, Path w e u ↔ (Valid w ∧ e = dbls w ∧ u = val w)
  | [], e, u => by
    constructor
    · intro h; cases h; exact ⟨trivial, rfl, rfl⟩
    · rintro ⟨-, rfl, rfl⟩; exact Path.root
  | true :: w, e, u => by
    constructor
    · intro h
      cases h with
      | dbl p hv =>
        obtain ⟨vw, rfl, rfl⟩ := path_iff.mp p
        exact ⟨vw, rfl, hv⟩
    · rintro ⟨vw, rfl, rfl⟩
      exact Path.dbl (path_iff.mpr ⟨vw, rfl, rfl⟩) rfl
  | false :: w, e, u => by
    constructor
    · intro h
      cases h with
      | odd p h1 h3 =>
        obtain ⟨vw, rfl, rfl⟩ := path_iff.mp p
        refine ⟨⟨vw, h1, by omega⟩, rfl, ?_⟩
        show u = (2 * val w + 1) / 3
        omega
    · rintro ⟨⟨vw, h1, h3⟩, rfl, rfl⟩
      exact Path.odd (path_iff.mpr ⟨vw, rfl, rfl⟩) h1 (by show 3 * ((2 * val w + 1) / 3) = _; omega)

theorem valid_path {w : List Bool} (h : Valid w) : Path w (dbls w) (val w) :=
  path_iff.mpr ⟨h, rfl, rfl⟩

theorem val_pos {w : List Bool} (h : Valid w) : 0 < val w := (bounds (valid_path h)).1

theorem val_inj {w w' : List Bool} (h : Valid w) (h' : Valid w') (eq : val w = val w') : w = w' :=
  unique (valid_path h) (valid_path h') eq

/-! ## Runs of doubles -/

theorem rep_dbls (l : ℕ) (c : List Bool) : dbls (List.replicate l true ++ c) = l + dbls c := by
  induction l with
  | zero => simp
  | succ l ih => simp only [List.replicate_succ, List.cons_append, dbls, ih]; omega

theorem rep_odds (l : ℕ) (c : List Bool) : odds (List.replicate l true ++ c) = odds c := by
  induction l with
  | zero => simp
  | succ l ih => simp only [List.replicate_succ, List.cons_append, odds, ih]

theorem rep_val (l : ℕ) (c : List Bool) : val (List.replicate l true ++ c) = 2^l * val c := by
  induction l with
  | zero => simp
  | succ l ih => simp only [List.replicate_succ, List.cons_append, val, ih]; ring

theorem rep_valid (l : ℕ) (c : List Bool) : Valid (List.replicate l true ++ c) ↔ Valid c := by
  induction l with
  | zero => simp
  | succ l ih => simp only [List.replicate_succ, List.cons_append, Valid, ih]

/-- Strip the newest run of doubles. -/
def peel : List Bool → ℕ × List Bool
  | true :: t => ((peel t).1 + 1, (peel t).2)
  | [] => (0, [])
  | false :: t => (0, false :: t)

theorem peel_spec : ∀ t : List Bool,
    t = List.replicate (peel t).1 true ++ (peel t).2 ∧ ((peel t).2 = [] ∨ (peel t).2.head? = some false)
  | [] => ⟨rfl, Or.inl rfl⟩
  | false :: t => ⟨rfl, Or.inr rfl⟩
  | true :: t => by
    obtain ⟨e, h⟩ := peel_spec t
    refine ⟨?_, h⟩
    simp only [peel, List.replicate_succ, List.cons_append]
    exact congrArg _ e

def run (w : List Bool) : ℕ := (peel w.tail).1
def core (w : List Bool) : List Bool := (peel w.tail).2

theorem decomp {w : List Bool} (h : w.head? = some false) :
    w = false :: (List.replicate (run w) true ++ core w) := by
  cases w with
  | nil => simp at h
  | cons b t =>
    simp at h; subst h
    exact congrArg _ (peel_spec t).1

theorem core_end (w : List Bool) : core w = [] ∨ (core w).head? = some false := (peel_spec _).2

/-! ## Residues of the run length -/

theorem pow_two_mod9 (l : ℕ) : 2^l % 9 = 2^(l % 6) % 9 := by
  have one : (2^6)^(l/6) % 9 = 1 := by rw [Nat.pow_mod]; norm_num
  conv_lhs => rw [← Nat.mod_add_div l 6, pow_add, pow_mul]
  rw [Nat.mul_mod, one, Nat.mul_one, Nat.mod_mod]

theorem pow_two_mod3 (l : ℕ) : 2^l % 3 = 2^(l % 2) % 3 := by
  have one : (2^2)^(l/2) % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  conv_lhs => rw [← Nat.mod_add_div l 2, pow_add, pow_mul]
  rw [Nat.mul_mod, one, Nat.mul_one, Nat.mod_mod]

/-- An integral odd step on `2^l v` whose output is again prime to 3 pins `l` to two classes
    mod 6 of the same parity. -/
theorem two_classes {v : ℕ} (hv : v % 3 ≠ 0) :
    ∃ a b, a + 2 ≤ b ∧ b < 6 ∧ ∀ l, (2 * (2^l * v) + 1) % 3 = 0 →
      ((2 * (2^l * v) + 1) / 3) % 3 ≠ 0 → l % 6 = a ∨ l % 6 = b := by
  have key : ∀ l, (2^l * v) % 9 = (2^(l % 6) % 9 * (v % 9)) % 9 := by
    intro l; rw [Nat.mul_mod, pow_two_mod9]
  have r9 : v % 9 = 1 ∨ v % 9 = 2 ∨ v % 9 = 4 ∨ v % 9 = 5 ∨ v % 9 = 7 ∨ v % 9 = 8 := by omega
  have l6 : ∀ l, l % 6 < 6 := fun l => Nat.mod_lt _ (by norm_num)
  rcases r9 with h | h | h | h | h | h
  · refine ⟨0, 4, by norm_num, by norm_num, fun l c1 c2 => ?_⟩
    have k := key l; rw [h] at k
    generalize 2^l * v = u at c1 c2 k
    have := l6 l; generalize l % 6 = m at this k ⊢
    interval_cases m <;> norm_num at k <;> omega
  · refine ⟨3, 5, by norm_num, by norm_num, fun l c1 c2 => ?_⟩
    have k := key l; rw [h] at k
    generalize 2^l * v = u at c1 c2 k
    have := l6 l; generalize l % 6 = m at this k ⊢
    interval_cases m <;> norm_num at k <;> omega
  · refine ⟨2, 4, by norm_num, by norm_num, fun l c1 c2 => ?_⟩
    have k := key l; rw [h] at k
    generalize 2^l * v = u at c1 c2 k
    have := l6 l; generalize l % 6 = m at this k ⊢
    interval_cases m <;> norm_num at k <;> omega
  · refine ⟨1, 5, by norm_num, by norm_num, fun l c1 c2 => ?_⟩
    have k := key l; rw [h] at k
    generalize 2^l * v = u at c1 c2 k
    have := l6 l; generalize l % 6 = m at this k ⊢
    interval_cases m <;> norm_num at k <;> omega
  · refine ⟨0, 2, by norm_num, by norm_num, fun l c1 c2 => ?_⟩
    have k := key l; rw [h] at k
    generalize 2^l * v = u at c1 c2 k
    have := l6 l; generalize l % 6 = m at this k ⊢
    interval_cases m <;> norm_num at k <;> omega
  · refine ⟨1, 3, by norm_num, by norm_num, fun l c1 c2 => ?_⟩
    have k := key l; rw [h] at k
    generalize 2^l * v = u at c1 c2 k
    have := l6 l; generalize l % 6 = m at this k ⊢
    interval_cases m <;> norm_num at k <;> omega

/-- An integral odd step on `2^l v` pins the parity of `l`. -/
theorem one_class {v : ℕ} (hv : v % 3 ≠ 0) :
    ∃ p, ∀ l, (2 * (2^l * v) + 1) % 3 = 0 → l % 2 = p := by
  have key : ∀ l, (2^l * v) % 3 = (2^(l % 2) % 3 * (v % 3)) % 3 := by
    intro l; rw [Nat.mul_mod, pow_two_mod3]
  have r3 : v % 3 = 1 ∨ v % 3 = 2 := by omega
  have l2 : ∀ l, l % 2 < 2 := fun l => Nat.mod_lt _ (by norm_num)
  rcases r3 with h | h
  · refine ⟨0, fun l c1 => ?_⟩
    have k := key l; rw [h] at k
    generalize 2^l * v = u at c1 k
    have := l2 l; generalize l % 2 = m at this k ⊢
    interval_cases m <;> norm_num at k <;> omega
  · refine ⟨1, fun l c1 => ?_⟩
    have k := key l; rw [h] at k
    generalize 2^l * v = u at c1 k
    have := l2 l; generalize l % 2 = m at this k ⊢
    interval_cases m <;> norm_num at k <;> omega

/-! ## Facts at a final inverse odd step -/

theorem head_facts {w : List Bool} (h : w.head? = some false) :
    dbls w = run w + dbls (core w) ∧ odds w = odds (core w) + 1 ∧
      val w = (2 * (2^(run w) * val (core w)) + 1) / 3 ∧
      (Valid w ↔ Valid (core w) ∧ 1 < 2^(run w) * val (core w) ∧
        (2 * (2^(run w) * val (core w)) + 1) % 3 = 0) := by
  have e := decomp h
  generalize run w = l at e ⊢
  generalize core w = c at e ⊢
  subst e
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [dbls, rep_dbls]
  · simp only [odds, rep_odds]
  · simp only [val, rep_val]
  · simp only [Valid, rep_valid, rep_val]

/-! ## Geometric weights of residue classes -/

section Weights
variable {z : ℝ}

theorem class_sum (z0 : 0 ≤ z) (z1 : z < 1) {m a : ℕ} (hm : 0 < m) (T : Finset ℕ)
    (hT : ∀ l ∈ T, l % m = a) : ∑ l ∈ T, z^l ≤ z^a / (1 - z^m) := by
  have zm0 : 0 ≤ z^m := pow_nonneg z0 m
  have zm1 : z^m < 1 := pow_lt_one₀ z0 z1 hm.ne'
  have inj : Set.InjOn (fun l => l / m) T := by
    intro x hx y hy e
    have ex := Nat.mod_add_div x m
    have ey := Nat.mod_add_div y m
    rw [hT x (Finset.mem_coe.mp hx)] at ex
    rw [hT y (Finset.mem_coe.mp hy)] at ey
    simp only at e
    calc x = a + m * (x / m) := ex.symm
      _ = a + m * (y / m) := by rw [e]
      _ = y := ey
  have eq : ∑ l ∈ T, z^l = z^a * ∑ k ∈ T.image (fun l => l / m), (z^m)^k := by
    rw [Finset.sum_image inj, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    rw [← pow_mul, ← pow_add]
    congr 1
    have := Nat.mod_add_div l m
    rw [hT l hl] at this
    omega
  set K := T.image (fun l => l / m)
  have sub : K ⊆ Finset.range (K.sup id + 1) := by
    intro k hk
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
  have g : ∑ k ∈ K, (z^m)^k ≤ 1 / (1 - z^m) := by
    calc ∑ k ∈ K, (z^m)^k ≤ ∑ k ∈ Finset.range (K.sup id + 1), (z^m)^k :=
          Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => pow_nonneg zm0 _)
      _ ≤ (z^m)^0 / (1 - z^m) := by
          rw [Finset.range_eq_Ico]; exact geom_sum_Ico_le_of_lt_one zm0 zm1
      _ = 1 / (1 - z^m) := by simp
  rw [eq, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left g (pow_nonneg z0 a)

theorem two_class_sum (z0 : 0 ≤ z) (z1 : z < 1) {a b : ℕ} (hab : a + 2 ≤ b) (T : Finset ℕ)
    (hT : ∀ l ∈ T, l % 6 = a ∨ l % 6 = b) : ∑ l ∈ T, z^l ≤ (1 + z^2) / (1 - z^6) := by
  rw [← Finset.sum_filter_add_sum_filter_not T (fun l => l % 6 = a)]
  have h1 := class_sum z0 z1 (m := 6) (a := a) (by norm_num) (T.filter (fun l => l % 6 = a))
    (fun l hl => (Finset.mem_filter.mp hl).2)
  have h2 := class_sum z0 z1 (m := 6) (a := b) (by norm_num) (T.filter (fun l => ¬ l % 6 = a))
    (fun l hl => by
      obtain ⟨m, n⟩ := Finset.mem_filter.mp hl
      exact (hT l m).resolve_left n)
  have za : z^a ≤ 1 := pow_le_one₀ z0 z1.le
  have zb : z^b ≤ z^2 := pow_le_pow_of_le_one z0 z1.le (by omega)
  have d : 0 < 1 - z^6 := by
    have := pow_lt_one₀ z0 z1 (by norm_num : (6:ℕ) ≠ 0); linarith
  calc _ ≤ z^a / (1 - z^6) + z^b / (1 - z^6) := add_le_add h1 h2
    _ = (z^a + z^b) / (1 - z^6) := by ring
    _ ≤ (1 + z^2) / (1 - z^6) := by
        apply div_le_div_of_nonneg_right _ d.le; linarith

/-- Records that are empty or end in an inverse odd step, with `r` odd steps and output prime
    to 3 (so a further inverse odd step is possible). -/
def Ext (r : ℕ) (w : List Bool) : Prop :=
  Valid w ∧ (w = [] ∨ w.head? = some false) ∧ odds w = r ∧ val w % 3 ≠ 0

theorem H_nonneg (z0 : 0 ≤ z) (z1 : z < 1) : 0 ≤ (1 + z^2) / (1 - z^6) := by
  have := pow_lt_one₀ z0 z1 (by norm_num : (6:ℕ) ≠ 0)
  apply div_nonneg (by positivity); linarith

theorem core_ext {w : List Bool} {r : ℕ} (vw : Valid w) (hd : w.head? = some false)
    (o : odds w = r + 1) : Ext r (core w) := by
  obtain ⟨-, od, -, vd⟩ := head_facts hd
  obtain ⟨vc, -, g3⟩ := vd.mp vw
  refine ⟨vc, core_end w, by omega, ?_⟩
  intro c0
  have : 3 ∣ 2^(run w) * val (core w) := Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero c0) _
  omega

/-- Fibre identity: the records over a fixed core are parametrized by their final run. -/
theorem fibre_sum {F : Finset (List Bool)} (hd : ∀ w ∈ F, w.head? = some false) (c : List Bool) :
    ∑ w ∈ F.filter (fun w => core w = c), z^(dbls w) =
      z^(dbls c) * ∑ l ∈ (F.filter (fun w => core w = c)).image run, z^l := by
  rw [Finset.sum_image, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro w hw
    obtain ⟨hwF, hc'⟩ := Finset.mem_filter.mp hw
    rw [(head_facts (hd w hwF)).1, hc', pow_add, mul_comm]
  · intro x hx y hy e
    obtain ⟨hxF, cx⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    obtain ⟨hyF, cy⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
    rw [decomp (hd x hxF), decomp (hd y hyF)]
    rw [e, cx, cy]

theorem ext_sum (z0 : 0 ≤ z) (z1 : z < 1) : ∀ (r : ℕ) (F : Finset (List Bool)),
    (∀ w ∈ F, Ext r w) → ∑ w ∈ F, z^(dbls w) ≤ ((1 + z^2) / (1 - z^6))^r
  | 0, F, hF => by
    have nil : ∀ w ∈ F, w = [] := by
      intro w hw
      obtain ⟨-, h, o, -⟩ := hF w hw
      rcases h with h | h
      · exact h
      · have := (head_facts h).2.1; omega
    calc ∑ w ∈ F, z^(dbls w) ≤ ∑ w ∈ ({[]} : Finset (List Bool)), z^(dbls w) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun w hw => by rw [Finset.mem_singleton]; exact nil w hw)
            (fun _ _ _ => pow_nonneg z0 _)
      _ = ((1 + z^2) / (1 - z^6))^0 := by simp [dbls]
  | r+1, F, hF => by
    have hd : ∀ w ∈ F, w.head? = some false := by
      intro w hw
      obtain ⟨-, h, o, -⟩ := hF w hw
      rcases h with rfl | h
      · simp [odds] at o
      · exact h
    have hG : ∀ c ∈ F.image core, Ext r c := by
      intro c hc
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨vw, -, o, -⟩ := hF w hw
      exact core_ext vw (hd w hw) o
    have ih := ext_sum z0 z1 r (F.image core) hG
    rw [← Finset.sum_fiberwise_of_maps_to (g := core) (t := F.image core)
      (fun w hw => Finset.mem_image_of_mem core hw)]
    calc ∑ c ∈ F.image core, ∑ w ∈ F.filter (fun w => core w = c), z^(dbls w)
        ≤ ∑ c ∈ F.image core, z^(dbls c) * ((1 + z^2) / (1 - z^6)) := by
          apply Finset.sum_le_sum
          intro c hc
          obtain ⟨-, -, -, m3⟩ := hG c hc
          obtain ⟨a, b, hab, -, cls⟩ := two_classes m3
          rw [fibre_sum hd c]
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg z0 _)
          apply two_class_sum z0 z1 hab
          intro l hl
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hl
          obtain ⟨hwF, cw⟩ := Finset.mem_filter.mp hw
          obtain ⟨vw, -, -, m3w⟩ := hF w hwF
          obtain ⟨-, -, vl, vd⟩ := head_facts (hd w hwF)
          obtain ⟨-, -, g3⟩ := vd.mp vw
          rw [cw] at g3 vl
          exact cls _ g3 (by rw [← vl]; exact m3w)
      _ = (∑ c ∈ F.image core, z^(dbls c)) * ((1 + z^2) / (1 - z^6)) := by rw [Finset.sum_mul]
      _ ≤ ((1 + z^2) / (1 - z^6))^r * ((1 + z^2) / (1 - z^6)) :=
          mul_le_mul_of_nonneg_right ih (H_nonneg z0 z1)
      _ = ((1 + z^2) / (1 - z^6))^(r+1) := (pow_succ _ r).symm

/-- Records ending in an inverse odd step with `r+1` odd steps. -/
theorem rec_sum (z0 : 0 ≤ z) (z1 : z < 1) (r : ℕ) (F : Finset (List Bool))
    (hF : ∀ w ∈ F, Valid w ∧ w.head? = some false ∧ odds w = r + 1) :
    ∑ w ∈ F, z^(dbls w) ≤ (1 / (1 - z^2)) * ((1 + z^2) / (1 - z^6))^r := by
  have hd : ∀ w ∈ F, w.head? = some false := fun w hw => (hF w hw).2.1
  have hG : ∀ c ∈ F.image core, Ext r c := by
    intro c hc
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨vw, h, o⟩ := hF w hw
    exact core_ext vw h o
  have ih := ext_sum z0 z1 r (F.image core) hG
  have L0 : 0 ≤ 1 / (1 - z^2) := by
    have := pow_lt_one₀ z0 z1 (by norm_num : (2:ℕ) ≠ 0)
    apply div_nonneg (by norm_num); linarith
  rw [← Finset.sum_fiberwise_of_maps_to (g := core) (t := F.image core)
    (fun w hw => Finset.mem_image_of_mem core hw)]
  calc ∑ c ∈ F.image core, ∑ w ∈ F.filter (fun w => core w = c), z^(dbls w)
      ≤ ∑ c ∈ F.image core, z^(dbls c) * (1 / (1 - z^2)) := by
        apply Finset.sum_le_sum
        intro c hc
        obtain ⟨-, -, -, m3⟩ := hG c hc
        obtain ⟨p, cls⟩ := one_class m3
        rw [fibre_sum hd c]
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg z0 _)
        have zp : z^p ≤ 1 := pow_le_one₀ z0 z1.le
        have d : 0 < 1 - z^2 := by
          have := pow_lt_one₀ z0 z1 (by norm_num : (2:ℕ) ≠ 0); linarith
        refine (class_sum z0 z1 (m := 2) (a := p) (by norm_num) _ ?_).trans
          (div_le_div_of_nonneg_right zp d.le)
        intro l hl
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hl
        obtain ⟨hwF, cw⟩ := Finset.mem_filter.mp hw
        obtain ⟨-, -, -, vd⟩ := head_facts (hd w hwF)
        obtain ⟨-, -, g3⟩ := vd.mp (hF w hwF).1
        rw [cw] at g3
        exact cls _ g3
    _ = (∑ c ∈ F.image core, z^(dbls c)) * (1 / (1 - z^2)) := by rw [Finset.sum_mul]
    _ ≤ ((1 + z^2) / (1 - z^6))^r * (1 / (1 - z^2)) := mul_le_mul_of_nonneg_right ih L0
    _ = _ := by ring

end Weights

/-! ## Endpoint injection for many inverse odd steps -/

/-- Inputs of the inverse odd steps. -/
def ins : List Bool → Finset ℕ
  | [] => ∅
  | true :: w => ins w
  | false :: w => insert (val w) (ins w)

theorem valid_suffix : ∀ (p : List Bool) {c : List Bool}, Valid (p ++ c) → Valid c
  | [], _, h => h
  | true :: p, _, h => valid_suffix p h
  | false :: p, _, h => valid_suffix p h.1

theorem ins_mem : ∀ {w : List Bool} {s : ℕ}, s ∈ ins w →
    ∃ p c, p ≠ [] ∧ w = p ++ c ∧ s = val c
  | [], s, h => by simp [ins] at h
  | true :: w, s, h => by
    obtain ⟨p, c, -, e, v⟩ := ins_mem (w := w) h
    exact ⟨true :: p, c, by simp, by rw [e]; rfl, v⟩
  | false :: w, s, h => by
    rcases Finset.mem_insert.mp h with v | h
    · exact ⟨[false], w, by simp, rfl, v⟩
    · obtain ⟨p, c, -, e, v⟩ := ins_mem h
      exact ⟨false :: p, c, by simp, by rw [e]; rfl, v⟩

/-- Distinct states along a valid record (prefix uniqueness). -/
theorem val_ne {w p c : List Bool} (hv : Valid w) (e : w = p ++ c) (hp : p ≠ []) :
    val c ≠ val w := by
  intro eq
  have vc : Valid c := valid_suffix p (e ▸ hv)
  have cw := val_inj vc hv eq
  rw [cw] at e
  have h := congrArg List.length e
  rw [List.length_append] at h
  exact hp (List.eq_nil_of_length_eq_zero (by omega))

theorem not_mem_ins {w : List Bool} (hv : Valid w) : val w ∉ ins w := by
  intro m
  obtain ⟨p, c, hp, e, eq⟩ := ins_mem m
  exact val_ne hv e hp eq.symm

theorem ins_card : ∀ {w : List Bool}, Valid w → (ins w).card = odds w
  | [], _ => rfl
  | true :: w, h => ins_card (w := w) h
  | false :: w, h => by
    show (insert (val w) (ins w)).card = odds w + 1
    rw [Finset.card_insert_of_notMem (not_mem_ins h.1), ins_card h.1]

theorem ins_ge : ∀ {w : List Bool}, Valid w → ∀ s ∈ ins w, 2 ≤ s
  | [], _, s, h => by simp [ins] at h
  | true :: w, hv, s, h => ins_ge (w := w) hv s h
  | false :: w, hv, s, h => by
    rcases Finset.mem_insert.mp h with rfl | h
    · exact hv.2.1
    · exact ins_ge hv.1 s h

/-- Exact endpoint identity `u 3^r ∏ 2s = 2^(e+r) ∏ (2s+1)` over the inputs `s`. -/
theorem identity : ∀ {w : List Bool}, Valid w →
    val w * 3^(odds w) * ∏ s ∈ ins w, (2*s) = 2^(dbls w + odds w) * ∏ s ∈ ins w, (2*s+1)
  | [], _ => by simp [val, odds, dbls, ins]
  | true :: w, hv => by
    have ih := identity (w := w) hv
    show 2 * val w * 3^(odds w) * ∏ s ∈ ins w, (2*s) =
      2^(dbls w + 1 + odds w) * ∏ s ∈ ins w, (2*s+1)
    rw [show dbls w + 1 + odds w = (dbls w + odds w) + 1 by ring, pow_succ]
    calc 2 * val w * 3^(odds w) * ∏ s ∈ ins w, (2*s)
        = 2 * (val w * 3^(odds w) * ∏ s ∈ ins w, (2*s)) := by ring
      _ = 2 * (2^(dbls w + odds w) * ∏ s ∈ ins w, (2*s+1)) := by rw [ih]
      _ = _ := by ring
  | false :: w, hv => by
    obtain ⟨vw, h1, h3⟩ := hv
    have ih := identity vw
    have nm := not_mem_ins vw
    show (2 * val w + 1) / 3 * 3^(odds w + 1) * ∏ s ∈ insert (val w) (ins w), (2*s) =
      2^(dbls w + (odds w + 1)) * ∏ s ∈ insert (val w) (ins w), (2*s+1)
    rw [Finset.prod_insert nm, Finset.prod_insert nm]
    have t : 3 * ((2 * val w + 1) / 3) = 2 * val w + 1 := by omega
    generalize (2 * val w + 1) / 3 = q at t ⊢
    calc q * 3^(odds w + 1) * (2 * val w * ∏ s ∈ ins w, (2*s))
        = (3 * q) * 2 * (val w * 3^(odds w) * ∏ s ∈ ins w, (2*s)) := by ring
      _ = (2 * val w + 1) * 2 * (2^(dbls w + odds w) * ∏ s ∈ ins w, (2*s+1)) := by rw [t, ih]
      _ = _ := by ring

/-- Distinct inputs at least 2: `∏ (1 + 1/(2s)) ≤ (|S|+2)/2`. -/
theorem prod_bound (S : Finset ℕ) : (∀ s ∈ S, 2 ≤ s) →
    ∏ s ∈ S, ((2 * (s:ℝ) + 1) / (2 * s)) ≤ ((S.card : ℝ) + 2) / 2 := by
  induction S using Finset.induction_on_max with
  | empty => intro _; simp
  | insert a S below ih =>
    intro h
    have hS : ∀ s ∈ S, 2 ≤ s := fun s hs => h s (Finset.mem_insert_of_mem hs)
    have ha : 2 ≤ a := h a (Finset.mem_insert_self a S)
    have nm : a ∉ S := fun m => lt_irrefl a (below a m)
    have cardS : S.card + 2 ≤ a := by
      have sub : S ⊆ Finset.Ico 2 a := fun s hs => Finset.mem_Ico.mpr ⟨hS s hs, below s hs⟩
      have := Finset.card_le_card sub
      simp at this; omega
    rw [Finset.prod_insert nm, Finset.card_insert_of_notMem nm]
    have ih' := ih hS
    have a' : ((S.card : ℝ) + 2) ≤ a := by exact_mod_cast cardS
    have f : (2 * (a:ℝ) + 1) / (2 * a) ≤ ((S.card : ℝ) + 3) / ((S.card : ℝ) + 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have p0 : 0 ≤ ∏ s ∈ S, ((2 * (s:ℝ) + 1) / (2 * s)) :=
      Finset.prod_nonneg (fun s _ => by positivity)
    calc (2 * (a:ℝ) + 1) / (2 * a) * ∏ s ∈ S, ((2 * (s:ℝ) + 1) / (2 * s))
        ≤ ((S.card : ℝ) + 3) / ((S.card : ℝ) + 2) * (((S.card : ℝ) + 2) / 2) :=
          mul_le_mul f ih' p0 (by positivity)
      _ = (((S.card + 1 : ℕ) : ℝ) + 2) / 2 := by
          push_cast; field_simp; ring

/-- Endpoint bound: `u ≤ 2^e (2/3)^r (r+2)/2`. -/
theorem val_le {w : List Bool} (hv : Valid w) :
    (val w : ℝ) ≤ 2^(dbls w) * (2/3)^(odds w) * (((odds w : ℝ) + 2) / 2) := by
  have id := identity hv
  set P := ∏ s ∈ ins w, (2 * (s:ℝ)) with hP
  set Qo := ∏ s ∈ ins w, (2 * (s:ℝ) + 1) with hQ
  have Ppos : 0 < P := Finset.prod_pos (fun s hs => by have := ins_ge hv s hs; positivity)
  have idR : (val w : ℝ) * 3^(odds w) * P = 2^(dbls w) * 2^(odds w) * Qo := by
    rw [hP, hQ, ← pow_add]; exact_mod_cast id
  have pb := prod_bound (ins w) (ins_ge hv)
  rw [ins_card hv, Finset.prod_div_distrib, ← hP, ← hQ] at pb
  have key : (val w : ℝ) = 2^(dbls w) * (2/3)^(odds w) * (Qo / P) := by
    rw [div_pow]
    field_simp
    linear_combination idR
  rw [key]
  exact mul_le_mul_of_nonneg_left pb (by positivity)

theorem decay {r0 r : ℕ} (h : r0 ≤ r) :
    (2/3 : ℝ)^r * ((r:ℝ) + 2) ≤ (2/3)^r0 * ((r0:ℝ) + 2) := by
  induction r, h using Nat.le_induction with
  | base => exact le_rfl
  | succ r hr ih =>
    have r0' : (0:ℝ) ≤ r := Nat.cast_nonneg r
    calc (2/3 : ℝ)^(r+1) * (((r+1 : ℕ) : ℝ) + 2) = (2/3)^r * ((2/3) * ((r:ℝ) + 3)) := by
          push_cast; ring
      _ ≤ (2/3)^r * ((r:ℝ) + 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      _ ≤ _ := ih

/-- Records with at least `r0` inverse odd steps are injected by their endpoints. -/
theorem high_card (e r0 : ℕ) (F : Finset (List Bool))
    (hF : ∀ w ∈ F, Valid w ∧ dbls w = e ∧ r0 ≤ odds w) :
    (F.card : ℝ) ≤ 2^e * (2/3)^r0 * (((r0:ℝ) + 2) / 2) := by
  set M := (2:ℝ)^e * (2/3)^r0 * (((r0:ℝ) + 2) / 2) with hM
  have bnd : ∀ w ∈ F, (val w : ℝ) ≤ M := by
    intro w hw
    obtain ⟨v, d, o⟩ := hF w hw
    calc (val w : ℝ) ≤ 2^(dbls w) * (2/3)^(odds w) * (((odds w : ℝ) + 2) / 2) := val_le v
      _ = 2^e * ((2/3)^(odds w) * ((odds w : ℝ) + 2)) / 2 := by rw [d]; ring
      _ ≤ 2^e * ((2/3)^r0 * ((r0 : ℝ) + 2)) / 2 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_left (decay o) (by positivity)
      _ = M := by rw [hM]; ring
  have inj : Set.InjOn val F := fun x hx y hy e => val_inj (hF x hx).1 (hF y hy).1 e
  have sub : F.image val ⊆ Finset.Icc 1 ⌊M⌋₊ := by
    intro n hn
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.mem_Icc]
    exact ⟨val_pos (hF w hw).1, Nat.le_floor (bnd w hw)⟩
  have c1 : F.card = (F.image val).card := (Finset.card_image_of_injOn inj).symm
  have c2 := Finset.card_le_card sub
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at c2
  have M0 : 0 ≤ M := by positivity
  calc (F.card : ℝ) = ((F.image val).card : ℝ) := by rw [c1]
    _ ≤ (⌊M⌋₊ : ℝ) := by exact_mod_cast c2
    _ ≤ M := Nat.floor_le M0

/-! ## The growth estimate -/

theorem low_rate (e : ℕ) :
    ((1 + (17/20:ℝ)^2) / (1 - (17/20)^6))^(3*e/8) / (17/20)^e ≤ (1723/1000)^e := by
  set H : ℝ := (1 + (17/20:ℝ)^2) / (1 - (17/20)^6)
  have H1 : 1 ≤ H := by norm_num [H]
  have lhs0 : 0 ≤ H^(3*e/8) / (17/20)^e := by positivity
  rw [← pow_le_pow_iff_left₀ lhs0 (by positivity) (by norm_num : (8:ℕ) ≠ 0)]
  calc (H^(3*e/8) / (17/20)^e)^8 = H^(8*(3*e/8)) / ((17/20:ℝ)^8)^e := by
        rw [div_pow, ← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
    _ ≤ H^(3*e) / ((17/20:ℝ)^8)^e := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact pow_le_pow_right₀ H1 (by omega)
    _ = (H^3 / (17/20:ℝ)^8)^e := by rw [pow_mul, ← div_pow]
    _ ≤ ((1723/1000:ℝ)^8)^e := by
        apply pow_le_pow_left₀ (by positivity)
        norm_num [H]
    _ = ((1723/1000:ℝ)^e)^8 := by rw [← pow_mul, ← pow_mul, mul_comm]

theorem high_rate (e : ℕ) : (2:ℝ)^e * (2/3)^(3*e/8+1) ≤ (1723/1000)^e := by
  have lhs0 : (0:ℝ) ≤ 2^e * (2/3)^(3*e/8+1) := by positivity
  rw [← pow_le_pow_iff_left₀ lhs0 (by positivity) (by norm_num : (8:ℕ) ≠ 0)]
  calc ((2:ℝ)^e * (2/3)^(3*e/8+1))^8 = ((2:ℝ)^8)^e * (2/3)^(8*(3*e/8+1)) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm e 8, mul_comm (3*e/8+1) 8]
    _ ≤ ((2:ℝ)^8)^e * (2/3)^(3*e) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = ((2:ℝ)^8 * (2/3)^3)^e := by rw [mul_pow, pow_mul]
    _ ≤ ((1723/1000:ℝ)^8)^e := by
        apply pow_le_pow_left₀ (by positivity); norm_num
    _ = ((1723/1000:ℝ)^e)^8 := by rw [← pow_mul, ← pow_mul, mul_comm]

/-- `R_e ≤ (e+10) (1723/1000)^e` for every finite set of valid records with `e` doubles ending
    in an inverse odd step. -/
theorem finset_bound (e : ℕ) (F : Finset (List Bool))
    (hF : ∀ w ∈ F, Valid w ∧ w.head? = some false ∧ dbls w = e) :
    (F.card : ℝ) ≤ (e + 10) * (1723/1000)^e := by
  set z : ℝ := 17/20 with hz
  set H : ℝ := (1 + z^2) / (1 - z^6) with hH
  set L : ℝ := 1 / (1 - z^2) with hL
  set r1 := 3*e/8 with hr1
  have z0 : 0 ≤ z := by norm_num [hz]
  have z1 : z < 1 := by norm_num [hz]
  set low := F.filter (fun w => odds w ≤ r1)
  set high := F.filter (fun w => ¬ odds w ≤ r1)
  have split : (F.card : ℝ) = low.card + high.card := by
    rw [← Finset.card_filter_add_card_filter_not (fun w => odds w ≤ r1)]; push_cast; rfl
  -- many inverse odd steps
  have hi : (high.card : ℝ) ≤ ((r1:ℝ) + 3) / 2 * (1723/1000)^e := by
    have := high_card e (r1+1) high (fun w hw => by
      obtain ⟨hwF, o⟩ := Finset.mem_filter.mp hw
      exact ⟨(hF w hwF).1, (hF w hwF).2.2, by omega⟩)
    calc (high.card : ℝ) ≤ 2^e * (2/3)^(r1+1) * ((((r1+1 : ℕ) : ℝ) + 2) / 2) := this
      _ ≤ (1723/1000)^e * ((((r1+1 : ℕ) : ℝ) + 2) / 2) :=
          mul_le_mul_of_nonneg_right (high_rate e) (by positivity)
      _ = ((r1:ℝ) + 3) / 2 * (1723/1000)^e := by push_cast; ring
  -- few inverse odd steps
  have lo : (low.card : ℝ) * z^e ≤ L * H^r1 / (H - 1) := by
    have H1 : 1 < H := by norm_num [hH, hz]
    have sum_eq : (low.card : ℝ) * z^e = ∑ w ∈ low, z^(dbls w) := by
      rw [Finset.sum_congr rfl (fun w hw => by
        rw [(hF w (Finset.mem_filter.mp hw).1).2.2]), Finset.sum_const, nsmul_eq_mul]
    rw [sum_eq, ← Finset.sum_fiberwise_of_maps_to (g := odds) (t := Finset.range (r1+1))
      (fun w hw => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hw).2))]
    rw [Finset.sum_range_succ']
    have zero : ∑ w ∈ low.filter (fun w => odds w = 0), z^(dbls w) = 0 := by
      apply Finset.sum_eq_zero
      intro w hw
      obtain ⟨hwl, o⟩ := Finset.mem_filter.mp hw
      have := (head_facts (hF w (Finset.mem_filter.mp hwl).1).2.1).2.1
      omega
    rw [zero, add_zero]
    calc ∑ i ∈ Finset.range r1, ∑ w ∈ low.filter (fun w => odds w = i + 1), z^(dbls w)
        ≤ ∑ i ∈ Finset.range r1, L * H^i := by
          apply Finset.sum_le_sum
          intro i _
          apply rec_sum z0 z1 i
          intro w hw
          obtain ⟨hwl, o⟩ := Finset.mem_filter.mp hw
          obtain ⟨hwF, -⟩ := Finset.mem_filter.mp hwl
          exact ⟨(hF w hwF).1, (hF w hwF).2.1, o⟩
      _ = L * ((H^r1 - 1) / (H - 1)) := by rw [← Finset.mul_sum, geom_sum_eq H1.ne']
      _ ≤ L * H^r1 / (H - 1) := by
          rw [mul_div_assoc]
          apply mul_le_mul_of_nonneg_left _ (by norm_num [hL, hz])
          apply div_le_div_of_nonneg_right _ (by linarith)
          linarith
  have lo' : (low.card : ℝ) ≤ L / (H - 1) * (1723/1000)^e := by
    have ze : 0 < z^e := by positivity
    have H1 : 1 < H := by norm_num [hH, hz]
    have rate := low_rate e
    rw [← hz, ← hH, ← hr1] at rate
    calc (low.card : ℝ) = (low.card * z^e) / z^e := by field_simp
      _ ≤ (L * H^r1 / (H - 1)) / z^e := div_le_div_of_nonneg_right lo ze.le
      _ = L / (H - 1) * (H^r1 / z^e) := by ring
      _ ≤ L / (H - 1) * (1723/1000)^e := by
          apply mul_le_mul_of_nonneg_left rate
          apply div_nonneg (by norm_num [hL, hz]); linarith
  have c : L / (H - 1) ≤ 3 := by norm_num [hL, hH, hz]
  have r1e : (r1 : ℝ) ≤ e := by exact_mod_cast (show r1 ≤ e by omega)
  have X0 : (0:ℝ) ≤ (1723/1000)^e := by positivity
  rw [split]
  nlinarith

/-- **Sub-2 growth.** The number `R_e` of valid `NegativePrefix.Path` records with `e` doubles
    ending in an inverse odd step satisfies `R_e ≤ (e+10) (1723/1000)^e`. -/
theorem growth (e : ℕ) :
    (Nat.card {w : List Bool // w.head? = some false ∧ ∃ u, Path w e u} : ℝ) ≤
      (e + 10) * (1723/1000)^e := by
  set S : Set (List Bool) := {w | w.head? = some false ∧ ∃ u, Path w e u}
  have memS : ∀ w ∈ S, Valid w ∧ w.head? = some false ∧ dbls w = e := by
    intro w ⟨h, u, p⟩
    obtain ⟨v, d, -⟩ := path_iff.mp p
    exact ⟨v, h, d.symm⟩
  have inj : Set.InjOn val S := fun x hx y hy eq => val_inj (memS x hx).1 (memS y hy).1 eq
  have img : (val '' S).Finite := by
    apply (Set.finite_Icc 1 (2^e)).subset
    rintro n ⟨w, hw, rfl⟩
    obtain ⟨h, u, p⟩ := hw
    obtain ⟨v, d, rfl⟩ := path_iff.mp p
    have b := bounds p
    exact ⟨b.1, b.2⟩
  have fin : S.Finite := Set.Finite.of_finite_image img inj
  have card : Nat.card {w : List Bool // w.head? = some false ∧ ∃ u, Path w e u} =
      fin.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card S fin]; exact Nat.card_coe_set_eq S
  rw [card]
  exact finset_bound e fin.toFinset (fun w hw => memS w ((Set.Finite.mem_toFinset fin).mp hw))


end CollatzConjecture.NegativePrefixGrowth
