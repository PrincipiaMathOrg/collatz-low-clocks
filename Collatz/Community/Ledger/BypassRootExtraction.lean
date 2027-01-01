import Collatz.Community.Ledger.ExitBranchAntichain
import Collatz.Ledger.BasinDensityBridge

/-! # Finite extraction of `m/8` disjoint bypass roots below `384 N`

Part `lean-b26c5ad96c47` (Last Exit route, n-0c100ce90f). Let `l, b` be positive odd units, `l` reaching `b`, `b`
not periodic. Let `F ⊆ [1, N]` be finite, every member reaching `b` and missing `l`. `bypass_roots` gives a finset
`A` of positive odd units `≤ 384 N` with `|F| ≤ 8 |A|`. Every `v ∈ A` reaches `b` and misses `l`, and `l` does not
reach `v`. Members of `A` have pairwise disjoint predecessor sets.

Proof, following n-0c100ce90f:
1. **Marks.** Write `x = 2^a u`, `u` odd. The mark is `u` if `3 ∤ u`. Otherwise it is the sibling `4u+1`, or `16u+5`
   when `4u+1 = l`. Both siblings pass through `3u+1` with only even states before it. The mark is an odd unit that
   reaches `b` and misses `l`, and `2^a·mark ≤ 18x`. A fiber of `x ↦ (mark, a)` has at most two elements (`back`).
2. **Candidates.** For a mark `y` with largest recorded exponent `A_y`, take `v = (2^e y − 1)/3` for `1 ≤ e ≤ A_y+6`,
   `2^e y ≡ 1 (mod 3)`, `2^e y ≢ 1 (mod 9)`. Each such `v` is a positive odd unit with `3v+1 = 2^e y`, and
   `v ≤ 384N`. Their number `c_y` satisfies `4 c_y ≥ A_y + 5` (`count_qual`; periodic in `e mod 6`, checked by
   `decide` on the residues). Hence `|F| + 8|S₀| ≤ 8|D|`.
3. **Pruning.** `ExitBranchAntichain.select_disjoint_parents` with `S = S₀ ∪ {l}`. A mark minimizing the hitting
   time of `b` sees no candidate; otherwise `b` would be periodic or a smaller time would exist. So at most `|S₀|`
   elements of `S` are active, and `|A| ≥ |D| − |S₀|`. -/

namespace CollatzConjecture.BypassRootExtraction
open Function ExitBranchAntichain

/-! ## Orbit facts -/

theorem halve_iter {a i : ℕ} (u : ℕ) (hi : i ≤ a) : collatzStep^[i] (2^a*u) = 2^(a-i)*u := by
  rw [show 2^a*u = 2^i*(2^(a-i)*u) by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hi]]
  exact iterate_collatzStep_two_pow_mul _ _

theorem through_reach {s w c b : ℕ} (hs : ¬Even s) (h : 3*s+1 = 2^c*w) (hw : reachesTarget b w) :
    reachesTarget b s := by
  obtain ⟨i, hi⟩ := hw
  exact ⟨i + (c+1), by rw [iterate_add_apply, iterate_collatzStep_of_odd_affine hs h, hi]⟩

theorem through_avoid {s w c l : ℕ} (hs : ¬Even s) (h : 3*s+1 = 2^c*w) (hl : Odd l) (hsl : s ≠ l)
    (hw : ¬reachesTarget l w) : ¬reachesTarget l s := by
  rintro ⟨j, hj⟩
  rcases j with _ | j
  · exact hsl hj
  by_cases hjc : j < c
  · have h1 : collatzStep^[j+1] s = 2^(c-j)*w := by
      rw [iterate_succ_apply, show collatzStep s = 3*s+1 from ite_eq_right hs, h, halve_iter w hjc.le]
    rw [h1] at hj
    have hev : Even (2^(c-j)*w) := (Nat.even_pow.mpr ⟨even_two, by omega⟩).mul_right w
    rw [hj] at hev
    exact (Nat.not_even_iff_odd.mpr hl) hev
  · apply hw
    refine ⟨j - c, ?_⟩
    rw [← iterate_collatzStep_of_odd_affine hs h, ← iterate_add_apply, show j - c + (c+1) = j+1 by omega]
    exact hj

theorem succ_reach {b u : ℕ} (hu : ¬Even u) (hub : reachesTarget b u) (hne : u ≠ b) :
    reachesTarget b (3*u+1) := by
  obtain ⟨i, hi⟩ := hub
  rcases i with _ | i
  · exact (hne hi).elim
  · exact ⟨i, by rw [← hi, iterate_succ_apply, show collatzStep u = 3*u+1 from ite_eq_right hu]⟩

theorem succ_avoid {l u : ℕ} (hu : ¬Even u) (hul : ¬reachesTarget l u) : ¬reachesTarget l (3*u+1) := by
  rintro ⟨j, hj⟩
  exact hul ⟨j+1, by rw [iterate_succ_apply, show collatzStep u = 3*u+1 from ite_eq_right hu, hj]⟩

/-! ## Two-adic decomposition and marks -/

theorem decomp_exists (x : ℕ) : ∃ k m : ℕ, (x ≠ 0 → Odd m ∧ x = 2^k*m) := by
  by_cases hx : x = 0
  · exact ⟨0, 0, fun h => (h hx).elim⟩
  · obtain ⟨k, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd hx
    exact ⟨k, m, fun _ => ⟨hm, he⟩⟩

noncomputable def twoExp (x : ℕ) : ℕ := (decomp_exists x).choose
noncomputable def oddPart (x : ℕ) : ℕ := (decomp_exists x).choose_spec.choose

theorem decomp {x : ℕ} (hx : x ≠ 0) : Odd (oddPart x) ∧ x = 2^(twoExp x) * oddPart x :=
  (decomp_exists x).choose_spec.choose_spec hx

theorem oddPart_reach {b l x : ℕ} (hb : Odd b) (hx : x ≠ 0) (hxb : reachesTarget b x)
    (hxl : ¬reachesTarget l x) : reachesTarget b (oddPart x) ∧ ¬reachesTarget l (oddPart x) := by
  obtain ⟨hu, he⟩ := decomp hx
  generalize twoExp x = a at he
  generalize oddPart x = u at hu he ⊢
  subst he
  have hxu : collatzStep^[a] (2^a*u) = u := iterate_collatzStep_two_pow_mul u a
  refine ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ := hxb
    by_cases hia : a ≤ i
    · refine ⟨i - a, ?_⟩
      rw [← hxu, ← iterate_add_apply, Nat.sub_add_cancel hia, hi]
    · exfalso
      rw [halve_iter u (by omega : i ≤ a)] at hi
      have hev : Even (2^(a-i)*u) := (Nat.even_pow.mpr ⟨even_two, by omega⟩).mul_right u
      rw [hi] at hev
      exact (Nat.not_even_iff_odd.mpr hb) hev
  · rintro ⟨j, hj⟩
    exact hxl ⟨j + a, by rw [iterate_add_apply, hxu, hj]⟩

/-- The odd unit marking a start. -/
noncomputable def mark (l x : ℕ) : ℕ :=
  if oddPart x % 3 ≠ 0 then oddPart x else if 4*oddPart x+1 ≠ l then 4*oddPart x+1 else 16*oddPart x+5

/-- The other odd part that can carry a given mark. -/
def back (y : ℕ) : ℕ := if y % 3 = 1 then (y-1)/4 else (y-5)/16

theorem mark_spec {b l x : ℕ} (hb : Odd b) (hb3 : b % 3 ≠ 0) (hl : Odd l) (hx : x ≠ 0)
    (hxb : reachesTarget b x) (hxl : ¬reachesTarget l x) :
    Odd (mark l x) ∧ mark l x % 3 ≠ 0 ∧ reachesTarget b (mark l x) ∧ ¬reachesTarget l (mark l x) ∧
      2^(twoExp x) * mark l x ≤ 18*x ∧
      (x = 2^(twoExp x) * mark l x ∨ x = 2^(twoExp x) * back (mark l x)) := by
  obtain ⟨hub, hul⟩ := oddPart_reach hb hx hxb hxl
  obtain ⟨hu, he⟩ := decomp hx
  unfold mark
  generalize twoExp x = a at he ⊢
  generalize oddPart x = u at hu he hub hul ⊢
  subst he
  have hue : ¬Even u := Nat.not_even_iff_odd.mpr hu
  obtain ⟨w, rfl⟩ := hu
  split_ifs with h1 h2
  · exact ⟨⟨w, rfl⟩, h1, hub, hul, by omega, Or.inl rfl⟩
  · have hne : 2*w+1 ≠ b := by rintro rfl; exact hb3 (by omega)
    have hr := succ_reach hue hub hne
    have ha := succ_avoid hue hul
    have hs : ¬Even (4*(2*w+1)+1) := by rw [Nat.not_even_iff_odd]; exact ⟨4*w+2, by ring⟩
    have hsw : 3*(4*(2*w+1)+1)+1 = 2^2*(3*(2*w+1)+1) := by ring
    refine ⟨⟨4*w+2, by ring⟩, by omega, through_reach hs hsw hr, through_avoid hs hsw hl h2 ha, ?_, ?_⟩
    · have : 4*(2*w+1)+1 ≤ 18*(2*w+1) := by omega
      calc 2^a*(4*(2*w+1)+1) ≤ 2^a*(18*(2*w+1)) := Nat.mul_le_mul_left _ this
        _ = 18*(2^a*(2*w+1)) := by ring
    · right
      unfold back
      rw [if_pos (by omega), show (4*(2*w+1)+1-1)/4 = 2*w+1 by omega]
  · have h2' : 4*(2*w+1)+1 = l := by omega
    have hne : 2*w+1 ≠ b := by rintro rfl; exact hb3 (by omega)
    have hr := succ_reach hue hub hne
    have ha := succ_avoid hue hul
    have hs : ¬Even (16*(2*w+1)+5) := by rw [Nat.not_even_iff_odd]; exact ⟨16*w+10, by ring⟩
    have hsw : 3*(16*(2*w+1)+5)+1 = 2^4*(3*(2*w+1)+1) := by ring
    have hsl : 16*(2*w+1)+5 ≠ l := by omega
    refine ⟨⟨16*w+10, by ring⟩, by omega, through_reach hs hsw hr, through_avoid hs hsw hl hsl ha, ?_, ?_⟩
    · have : 16*(2*w+1)+5 ≤ 18*(2*w+1) := by omega
      calc 2^a*(16*(2*w+1)+5) ≤ 2^a*(18*(2*w+1)) := Nat.mul_le_mul_left _ this
        _ = 18*(2^a*(2*w+1)) := by ring
    · right
      unfold back
      rw [if_neg (by omega), show (16*(2*w+1)+5-5)/16 = 2*w+1 by omega]

/-! ## Candidate exponents -/

/-- `e ≥ 1`, `2^e y ≡ 1 (mod 3)` and `2^e y ≢ 1 (mod 9)`. -/
def Qual (y e : ℕ) : Prop := 1 ≤ e ∧ 2^e*y % 3 = 1 ∧ 2^e*y % 9 ≠ 1

instance (y : ℕ) : DecidablePred (Qual y) := fun e => by unfold Qual; infer_instance

def qtab (r s : ℕ) : Bool := (2^s*r % 9) % 3 == 1 && (2^s*r % 9) != 1

theorem pow_mod_nine (e : ℕ) : 2^e % 9 = 2^(e%6) % 9 := by
  have h : (2^6)^(e/6) % 9 = 1 := by rw [Nat.pow_mod]; norm_num
  conv_lhs => rw [← Nat.mod_add_div e 6, pow_add, pow_mul]
  rw [Nat.mul_mod, h, mul_one, Nat.mod_mod]

theorem qual_iff (y e : ℕ) : Qual y e ↔ 1 ≤ e ∧ qtab (y%9) (e%6) = true := by
  have h9 : 2^e*y % 9 = 2^(e%6)*(y%9) % 9 := by
    rw [Nat.mul_mod, pow_mod_nine, Nat.mul_mod (2^(e%6)) (y%9), Nat.mod_mod]
  have h3 : 2^e*y % 3 = (2^e*y % 9) % 3 := (Nat.mod_mod_of_dvd _ (by norm_num)).symm
  unfold Qual qtab
  rw [h3, h9]
  simp [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]

def cnt (r n : ℕ) : ℕ := Nat.count (fun e => 1 ≤ e ∧ qtab r (e%6) = true) n

theorem count_eq_cnt (y n : ℕ) : Nat.count (Qual y) n = cnt (y%9) n := by
  unfold cnt
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  exact Finset.filter_congr (fun e _ => qual_iff y e)

theorem block : ∀ r < 9, r % 3 ≠ 0 → ∀ s < 6, Nat.count (fun k => qtab r ((s+k)%6) = true) 6 = 2 := by
  decide

theorem base : ∀ r < 9, r % 3 ≠ 0 → ∀ A < 6, A + 5 ≤ 4 * cnt r (A+7) := by
  unfold cnt; decide

theorem count_qual (y A : ℕ) (hy : y % 3 ≠ 0) : A + 5 ≤ 4 * Nat.count (Qual y) (A+7) := by
  rw [count_eq_cnt]
  have hr : y % 9 < 9 := Nat.mod_lt _ (by norm_num)
  have hr3 : y % 9 % 3 ≠ 0 := by rw [Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 9)]; exact hy
  generalize y % 9 = r at hr hr3
  induction A using Nat.strong_induction_on with
  | _ A ih =>
  by_cases hA : A < 6
  · exact base r hr hr3 A hA
  · obtain ⟨B, rfl⟩ : ∃ B, A = B + 6 := ⟨A - 6, by omega⟩
    have h1 := ih B (by omega)
    have h2 : cnt r (B + 6 + 7) = cnt r (B + 7) + 2 := by
      unfold cnt
      rw [show B + 6 + 7 = (B + 7) + 6 by omega, Nat.count_add]
      congr 1
      rw [← block r hr hr3 ((B+7)%6) (Nat.mod_lt _ (by norm_num)),
        Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
      congr 1
      apply Finset.filter_congr
      intro k _
      have hk : (B+7+k)%6 = ((B+7)%6+k)%6 := by omega
      constructor
      · rintro ⟨-, h⟩; rwa [hk] at h
      · intro h; exact ⟨by omega, by rwa [hk]⟩
    rw [h2]
    omega

theorem cand_eq {y e : ℕ} (h : Qual y e) : 3 * ((2^e*y - 1)/3) + 1 = 2^e*y := by
  obtain ⟨-, h3, -⟩ := h; omega

theorem cand_even {y e : ℕ} (h : Qual y e) : Even (2^e*y) :=
  (Nat.even_pow.mpr ⟨even_two, by have := h.1; omega⟩).mul_right y

theorem cand_odd {y e : ℕ} (h : Qual y e) : Odd ((2^e*y - 1)/3) := by
  obtain ⟨t, ht⟩ := cand_even h
  have h3 := h.2.1
  exact ⟨(2^e*y - 1)/3/2, by omega⟩

theorem cand_pos {y e : ℕ} (h : Qual y e) : 0 < (2^e*y - 1)/3 := by
  obtain ⟨t, ht⟩ := cand_even h
  have h3 := h.2.1
  omega

theorem cand_unit {y e : ℕ} (h : Qual y e) : (2^e*y - 1)/3 % 3 ≠ 0 := by
  obtain ⟨-, h3, h9⟩ := h; omega

theorem two_pow_odd_inj {y y' e e' : ℕ} (hy : Odd y) (hy' : Odd y') (h : 2^e*y = 2^e'*y') :
    e = e' ∧ y = y' := by
  have key : ∀ {e e' y y' : ℕ}, Odd y → e < e' → 2^e*y ≠ 2^e'*y' := by
    intro e e' y y' hy hlt heq
    have hp : 2^e' = 2^e * 2^(e'-e) := by rw [← pow_add, Nat.add_sub_of_le hlt.le]
    rw [hp, mul_assoc] at heq
    have hc := Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num) e) heq
    have hev : Even (2^(e'-e)*y') := (Nat.even_pow.mpr ⟨even_two, by omega⟩).mul_right y'
    rw [← hc] at hev
    exact (Nat.not_even_iff_odd.mpr hy) hev
  rcases lt_trichotomy e e' with hlt | rfl | hgt
  · exact (key hy hlt h).elim
  · exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num) e) h⟩
  · exact (key hy' hgt h.symm).elim

theorem cand_inj {y y' e e' : ℕ} (hy : Odd y) (hy' : Odd y') (he : Qual y e) (he' : Qual y' e')
    (h : (2^e*y - 1)/3 = (2^e'*y' - 1)/3) : y = y' ∧ e = e' := by
  have h1 := cand_eq he
  have h2 := cand_eq he'
  rw [h] at h1
  obtain ⟨a, c⟩ := two_pow_odd_inj hy hy' (h1.symm.trans h2)
  exact ⟨c, a⟩

/-! ## Hitting times -/

noncomputable def hitTime (b y : ℕ) : ℕ := by
  classical exact if h : reachesTarget b y then Nat.find h else 0

theorem hitTime_spec {b y : ℕ} (h : reachesTarget b y) : collatzStep^[hitTime b y] y = b := by
  unfold hitTime; rw [dif_pos h]; exact Nat.find_spec h

theorem hitTime_le {b y m : ℕ} (h : reachesTarget b y) (hm : collatzStep^[m] y = b) : hitTime b y ≤ m := by
  unfold hitTime; rw [dif_pos h]; exact Nat.find_min' h hm

/-! ## The extraction -/

theorem bypass_roots (l b N : ℕ) (hl : 0 < l ∧ Odd l ∧ l % 3 ≠ 0) (hb : 0 < b ∧ Odd b ∧ b % 3 ≠ 0)
    (hlb : reachesTarget b l) (hnp : ∀ j, 0 < j → collatzStep^[j] b ≠ b) (hN : 1 ≤ N)
    (F : Finset ℕ) (hF : F ⊆ Finset.Icc 1 N) (hFb : ∀ x ∈ F, reachesTarget b x ∧ ¬reachesTarget l x) :
    ∃ A : Finset ℕ, (∀ v ∈ A, 0 < v ∧ Odd v ∧ v % 3 ≠ 0 ∧ v ≤ 384*N) ∧ F.card ≤ 8*A.card ∧
      (∀ v ∈ A, reachesTarget b v ∧ ¬reachesTarget l v ∧ ¬reachesTarget v l) ∧
      ∀ x ∈ A, ∀ y ∈ A, ∀ n, reachesTarget x n → reachesTarget y n → x = y := by
  classical
  obtain ⟨-, hbo, hb3⟩ := hb
  obtain ⟨-, hlo, -⟩ := hl
  have hx0 : ∀ x ∈ F, x ≠ 0 := fun x hx => by have := Finset.mem_Icc.mp (hF hx); omega
  have hxN : ∀ x ∈ F, x ≤ N := fun x hx => (Finset.mem_Icc.mp (hF hx)).2
  have hM := fun x (hx : x ∈ F) => mark_spec hbo hb3 hlo (hx0 x hx) (hFb x hx).1 (hFb x hx).2
  -- marks and exponents
  set f : ℕ → ℕ × ℕ := fun x => (mark l x, twoExp x) with hf
  set P := F.image f with hP
  set S0 := P.image Prod.fst with hS0def
  set Amax : ℕ → ℕ := fun y => (P.filter (fun p => p.1 = y)).sup Prod.snd with hAmax
  have hS0 : ∀ y ∈ S0, ∃ x ∈ F, mark l x = y ∧ twoExp x = Amax y := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    have hne : (P.filter (fun q => q.1 = p.1)).Nonempty := ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    obtain ⟨q, hq, hqe⟩ := Finset.exists_mem_eq_sup _ hne Prod.snd
    obtain ⟨hqP, hq1⟩ := Finset.mem_filter.mp hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hqP
    exact ⟨x, hx, hq1, hqe.symm⟩
  have hSu : ∀ y ∈ S0, Odd y ∧ y % 3 ≠ 0 ∧ reachesTarget b y ∧ ¬reachesTarget l y ∧
      2^(Amax y) * y ≤ 18*N := by
    intro y hy
    obtain ⟨x, hx, rfl, hA⟩ := hS0 y hy
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := hM x hx
    refine ⟨h1, h2, h3, h4, ?_⟩
    rw [← hA]
    exact le_trans h5 (by have := hxN x hx; omega)
  -- |F| ≤ 2 |P|
  have hFP : F.card ≤ 2 * P.card := by
    apply Finset.card_le_mul_card_image F 2
    intro p hp
    obtain ⟨x0, -, rfl⟩ := Finset.mem_image.mp hp
    calc (F.filter (fun x => f x = f x0)).card
        ≤ ({2^(twoExp x0) * mark l x0, 2^(twoExp x0) * back (mark l x0)} : Finset ℕ).card := by
          apply Finset.card_le_card
          intro x hx
          obtain ⟨hxF, hfx⟩ := Finset.mem_filter.mp hx
          have hm : mark l x = mark l x0 := congrArg Prod.fst hfx
          have ht : twoExp x = twoExp x0 := congrArg Prod.snd hfx
          obtain ⟨-, -, -, -, -, h6⟩ := hM x hxF
          rw [hm, ht] at h6
          rcases h6 with h | h <;> simp [h]
      _ ≤ 2 := Finset.card_le_two
  -- |P| ≤ Σ (A_y + 1)
  have hPS : P.card ≤ ∑ y ∈ S0, (Amax y + 1) := by
    calc P.card ≤ (S0.biUnion (fun y => (Finset.range (Amax y + 1)).image (fun a => (y, a)))).card := by
          apply Finset.card_le_card
          intro p hp
          rw [Finset.mem_biUnion]
          refine ⟨p.1, Finset.mem_image_of_mem _ hp, Finset.mem_image.mpr ⟨p.2, ?_, rfl⟩⟩
          rw [Finset.mem_range, Nat.lt_succ_iff]
          exact Finset.le_sup (f := Prod.snd) (Finset.mem_filter.mpr ⟨hp, rfl⟩)
      _ ≤ ∑ y ∈ S0, ((Finset.range (Amax y + 1)).image (fun a => (y, a))).card := Finset.card_biUnion_le
      _ ≤ ∑ y ∈ S0, (Amax y + 1) :=
          Finset.sum_le_sum fun y _ => Finset.card_image_le.trans (by simp)
  -- candidates
  set E : ℕ → Finset ℕ := fun y => (Finset.range (Amax y + 7)).filter (Qual y) with hE
  set D := S0.biUnion (fun y => (E y).image (fun e => (2^e*y - 1)/3)) with hD
  have hdis : (S0 : Set ℕ).PairwiseDisjoint (fun y => (E y).image (fun e => (2^e*y - 1)/3)) := by
    intro y hy y' hy' hne
    refine Finset.disjoint_left.mpr fun v hv hv' => hne ?_
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨e', he', hee⟩ := Finset.mem_image.mp hv'
    exact (cand_inj (hSu y hy).1 (hSu y' hy').1 (Finset.mem_filter.mp he).2
      (Finset.mem_filter.mp he').2 hee.symm).1
  have hDcard : D.card = ∑ y ∈ S0, (E y).card := by
    rw [hD, Finset.card_biUnion hdis]
    apply Finset.sum_congr rfl
    intro y hy
    apply Finset.card_image_of_injOn
    intro e he e' he' hee
    exact (cand_inj (hSu y hy).1 (hSu y hy).1 (Finset.mem_filter.mp he).2
      (Finset.mem_filter.mp he').2 hee).2
  have h4 : ∑ y ∈ S0, (Amax y + 1) + 4 * S0.card ≤ 4 * D.card := by
    calc ∑ y ∈ S0, (Amax y + 1) + 4 * S0.card = ∑ y ∈ S0, (Amax y + 1 + 4) := by
          rw [eq_comm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ y ∈ S0, 4 * (E y).card := Finset.sum_le_sum fun y hy => by
          have := count_qual y (Amax y) (hSu y hy).2.1
          rw [Nat.count_eq_card_filter_range] at this
          simp only [hE]
          omega
      _ = 4 * D.card := by rw [hDcard, Finset.mul_sum]
  -- pruning
  set S := insert l S0 with hS
  have hpar : ∀ v ∈ D, Odd v ∧ ∃ y ∈ S, ∃ k : ℕ, 3 * v + 1 = 2 ^ k * y := by
    intro v hv
    obtain ⟨y, hy, hvy⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hvy
    have hq := (Finset.mem_filter.mp he).2
    exact ⟨cand_odd hq, y, Finset.mem_insert_of_mem hy, e, cand_eq hq⟩
  obtain ⟨A, hAD, hcard, hvis, hdisj⟩ := select_disjoint_parents D S hpar
  have hact : (active D S).card ≤ S0.card := by
    rcases S0.eq_empty_or_nonempty with h0 | hne
    · have hD0 : D = ∅ := by rw [hD, h0, Finset.biUnion_empty]
      have : active D S = ∅ := by
        unfold active
        rw [hD0]
        simp
      rw [this, h0]
    · obtain ⟨ys, hys, hmin⟩ := Finset.exists_min_image S0 (hitTime b) hne
      have hnot : ys ∉ active D S := by
        intro hmem
        unfold active at hmem
        obtain ⟨-, v, hvD, i, hi⟩ := Finset.mem_filter.mp hmem
        obtain ⟨y', hy', hvy⟩ := Finset.mem_biUnion.mp hvD
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hvy
        have hq := (Finset.mem_filter.mp he).2
        have hstep : collatzStep^[e+1] ((2^e*y' - 1)/3) = y' :=
          iterate_collatzStep_of_odd_affine (Nat.not_even_iff_odd.mpr (cand_odd hq)) (cand_eq hq)
        have hn : collatzStep^[e+1+i] ys = y' := by rw [iterate_add_apply, hi, hstep]
        have hysb := (hSu ys hys).2.2.1
        have hy'b := (hSu y' hy').2.2.1
        have hbt : collatzStep^[hitTime b ys] ys = b := hitTime_spec hysb
        by_cases htn : e+1+i ≤ hitTime b ys
        · have h1 : collatzStep^[hitTime b ys - (e+1+i)] y' = b := by
            rw [← hn, ← iterate_add_apply, Nat.sub_add_cancel htn, hbt]
          have h2 := hitTime_le hy'b h1
          have := hmin y' hy'
          omega
        · have h1 : collatzStep^[e+1+i - hitTime b ys] b = y' := by
            have hc := congrArg (collatzStep^[e+1+i - hitTime b ys]) hbt
            rw [← hc, ← iterate_add_apply, Nat.sub_add_cancel (by omega), hn]
          apply hnp (hitTime b y' + (e+1+i - hitTime b ys)) (by omega)
          rw [iterate_add_apply, h1, hitTime_spec hy'b]
      have hsub : active D S ⊆ S.erase ys := fun a ha =>
        Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ ha), by unfold active at ha; exact Finset.filter_subset _ _ ha⟩
      calc (active D S).card ≤ (S.erase ys).card := Finset.card_le_card hsub
        _ = S.card - 1 := Finset.card_erase_of_mem (Finset.mem_insert_of_mem hys)
        _ ≤ S0.card := by
          have hS1 : S.card ≤ S0.card + 1 := Finset.card_insert_le l S0
          omega
  have hfin : F.card ≤ 8*A.card := by
    have e1 := hFP; have e2 := hPS; have e3 := h4; have e4 := hcard; have e5 := hact
    omega
  refine ⟨A, ?_, hfin, ?_, fun x hx y hy n h1 h2 => hdisj x hx y hy n h1 h2⟩
  · intro v hv
    obtain ⟨y, hy, hvy⟩ := Finset.mem_biUnion.mp (hAD hv)
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hvy
    obtain ⟨her, hq⟩ := Finset.mem_filter.mp he
    refine ⟨cand_pos hq, cand_odd hq, cand_unit hq, ?_⟩
    have hbound := (hSu y hy).2.2.2.2
    have he6 : e ≤ Amax y + 6 := by have := Finset.mem_range.mp her; omega
    have hpow : 2^e*y ≤ 64*(2^(Amax y)*y) := by
      calc 2^e*y ≤ 2^(Amax y + 6)*y := Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by norm_num) he6)
        _ = 64*(2^(Amax y)*y) := by rw [pow_add]; ring
    have := cand_eq hq
    omega
  · intro v hv
    have hvl : ¬reachesTarget v l := hvis v hv l (Finset.mem_insert_self l S0)
    obtain ⟨y, hy, hvy⟩ := Finset.mem_biUnion.mp (hAD hv)
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hvy
    have hq := (Finset.mem_filter.mp he).2
    have hs : ¬Even ((2^e*y - 1)/3) := Nat.not_even_iff_odd.mpr (cand_odd hq)
    have hne : (2^e*y - 1)/3 ≠ l := fun h => hvl ⟨0, h.symm⟩
    exact ⟨through_reach hs (cand_eq hq) (hSu y hy).2.2.1,
      through_avoid hs (cand_eq hq) hlo hne (hSu y hy).2.2.2.1, hvl⟩

end CollatzConjecture.BypassRootExtraction
