import Collatz.Community.Ledger.Row314CostedPointed
import Collatz.Community.Ledger.AffineContactOddGap
import Collatz.Community.Ledger.ShortcutBasics

/-! # k16a owner line: Guard, never special, never Six, and a price-free owner-Merge checker

Part lean-5b96dbc7f9b7. Row (2,16), line k16a (n-63130fc1c1, n-d4e26e6154):
buyer `B(s) = 684301911093010 + 9130086859014144 s` (t = 306 + 4096 s on
`2220226801426 + 2229025112064 t`), owner parent `O(s) = 88001788978 + 1174136684544 s`
(t = 306 + 4096 s on `285522994 + 286654464 t`). The owner node is
`h(s) = 305561767 + 4076863488 s`: `parent h(s) = O(s)` and `h(s) % 8 = 7`.

* `guard`, `not_special`, `not_six`: for every `s`, Guard holds and neither the special
  class nor `Row314CompSixCuts.Six` applies ("Guard all s, Six/special never").
* `ok r`: the owner class `s ≡ r mod 2^25` has both arms equal at clock 54 with odd counts
  differing by 2 (checked after the shared 29-step prefix `owner_prefix`); then
  `Merged (parent h(s))` for every `s` in the class (`merged_of_ok`), so the owner is `Paid`
  at every weight and `Row314CostedPointed.Residual` fails there.
* `buyerOpen r`: the buyer class `s ≡ r mod 2^25` is not Merged at clock 59 by the same
  affine test (the class is open for buyer-Merge at depth 25); `buyer_merged_of_not_open`
  gives the converse meaning. -/

namespace CollatzConjecture.K16aOwnerMerge

open Row314CommonRank (parent Guard Paid)
open OriginalPaidRayResidual (Merged)
open ThreeGradeLadder (oddc)

def ownerH (s : ℕ) : ℕ := 305561767 + 4076863488 * s

theorem parent_ownerH (s : ℕ) : parent (ownerH s) = 88001788978 + 1174136684544 * s := by
  unfold parent ownerH; ring

theorem ownerH_mod8 (s : ℕ) : ownerH s % 8 = 7 := by unfold ownerH; omega

theorem not_special (s : ℕ) : ownerH s % 32768 ≠ 20871 := by unfold ownerH; omega

theorem not_six (s : ℕ) : ¬ Row314CompSixCuts.Six (ownerH s) := by
  rintro ⟨t, e|e|e|e|e|e⟩ <;> unfold ownerH at e <;> omega

/-- Guard (`Row314SeedContraction.Live314`) holds at every owner node. -/
theorem guard (s : ℕ) : Guard (ownerH s) := by
  rintro (own|comp|⟨g,w,eq,_⟩)
  · obtain ⟨c, hc⟩ := own; unfold ownerH at hc; omega
  · obtain ⟨c, hc⟩ := comp; unfold ownerH at hc; omega
  · have dvd : (4194304:ℕ) ∣ 4^(g+11)*w := by
      apply dvd_mul_of_dvd_left _ w
      change (4:ℕ)^11 ∣ 4^(g+11)
      exact Nat.pow_dvd_pow 4 (by omega)
    obtain ⟨z,hz⟩ := dvd
    rw [hz] at eq
    unfold Row314SeedContraction.parent ownerH at eq
    omega

/-- Branch-free shortcut step (kernel-friendly). -/
def S (x : ℕ) : ℕ := x / 2 + (x % 2) * (x + 1)

theorem S_eq : S = shortcutStep :=
  eq_shortcutStep_of_mod_two fun n => by
    unfold S
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [ite_cond_eq_true _ _ (eq_true h), h]; ring
    · rw [ite_cond_eq_false _ _ (eq_false (by omega)), h]; omega

/-- Two arms walked together for `k` shortcut steps; the test at the end is equal values and
`a + p = b + q` for the accumulated odd counts. -/
def walk (p q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, x, y, a, b => x == y && a + p == b + q
  | k+1, x, y, a, b => walk p q k (S x) (S y) (a + x % 2) (b + y % 2)

theorem walk_spec (p q : ℕ) : ∀ k x y a b, walk p q k x y a b = true →
    shortcutStep^[k] x = shortcutStep^[k] y ∧ a + oddc k x + p = b + oddc k y + q
  | 0, x, y, a, b, h => by
      simp only [walk, Bool.and_eq_true, beq_iff_eq] at h
      have ex : oddc 0 x = 0 := rfl
      have ey : oddc 0 y = 0 := rfl
      exact ⟨h.1, by rw [ex, ey]; omega⟩
  | k+1, x, y, a, b, h => by
      have ih := walk_spec p q k _ _ _ _ h
      rw [S_eq] at ih
      refine ⟨by simpa only [Function.iterate_succ_apply] using ih.1, ?_⟩
      have ex : oddc (k+1) x = (if x % 2 = 1 then 1 else 0) + oddc k (shortcutStep x) := rfl
      have ey : oddc (k+1) y = (if y % 2 = 1 then 1 else 0) + oddc k (shortcutStep y) := rfl
      have px : (if x % 2 = 1 then 1 else 0) = x % 2 := by split <;> omega
      have py : (if y % 2 = 1 then 1 else 0) = y % 2 := by split <;> omega
      rw [ex, ey, px, py]
      omega

/-- The shared prefixes: 29 steps on both owner arms, 34 on both buyer arms. -/
theorem owner_prefix :
    shortcutStep^[29] 88001788978 = 29037248 ∧ oddc 29 88001788978 = 11 ∧
    shortcutStep^[29] 792016100801 = 21168152567 ∧ oddc 29 792016100801 = 15 := by
  decide +kernel

theorem buyer_prefix :
    shortcutStep^[34] 684301911093010 = 15431583219868 ∧ oddc 34 684301911093010 = 18 ∧
    shortcutStep^[34] 6158717199837089 = 5143861073290 ∧ oddc 34 6158717199837089 = 15 := by
  decide +kernel

/-- Owner class `s ≡ r mod 2^25`: after the shared 29-step prefix, the arms
`29037248 + 3^18 r` and `21168152567 + 3^24 r` meet after 25 more steps with tail odd counts
differing by 6 (so the whole arms meet at clock 54 with odd counts differing by 2). -/
def ok (r : ℕ) : Bool := walk 0 6 25 (29037248 + 387420489*r) (21168152567 + 282429536481*r) 0 0

/-- Buyer class `s ≡ r mod 2^25`: the same test at clock 34 + 25 = 59 fails. -/
def buyerOpen (r : ℕ) : Bool :=
  !(walk 1 0 25 (15431583219868 + 205891132094649*r) (5143861073290 + 68630377364883*r) 0 0)

/-- The certificate condition for one residue. -/
def good (r : ℕ) : Bool := decide (r < 2^25) && ok r && buyerOpen r

theorem merged_of_ok {r : ℕ} (h : ok r = true) (n : ℕ) :
    Merged (parent (ownerH (r + 2^25*n))) := by
  obtain ⟨eq, cnt⟩ := walk_spec 0 6 _ _ _ _ _ h
  obtain ⟨px, cx, py, cy⟩ := owner_prefix
  refine ⟨25 + 29, ?_⟩
  rw [parent_ownerH]
  have e1 : 88001788978 + 1174136684544 * (r + 2^25*n) =
      88001788978 + 2^29*(2187*(r + 2^25*n)) := by ring
  have e2 : 9*(88001788978 + 1174136684544 * (r + 2^25*n)) - 1 =
      792016100801 + 2^29*(19683*(r + 2^25*n)) := by omega
  rw [e2, e1, Function.iterate_add_apply, Function.iterate_add_apply,
    AffineContactOddGap.iter_affine, AffineContactOddGap.iter_affine, px, cx, py, cy]
  have f1 : 29037248 + 3^11*(2187*(r + 2^25*n)) =
      (29037248 + 387420489*r) + 2^25*(387420489*n) := by ring
  have f2 : 21168152567 + 3^15*(19683*(r + 2^25*n)) =
      (21168152567 + 282429536481*r) + 2^25*(282429536481*n) := by ring
  rw [f1, f2, AffineContactOddGap.iter_affine, AffineContactOddGap.iter_affine, eq]
  have c : oddc 25 (29037248 + 387420489*r) = oddc 25 (21168152567 + 282429536481*r) + 6 := by
    omega
  rw [c, pow_add]; ring

/-- Meaning of `buyerOpen`: when it fails, the buyer class is Merged. -/
theorem buyer_merged_of_not_open {r : ℕ} (h : buyerOpen r = false) (n : ℕ) :
    Merged (684301911093010 + 9130086859014144 * (r + 2^25*n)) := by
  have h' : walk 1 0 25 (15431583219868 + 205891132094649*r) (5143861073290 + 68630377364883*r)
      0 0 = true := by simpa [buyerOpen] using h
  obtain ⟨eq, cnt⟩ := walk_spec 1 0 _ _ _ _ _ h'
  obtain ⟨px, cx, py, cy⟩ := buyer_prefix
  refine ⟨25 + 34, ?_⟩
  have e1 : 684301911093010 + 9130086859014144 * (r + 2^25*n) =
      684301911093010 + 2^34*(531441*(r + 2^25*n)) := by ring
  have e2 : 9*(684301911093010 + 9130086859014144 * (r + 2^25*n)) - 1 =
      6158717199837089 + 2^34*(4782969*(r + 2^25*n)) := by omega
  rw [e2, e1, Function.iterate_add_apply, Function.iterate_add_apply,
    AffineContactOddGap.iter_affine, AffineContactOddGap.iter_affine, px, cx, py, cy]
  have f1 : 15431583219868 + 3^18*(531441*(r + 2^25*n)) =
      (15431583219868 + 205891132094649*r) + 2^25*(205891132094649*n) := by ring
  have f2 : 5143861073290 + 3^15*(4782969*(r + 2^25*n)) =
      (5143861073290 + 68630377364883*r) + 2^25*(68630377364883*n) := by ring
  rw [f1, f2, AffineContactOddGap.iter_affine, AffineContactOddGap.iter_affine, eq]
  have c : oddc 25 (5143861073290 + 68630377364883*r) =
      oddc 25 (15431583219868 + 205891132094649*r) + 1 := by omega
  rw [c, pow_add]; ring

/-- On a certified class the owner is Paid at every weight. -/
theorem paid_of_ok {r : ℕ} (h : ok r = true) (W : ℕ → ℕ) (n : ℕ) :
    Paid W (ownerH (r + 2^25*n)) := Or.inl (merged_of_ok h n)

/-- Hence `Row314CostedPointed.Residual` fails at the owner of every certified class. -/
theorem not_residual_of_ok {r : ℕ} (h : ok r = true) {s0 : ℕ} {fee : ℕ → ℕ}
    {F Keep Extra : ℕ → Prop} (n : ℕ) :
    ¬ Row314CostedPointed.Residual s0 fee F Keep Extra (ownerH (r + 2^25*n)) :=
  fun res => res.2.2.2.1 (paid_of_ok h _ n)

theorem ok_of_good {r : ℕ} (h : good r = true) : ok r = true := by
  simp only [good, Bool.and_eq_true] at h; exact h.1.2

theorem lt_of_good {r : ℕ} (h : good r = true) : r < 2^25 := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1

theorem buyerOpen_of_good {r : ℕ} (h : good r = true) : buyerOpen r = true := by
  simp only [good, Bool.and_eq_true] at h; exact h.2

/-- Strictly increasing, checked as a Bool. -/
def incr : List ℕ → Bool
  | a :: b :: t => decide (a < b) && incr (b :: t)
  | _ => true

theorem incr_tail {a : ℕ} {l : List ℕ} (h : incr (a :: l) = true) : incr l = true := by
  cases l with
  | nil => rfl
  | cons b t =>
    simp only [incr, Bool.and_eq_true] at h
    exact h.2

theorem incr_lt : ∀ (l : List ℕ) (a : ℕ), incr (a :: l) = true → ∀ x ∈ l, a < x
  | [], _, _, x, hx => by simp at hx
  | b :: t, a, h, x, hx => by
      simp only [incr, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1
      · exact Nat.lt_trans h.1 (incr_lt t b h.2 x hx)

theorem nodup_of_incr : ∀ {l : List ℕ}, incr l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => List.nodup_cons.mpr
      ⟨fun hm => Nat.lt_irrefl a (incr_lt l a h a hm), nodup_of_incr (incr_tail h)⟩

/-- A residue list with every member good gives the owner statement on each class. -/
theorem owner_of_mem {L : List ℕ} (hL : L.all good = true) {s : ℕ} (hs : s % 2^25 ∈ L) :
    (∀ W, Paid W (ownerH s)) ∧ Guard (ownerH s) ∧ ¬ Row314CompSixCuts.Six (ownerH s) ∧
      ownerH s % 32768 ≠ 20871 := by
  have g := List.all_eq_true.mp hL _ hs
  have e : s = s % 2^25 + 2^25 * (s / 2^25) := (Nat.mod_add_div s _).symm
  refine ⟨fun W => ?_, guard s, not_six s, not_special s⟩
  rw [e]; exact paid_of_ok (ok_of_good g) W _

example : good 131 = true := by decide +kernel

#print axioms guard
#print axioms not_six
#print axioms merged_of_ok
#print axioms owner_of_mem
#print axioms buyer_merged_of_not_open
end CollatzConjecture.K16aOwnerMerge
