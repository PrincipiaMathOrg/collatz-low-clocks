import Mathlib

namespace CollatzConjecture.SuffixDefectTransfer

/-- First gap of a gap tuple (0 for the empty tuple). -/
def fg (x : List ℕ) : ℕ := x.head?.getD 0

/-- Second gap of a gap tuple (0 if the tuple has length `< 2`). -/
def sg (x : List ℕ) : ℕ := (x.tail).head?.getD 0

/-- Key of a tuple for the transfer grouping: the sum of the first two gaps
together with the tail after the first two gaps. -/
def keyOf (x : List ℕ) : ℕ × List ℕ := (fg x + sg x, x.drop 2)

theorem fg_cons (a : ℕ) (l : List ℕ) : fg (a :: l) = a := rfl

theorem sg_cons_cons (a b : ℕ) (l : List ℕ) : sg (a :: b :: l) = b := rfl

theorem keyOf_cons_cons (a b : ℕ) (l : List ℕ) :
    keyOf (a :: b :: l) = (a + b, l) := rfl

theorem exists_cons_cons {x : List ℕ} (hx : 2 ≤ x.length) :
    ∃ a b rest, x = a :: b :: rest := by
  cases x with
  | nil => simp only [List.length_nil] at hx; omega
  | cons a xs =>
    cases xs with
    | nil => simp only [List.length_cons, List.length_nil] at hx; omega
    | cons b rest => exact ⟨a, b, rest, rfl⟩

/-- Transfer counting identity (the `v + 1` preimages step of n-9d97c2b57f §1):
in a class `C` of gap tuples closed under moving mass between the first two
gaps (keeping every later partial sum fixed), the weighted count
`sum_x 1 / (1 + first + second)` equals the number of tuples with first gap
`0`. Grouping by `(first + second, tail)`, each fiber has exactly `v + 1`
elements, each contributing `1 / (v + 1)`. -/
theorem transfer_count {C : Finset (List ℕ)}
    (hlen : ∀ x ∈ C, 2 ≤ x.length)
    (hclosed : ∀ a b rest, a :: b :: rest ∈ C → ∀ t ≤ a + b,
      t :: (a + b - t) :: rest ∈ C) :
    ∑ x ∈ C, (1 : ℚ) / (1 + ((fg x + sg x : ℕ) : ℚ)) =
      ((C.filter (fun x => fg x = 0)).card : ℚ) := by
  have hfiber : ∀ k ∈ C.image keyOf,
      (∑ x ∈ C.filter (fun x => keyOf x = k),
        (1 : ℚ) / (1 + ((fg x + sg x : ℕ) : ℚ))) = 1 := by
    intro k hk
    obtain ⟨v, rest⟩ := k
    have hfiber_eq : C.filter (fun x => keyOf x = (v, rest)) =
        (Finset.range (v + 1)).image (fun t => t :: (v - t) :: rest) := by
      apply Finset.ext
      intro x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hxC, hkey⟩
        obtain ⟨a, b, rest', rfl⟩ := exists_cons_cons (hlen _ hxC)
        have h1 : a + b = v := congrArg Prod.fst hkey
        have h2 : rest' = rest := congrArg Prod.snd hkey
        refine ⟨a, by omega, ?_⟩
        rw [h2, show b = v - a by omega]
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨y, hyC, hkeyy⟩ := Finset.mem_image.mp hk
        obtain ⟨a, b, rest', rfl⟩ := exists_cons_cons (hlen _ hyC)
        have h1 : a + b = v := congrArg Prod.fst hkeyy
        have h2 : rest' = rest := congrArg Prod.snd hkeyy
        refine ⟨?_, ?_⟩
        · have hmem := hclosed a b rest' hyC t (by omega)
          rwa [h1, h2] at hmem
        · show (t + (v - t), rest) = (v, rest)
          congr 1
          omega
    rw [hfiber_eq]
    have hinj : Set.InjOn (fun t => t :: (v - t) :: rest) (Finset.range (v + 1)) := by
      intro t1 _ t2 _ h
      have h2 := congrArg fg h
      simpa [fg] using h2
    rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
    have hterm : ∀ t ∈ Finset.range (v + 1),
        (1 : ℚ) / (1 + ((fg (t :: (v - t) :: rest) + sg (t :: (v - t) :: rest) : ℕ) : ℚ))
          = (1 : ℚ) / (1 + (v : ℚ)) := by
      intro t ht
      have ht' : t ≤ v := by
        have := Finset.mem_range.mp ht
        omega
      have hsum : fg (t :: (v - t) :: rest) + sg (t :: (v - t) :: rest) = v := by
        show t + (v - t) = v
        omega
      rw [hsum]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    rw [add_comm ((v : ℚ)) (1 : ℚ),
      mul_one_div_cancel (show ((1 : ℚ) + (v : ℚ)) ≠ 0 by positivity)]
  calc ∑ x ∈ C, (1 : ℚ) / (1 + ((fg x + sg x : ℕ) : ℚ))
      = ∑ k ∈ C.image keyOf, ∑ x ∈ C.filter (fun x => keyOf x = k),
          (1 : ℚ) / (1 + ((fg x + sg x : ℕ) : ℚ)) :=
        (Finset.sum_fiberwise_of_maps_to
          (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩)
          (fun x => (1 : ℚ) / (1 + ((fg x + sg x : ℕ) : ℚ)))).symm
    _ = ∑ _k ∈ C.image keyOf, (1 : ℚ) := Finset.sum_congr rfl hfiber
    _ = ((C.image keyOf).card : ℚ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = ((C.filter (fun x => fg x = 0)).card : ℚ) := by
        congr 1
        have hset : C.filter (fun x => fg x = 0) =
            (C.image keyOf).image (fun k => 0 :: k.1 :: k.2) := by
          apply Finset.ext
          intro x
          simp only [Finset.mem_filter, Finset.mem_image, Prod.exists]
          constructor
          · rintro ⟨hxC, hfg⟩
            obtain ⟨a, b, rest, rfl⟩ := exists_cons_cons (hlen _ hxC)
            have ha : a = 0 := hfg
            refine ⟨a + b, rest, ⟨a :: b :: rest, hxC, rfl⟩, ?_⟩
            simp [ha]
          · rintro ⟨v, rest, ⟨y, hyC, hkey⟩, rfl⟩
            obtain ⟨a, b, rest', rfl⟩ := exists_cons_cons (hlen _ hyC)
            have h1 : a + b = v := congrArg Prod.fst hkey
            have h2 : rest' = rest := congrArg Prod.snd hkey
            refine ⟨?_, rfl⟩
            have hmem := hclosed a b rest' hyC 0 (Nat.zero_le _)
            simpa [h1, h2] using hmem
        rw [hset]
        apply Eq.symm
        apply Finset.card_image_of_injOn
        intro k1 _ k2 _ h
        obtain ⟨v1, r1⟩ := k1
        obtain ⟨v2, r2⟩ := k2
        simp only [List.cons.injEq] at h
        obtain ⟨_, hv, hr⟩ := h
        rw [hv, hr]

/-- Conditioning identity (first equality of n-9d97c2b57f §1, in abstract form):
if freezing the first gap to `u` in the suffix class `S` gives exactly the
shifted tail class `A` (every `u :: y` with `y ∈ A` lies in `S`, and every
`x ∈ S` with first gap `u` has tail in `A`), then the conditional counts
match those of `A`: `#{x ∈ S : first = u} = #A` and
`#{x ∈ S : first = u, second = 0} = #{y ∈ A : first = 0}`. The concrete
verification of these two interface facts for the stopped-type classes
`A_m(c)` (with the irrational barrier `βk + c`) is the remaining unproved
link; the counting consequences are proved here. -/
theorem conditional_card_eq {S A : Finset (List ℕ)} {u : ℕ}
    (hlenS : ∀ x ∈ S, fg x = u → x ≠ [])
    (h1 : ∀ y ∈ A, u :: y ∈ S)
    (h2 : ∀ x ∈ S, fg x = u → x.tail ∈ A) :
    (((S.filter (fun x => fg x = u)).card : ℚ) = (A.card : ℚ)) ∧
    (((S.filter (fun x => fg x = u ∧ sg x = 0)).card : ℚ) =
      ((A.filter (fun y => fg y = 0)).card : ℚ)) := by
  have hinjOn : ∀ (T : Finset (List ℕ)) (P : List ℕ → Prop) [DecidablePred P],
      (∀ x ∈ T.filter P, x ≠ []) →
      (∀ x ∈ T.filter P, fg x = u) →
      Set.InjOn (List.tail : List ℕ → List ℕ) (T.filter P : Set (List ℕ)) := by
    intro T P _ hne hhead x hx y hy h
    simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
    obtain ⟨a, l1, rfl⟩ : ∃ a l, x = a :: l := by
      cases x with
      | nil =>
        exact False.elim (hne [] (Finset.mem_filter.mpr ⟨hx.1, hx.2⟩) rfl)
      | cons a l => exact ⟨a, l, rfl⟩
    obtain ⟨b, l2, rfl⟩ : ∃ b l, y = b :: l := by
      cases y with
      | nil =>
        exact False.elim (hne [] (Finset.mem_filter.mpr ⟨hy.1, hy.2⟩) rfl)
      | cons b l => exact ⟨b, l, rfl⟩
    have ha : a = u := hhead _ (Finset.mem_filter.mpr ⟨hx.1, hx.2⟩)
    have hb : b = u := hhead _ (Finset.mem_filter.mpr ⟨hy.1, hy.2⟩)
    simp only [List.tail_cons] at h
    rw [ha, hb, h]
  constructor
  · have himg : (S.filter (fun x => fg x = u)).image List.tail = A := by
      apply Finset.ext
      intro y
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨hxS, hxfg⟩, rfl⟩
        exact h2 x hxS hxfg
      · intro hyA
        exact ⟨u :: y, ⟨h1 y hyA, rfl⟩, rfl⟩
    rw [← himg]
    congr 1
    apply Eq.symm
    apply Finset.card_image_of_injOn
    exact hinjOn S _
      (fun x hx => hlenS x (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
        (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2)
      (fun x hx => (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2)
  · have himg : (S.filter (fun x => fg x = u ∧ sg x = 0)).image List.tail =
        A.filter (fun y => fg y = 0) := by
      apply Finset.ext
      intro y
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨hxS, hxfg, hxsg⟩, rfl⟩
        exact ⟨h2 x hxS hxfg, hxsg⟩
      · rintro ⟨hyA, hyfg⟩
        exact ⟨u :: y, ⟨h1 y hyA, rfl, hyfg⟩, rfl⟩
    rw [← himg]
    congr 1
    apply Eq.symm
    apply Finset.card_image_of_injOn
    exact hinjOn S _
      (fun x hx => hlenS x (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
        (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2.1)
      (fun x hx => (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2.1)

/-- The two forms of `q_u` agree in cross-multiplied count form: the
conditional count of `g4 = 0` given `g3 = u` equals `(#A / #{g3 = u})` times
the transfer expectation `E[1 / (1 + g4 + g5)]` over the shifted tail class
`A`, i.e. `q_u = P_A(first gap = 0) = E_A[1 / (1 + v)]`. -/
theorem q_eq_expectation_form {S A : Finset (List ℕ)} {u : ℕ}
    (hlenA : ∀ y ∈ A, 2 ≤ y.length)
    (hclosedA : ∀ a b rest, a :: b :: rest ∈ A → ∀ t ≤ a + b,
      t :: (a + b - t) :: rest ∈ A)
    (h1 : ∀ y ∈ A, u :: y ∈ S)
    (h2 : ∀ x ∈ S, fg x = u → x.tail ∈ A)
    (hlenS : ∀ x ∈ S, fg x = u → x ≠ []) :
    ((S.filter (fun x => fg x = u ∧ sg x = 0)).card : ℚ) * (A.card : ℚ) =
      ((S.filter (fun x => fg x = u)).card : ℚ) *
        (∑ y ∈ A, (1 : ℚ) / (1 + ((fg y + sg y : ℕ) : ℚ))) := by
  obtain ⟨hcard1, hcard2⟩ := conditional_card_eq hlenS h1 h2
  have ht := transfer_count hlenA hclosedA
  rw [hcard2, hcard1, ht, mul_comm]

end CollatzConjecture.SuffixDefectTransfer

#print axioms CollatzConjecture.SuffixDefectTransfer.transfer_count
#print axioms CollatzConjecture.SuffixDefectTransfer.conditional_card_eq
#print axioms CollatzConjecture.SuffixDefectTransfer.q_eq_expectation_form
