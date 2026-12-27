import Collatz.Community.Ledger.RayLocalContraction

/-! Synchronous affine labels (intercept, actual odd slope).
An odd-side label disappears from the count exactly when its 3x+1 partner
is already present. The partners may lie in the same comparison component. -/
namespace CollatzConjecture.RayLabelDescent
open RayLocalContraction

abbrev Label := ℕ × ℕ
def partner (p : Label) : Label := (3*p.1+1,3*p.2)
def arg (b : Bool) (p : Label) := p.1 + b.toNat*p.2
def step (b : Bool) (p : Label) : Label :=
  if arg b p % 2 = 1 then ((3*arg b p+1)/2,3*p.2) else (arg b p/2,p.2)
abbrev loses (S : Finset Label) (b : Bool) (p : Label) :=
  arg b p % 2 = 1 ∧ partner p ∈ S

def atNat (p : Label) (t : ℕ) := p.1 + p.2*t
def shortcut (n : ℕ) := if n % 2 = 1 then (3*n+1)/2 else n/2

theorem eval_step (b : Bool) (p : Label) (t : ℕ) :
    atNat (step b p) t = shortcut (atNat p (b.toNat+2*t)) := by
  have he : atNat p (b.toNat+2*t) = arg b p + 2*(p.2*t) := by
    unfold atNat arg
    ring
  rw [he]
  unfold step shortcut
  split_ifs <;> simp only [atNat,mul_assoc] <;> omega

theorem collide (b : Bool) (p q : Label) :
    step b p = step b q ↔ p = q ∨
    (arg b p % 2 = 1 ∧ partner p = q) ∨
    (arg b q % 2 = 1 ∧ partner q = p) := by
  rcases p with ⟨a,s⟩
  rcases q with ⟨x,t⟩
  cases b <;> simp only [step,arg,partner,Bool.toNat_false,Bool.toNat_true,
    zero_mul,one_mul,Nat.add_zero] <;> split_ifs <;> simp only [Prod.mk.injEq] <;> omega

theorem exact_drop (b : Bool) (S : Finset Label) :
    (S.image (step b)).card + (S.filter (loses S b)).card = S.card := by
  let T := S.filter fun p => ¬ loses S b p
  have same : S.image (step b) = T.image (step b) := by
    apply Finset.Subset.antisymm
    · intro y hy
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
      by_cases h : loses S b p
      · refine Finset.mem_image.mpr ⟨partner p, Finset.mem_filter.mpr ⟨h.2,?_⟩,
          ((collide b p _).mpr (.inr (.inl ⟨h.1,rfl⟩))).symm⟩
        intro z
        have hz := z.1
        have he := h.1
        cases b <;> simp [arg,partner] at he hz <;> omega
      · exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,h⟩,rfl⟩
    · exact Finset.image_mono (step b) (Finset.filter_subset _ _)
  have inj : Set.InjOn (step b) T := by
    intro p hp q hq h
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hp
    obtain ⟨h₃,h₄⟩ := Finset.mem_filter.mp hq
    rcases (collide b p q).mp h with rfl | ⟨ho,rfl⟩ | ⟨ho,rfl⟩
    · rfl
    · exact (h₂ ⟨ho,h₃⟩).elim
    · exact (h₄ ⟨ho,h₁⟩).elim
  rw [same, Finset.card_image_iff.mpr inj, Nat.add_comm]
  exact Finset.card_filter_add_card_filter_not (s := S) (loses S b)

theorem both (S : Finset Label) (odd : ∀ p ∈ S, p.2 % 2 = 1) :
    (∀ b, (S.image (step b)).card < S.card) ↔
    (∀ i : ℕ, i < 2 → ∃ p ∈ S, p.1 % 2 = i ∧ partner p ∈ S) := by
  have iff' (b : Bool) : (S.image (step b)).card < S.card ↔
      ∃ p ∈ S, p.1 % 2 = 1-b.toNat ∧ partner p ∈ S := by
    have c := exact_drop b S
    rw [show (S.image (step b)).card < S.card ↔
        0 < (S.filter (loses S b)).card by omega,Finset.card_pos]
    constructor
    · rintro ⟨p,hp⟩
      obtain ⟨hm,ha,hq⟩ := Finset.mem_filter.mp hp
      refine ⟨p,hm,?_,hq⟩
      have := odd p hm
      cases b <;> simp [arg] at ha ⊢ <;> omega
    · rintro ⟨p,hm,ha,hq⟩
      refine ⟨p,Finset.mem_filter.mpr ⟨hm,?_,hq⟩⟩
      have := odd p hm
      cases b <;> simp [arg] at ha ⊢ <;> omega
  constructor
  · intro h i hi
    interval_cases i
    · exact (iff' true).mp (h true)
    · exact (iff' false).mp (h false)
  · exact fun h b => (iff' b).mpr (h _ (by omega))

variable {S : Type} {child : S → Bool → S} {paid : S → Bool} {goal guard : S → Prop}

/-- With either a bounded payment tree or both parities of partners at
every reachable unresolved node, the comparison holds at the root. -/
theorem settle (base : ∀ s, paid s = true → goal s)
    (combine : ∀ s, goal (child s false) → goal (child s true) → goal s)
    (labels : S → Finset Label) (h : ℕ)
    (check : ∀ s, guard s → 0 < live child paid h s →
      (∀ p ∈ labels s, p.2 % 2 = 1) ∧
      (∀ i : ℕ, i < 2 → ∃ p ∈ labels s, p.1 % 2 = i ∧ partner p ∈ labels s) ∧
      (∀ b, guard (child s b) ∧ labels (child s b) ⊆ (labels s).image (step b)))
    (s : S) (ok : guard s) : goal s := by
  suffices aux : ∀ n t, (labels t).card < n → guard t → goal t from
    aux _ s (Nat.lt_succ_self _) ok
  intro n
  induction n with
  | zero => intro t hn; omega
  | succ n ih =>
    intro t hn ht
    by_cases e : live child paid h t = 0
    · exact RayLocalContraction.zero base combine h t e
    obtain ⟨odd,pairs,sub⟩ := check t ht (by omega)
    have recChild (b : Bool) : goal (child t b) := by
      have lt := lt_of_le_of_lt (Finset.card_le_card (sub b).2)
        ((both (labels t) odd).mpr pairs b)
      exact ih _ (by omega) (sub b).1
    exact combine t (recChild false) (recChild true)

/-- Extending the horizon never revives an empty subtree. -/
theorem still_live (k h : ℕ) (s : S) (long : 0 < live child paid (k+h) s) :
    0 < live child paid h s := by
  induction h generalizing s with
  | zero =>
    cases e : paid s with
    | false => simp [live,e]
    | true => cases k <;> simp [live,e] at long
  | succ h ih =>
    cases e : paid s with
    | true => simp [live,e] at long
    | false =>
      rw [Nat.add_succ, live, ite_eq_right (by simp [e])] at long
      rw [live, ite_eq_right (by simp [e])]
      by_cases z : 0 < live child paid (k+h) (child s false)
      · exact Nat.add_pos_left (ih _ z) _
      · exact Nat.add_pos_right _ (ih (child s true) (by omega))

/-- If each bit loses at least c/(b+c) of its parent's labels at every
guarded state still live after h more bits, any surviving k+h prefix
requires at least ((b+c)/b)^k initial labels (cross-multiplied). -/
theorem survival (labels : S → Finset Label) (h b c : ℕ)
    (check : ∀ s, guard s → 0 < live child paid h s →
      (labels s).Nonempty ∧ ∀ i, guard (child s i) ∧
      labels (child s i) ⊆ (labels s).image (step i) ∧
      c * (labels s).card ≤ (b+c) * ((labels s).filter (loses (labels s) i)).card)
    (k : ℕ) (s : S) (ok : guard s) (long : 0 < live child paid (k+h) s) :
    (b+c)^k ≤ b^k * (labels s).card := by
  induction k generalizing s with
  | zero =>
    rw [Nat.zero_add] at long
    simpa using Finset.card_pos.mpr (check s ok long).1
  | succ k ih =>
    have hyp := (check s ok (still_live (k+1) h s long)).2
    obtain ⟨i,hi⟩ : ∃ i, 0 < live child paid (k+h) (child s i) := by
      rw [Nat.succ_add,live] at long
      split at long
      · omega
      by_cases e : 0 < live child paid (k+h) (child s false)
      · exact ⟨false,e⟩
      · exact ⟨true,by omega⟩
    obtain ⟨ok',sub,frac⟩ := hyp i
    have shrink : (b+c)*(labels (child s i)).card ≤ b*(labels s).card := by
      apply le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card sub))
      have eq := congrArg (fun n => (b+c)*n) (exact_drop i (labels s))
      rw [Nat.mul_add,Nat.add_mul b c (labels s).card] at eq
      omega
    calc
      _ = (b+c) * (b+c)^k := pow_succ' _ _
      _ ≤ (b+c) * (b^k*(labels (child s i)).card) :=
        Nat.mul_le_mul_left _ (ih _ ok' hi)
      _ = b^k * ((b+c)*(labels (child s i)).card) := Nat.mul_left_comm _ _ _
      _ ≤ b^k * (b*(labels s).card) := Nat.mul_le_mul_left _ shrink
      _ = _ := by rw [pow_succ, Nat.mul_assoc]

#print axioms survival
#print axioms eval_step
#print axioms collide
#print axioms exact_drop
#print axioms both
#print axioms settle
end CollatzConjecture.RayLabelDescent
