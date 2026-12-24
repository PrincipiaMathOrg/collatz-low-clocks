import Collatz.Community.Ledger.B09ForkGraph

/-! One bounded power identity replaces branching over possible values.
The coefficient ring may have zero divisors or nilpotents. -/
namespace CollatzConjecture.B09PowerCut
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {V R : Type*} [Fintype V] [CommRing R]

def Blocks (x : V → R) (a b : V) : Prop :=
  ∀ f : V → Prop, f a → ¬f b →
    ∃ i j k l : V, ¬(f i ↔ f j) ∧ ¬(f k ↔ f l) ∧
      (x i - x j) * (x k - x l) = 0

theorem power {x : V → R} {a b : V} (h : Blocks x a b)
    (n : ℕ) (size : Fintype.card V ≤ n) : (x a - x b)^n = 0 := by
  classical
  let S := fun p : R => Finset.univ.image (fun v => p*x v)
  let d := x a - x b
  suffices strong : ∀ m : ℕ, ∀ p : R, (S p).card ≤ m → p*d^m = 0 by
    have s : (S 1).card ≤ n := Finset.card_image_le.trans (by simpa using size)
    simpa only [one_mul] using strong n 1 s
  intro m
  induction m with
  | zero =>
    intro p hp
    have pos : 0 < (S p).card :=
      Finset.card_pos.mpr ⟨p*x a, Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩
    omega
  | succ m ih =>
    intro p hp
    by_contra bad
    let f := fun v : V => p*x v*d^m = p*x a*d^m
    have fb : ¬ f b := by
      intro hb
      apply bad
      change p*x b*d^m = p*x a*d^m at hb
      rw [pow_succ]
      unfold d at *
      linear_combination -hb
    obtain ⟨i,j,k,l,ij,kl,z⟩ := h f rfl fb
    let e := x i - x j
    have ne : p*x k ≠ p*x l := by
      intro he
      apply kl
      unfold f
      rw [he]
    have eq : e*(p*x k) = e*(p*x l) := by
      apply sub_eq_zero.mp
      unfold e
      linear_combination p*z
    have strict : ((S p).image (fun u => e*u)).card < (S p).card := by
      refine lt_of_le_of_ne Finset.card_image_le ?_
      intro he
      have inj := Finset.card_image_iff.mp he
      exact ne (inj (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)
        (Finset.mem_image.mpr ⟨l,Finset.mem_univ _,rfl⟩) eq)
    have imgs : (S p).image (fun u => e*u) = S (e*p) := by
      unfold S
      rw [Finset.image_image]
      simp only [Function.comp_def,mul_assoc]
    rw [imgs] at strict
    have zero := ih (e*p) (by omega)
    apply ij
    have same : p*x i*d^m = p*x j*d^m := by
      unfold e at zero
      linear_combination zero
    unfold f
    rw [same]

theorem quartic {x : V → R} {a b : V} (h : Blocks x a b)
    (size : Fintype.card V ≤ 4) : (x a - x b)^4 = 0 := power h 4 size

theorem equality {x : V → ℤ} {a b : V} (h : Blocks x a b) : x a = x b := by
  by_contra hne
  exact pow_ne_zero _ (sub_ne_zero.mpr hne) (power h _ le_rfl)

end CollatzConjecture.B09PowerCut
