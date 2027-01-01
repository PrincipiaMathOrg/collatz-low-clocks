import Collatz.Community.Ledger.SparseBallotWords
import Collatz.Community.Ledger.TriplingFullHorizonBallotCensus

/-! The exact binary word and residue correspondence for the shortcut map. -/
namespace CollatzConjecture.SparseBallot

open Function

def shortcutWord : ℕ → ℕ → List Bool
  | 0, _ => []
  | n+1, x => decide (¬Even x)::shortcutWord n (shortcutStep x)

@[simp] theorem shortcutWord_length (n x : ℕ) : (shortcutWord n x).length=n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [shortcutWord,ih]

theorem shortcutWord_count (n x : ℕ) : (shortcutWord n x).count true=shortcutOddCount n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    by_cases even : Even x <;> simp [shortcutWord,shortcutOddCount,even,ih]

theorem shortcutWord_take {j n : ℕ} (h : j ≤ n) (x : ℕ) :
    (shortcutWord n x).take j=shortcutWord j x := by
  induction n generalizing j x with
  | zero =>
    have eq : j=0 := by omega
    subst j
    rfl
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [shortcutWord,List.take_succ_cons]
      rw [ih (by omega)]

private theorem split_modEq (x y m : ℕ) :
    x ≡ y [MOD 2*m] ↔ x%2=y%2 ∧ x/2 ≡ y/2 [MOD m] := by
  constructor
  · intro h
    change x%(2*m)=y%(2*m) at h
    have h₁ : x%(2*m)%2=y%(2*m)%2 := congrArg (·%2) h
    have h₂ : x%(2*m)/2=y%(2*m)/2 := congrArg (·/2) h
    exact ⟨by rwa [Nat.mod_mul_right_mod,Nat.mod_mul_right_mod] at h₁,
      by rwa [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self] at h₂⟩
  · rintro ⟨h₁,h₂⟩
    change x%(2*m)=y%(2*m)
    have ex := Nat.div_add_mod (x%(2*m)) 2
    have ey := Nat.div_add_mod (y%(2*m)) 2
    simp only [Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod] at ex ey
    exact ex.symm.trans (by rw [h₂,h₁,ey])

private theorem head_eq {x y : ℕ} :
    (decide (¬Even x):Bool)=decide (¬Even y) ↔ x%2=y%2 := by
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
      simp [Nat.even_iff,hx,hy]

private theorem step_shape (x : ℕ) :
    shortcutStep x=if x%2=0 then x/2 else 3*(x/2)+2 := by
  by_cases r : x%2=0
  · have even : Even x := Nat.even_iff.mpr r
    simp [shortcutStep,r,even]
  · have odd : ¬Even x := fun h => r (Nat.even_iff.mp h)
    simp [shortcutStep,r,odd]
    omega

private theorem step_modEq_iff {x y : ℕ} (n : ℕ) (h : x%2=y%2) :
    shortcutStep x ≡ shortcutStep y [MOD 2^n] ↔ x/2 ≡ y/2 [MOD 2^n] := by
  rw [step_shape x,step_shape y,h]
  by_cases r : y%2=0
  · simp [r]
  · simp only [ite_eq_right r]
    have cop : Nat.Coprime (2^n) 3 := (by decide : Nat.Coprime 2 3).pow_left n
    exact ⟨fun e => Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_right_cancel' 2 e),
      fun e => (e.mul_left 3).add_right 2⟩

theorem shortcutWord_eq_iff (n x y : ℕ) :
    shortcutWord n x=shortcutWord n y ↔ x ≡ y [MOD 2^n] := by
  induction n generalizing x y with
  | zero => simp [shortcutWord,Nat.ModEq,Nat.mod_one]
  | succ n ih =>
    simp only [shortcutWord,List.cons.injEq,head_eq,ih,pow_succ',split_modEq]
    exact ⟨fun ⟨hx,hs⟩ => ⟨hx,(step_modEq_iff n hx).mp hs⟩,
      fun ⟨hx,hs⟩ => ⟨hx,(step_modEq_iff n hx).mpr hs⟩⟩

theorem card_words (n : ℕ) : (words n).card=2^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    have eq := sum_words_succ (fun _ => 1) n
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at eq
    have step : (words (n+1)).card=(words n).card+(words n).card := by exact_mod_cast eq
    rw [step,ih,pow_succ,Nat.mul_two]

theorem shortcutWord_injOn (n : ℕ) : Set.InjOn (shortcutWord n) ↑(Finset.range (2^n)) := by
  intro x hx y hy eq
  exact ((shortcutWord_eq_iff n x y).mp eq).eq_of_lt_of_lt
    (Finset.mem_range.mp hx) (Finset.mem_range.mp hy)

theorem shortcutWord_exists (n : ℕ) (s : List Bool) (hl : s.length=n) :
    ∃ x < 2^n, shortcutWord n x=s := by
  have sub : (Finset.range (2^n)).image (shortcutWord n) ⊆ words n := by
    intro u hu
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hu
    simp
  have image : (Finset.range (2^n)).image (shortcutWord n)=words n :=
    Finset.eq_of_subset_of_card_le sub (by
      rw [Finset.card_image_of_injOn (shortcutWord_injOn n),Finset.card_range,card_words])
  have member : s ∈ words n := mem_words.mpr hl
  rw [←image] at member
  obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp member
  exact ⟨x,Finset.mem_range.mp hx,eq⟩

theorem shortcutWord_mod (n x : ℕ) :
    shortcutWord n (x%2^n)=shortcutWord n x :=
  (shortcutWord_eq_iff n _ _).mpr (by simp [Nat.ModEq])

#print axioms shortcutWord_eq_iff
#print axioms shortcutWord_exists

end CollatzConjecture.SparseBallot
