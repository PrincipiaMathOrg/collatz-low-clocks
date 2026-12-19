import Collatz.Ledger.MixedResiduesMore

/-! # A finite basis for high ternary scaling on odd units

The two unit laws at 19 and 35 imply every law from 35 on. For every
fixed N ≥ 35 the laws at 10 through 34 together with the law at N
are equivalent to every law from 10 on. Each use of a scaling law
retains its positive, odd and ternary-unit guards.
-/

namespace CollatzConjecture.TriplingFiniteHighScalingBasis

/-- Ternary scaling at an actual positive odd ternary unit. -/
def Scale (P : ℕ → Prop) (j : ℕ) : Prop :=
  ∀ u : ℕ, 0 < u → Odd u → ¬ 3 ∣ u → (P (3^j * u) ↔ P u)

private def grade (P : ℕ → Prop) (u K : ℕ) : Prop := P (1 + 2^K * u)

variable {P : ℕ → Prop} (hp : ∀ n : ℕ, P n ↔ P (shortcutStep n))

include hp

private theorem iterate_label (m x : ℕ) : P x ↔ P (shortcutStep^[m] x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact (hp x).trans (ih _)

private theorem turn (v : ℕ) : P (1 + 4*v) ↔ P (1 + 3*v) := by
  have first : shortcutStep (1 + 4*v) = 2 + 6*v := by
    rw [shortcutStep, ite_eq_right (by rw [Nat.even_iff]; omega)]
    omega
  have second : shortcutStep (2 + 6*v) = 1 + 3*v := by
    rw [shortcutStep, ite_eq_left (by rw [Nat.even_iff]; omega)]
    omega
  have h₁ := hp (1+4*v)
  have h₂ := hp (2+6*v)
  rw [first] at h₁
  rw [second] at h₂
  exact h₁.trans h₂

/-- All presentations with H+2E fixed have the same label. -/
private theorem mixed_grade (H E u : ℕ) :
    P (1 + 2^H * 3^E * u) ↔ grade P u (H + 2*E) := by
  induction E generalizing H with
  | zero => simp [grade]
  | succ e ih =>
    have source : 1 + 2^H * 3^(e+1) * u = 1 + 3*(2^H * 3^e * u) := by
      rw [pow_succ]; ring
    have target : 1 + 4*(2^H * 3^e * u) = 1 + 2^(H+2) * 3^e * u := by
      rw [pow_add]; ring
    rw [source, show H + 2*(e+1) = H+2 + 2*e by omega]
    exact (turn hp _).symm.trans (by rw [target]; exact ih (H+2))

private theorem raw_grade (j u : ℕ) (odd : Odd u) :
    P (3^j * u) ↔ grade P u (2*(j+1)) := by
  let n := 3^j * u
  have odd_n : Odd n := ((by decide : Odd (3:ℕ)).pow).mul odd
  have hn := Nat.odd_iff.mp odd_n
  have a : shortcutStep n = (3*n+1)/2 := by
    rw [shortcutStep, ite_eq_right (by rw [Nat.even_iff]; omega)]
  have b : shortcutStep (3*n+1) = (3*n+1)/2 := by
    rw [shortcutStep, ite_eq_left (by rw [Nat.even_iff]; omega)]
  have shape : 3*n+1 = 1 + 3^(j+1)*u := by dsimp [n]; rw [pow_succ]; ring
  calc
    P n ↔ P (shortcutStep n) := hp n
    _ ↔ P (3*n+1) := by rw [a, ← b]; exact (hp _).symm
    _ ↔ grade P u (2*(j+1)) := by
      rw [shape]
      simpa only [pow_zero, one_mul, zero_add] using mixed_grade hp 0 (j+1) u

omit hp

private def Clock (j m o : ℕ) : Prop :=
  shortcutStep^[m] (3^j) = 1 ∧ shortcutSlope m (3^j) = 3^o

set_option maxRecDepth 8000 in
private theorem clock10 : Clock 10 89 46 := by unfold Clock; decide +kernel

set_option maxRecDepth 8000 in
private theorem clock19 : Clock 19 70 25 := by unfold Clock; decide +kernel

set_option maxRecDepth 8000 in
private theorem clock35 : Clock 35 303 156 := by unfold Clock; decide +kernel

include hp

/-- Choose E=1 and H=m+t, so the input to the raw law is always 1 mod 3.
At the inclusive boundary t=0 the ordinary affine endpoint is still exact. -/
private theorem clock_edge {j m o d : ℕ} (clock : Clock j m o) (hm : 0 < m)
    (balance : m+d = 2*(j+o)) (law : Scale P j) (u K : ℕ) (hK : m+2 ≤ K) :
    grade P u K ↔ grade P u (K+d) := by
  let t := K - (m+2)
  let X := 1 + 2^(m+t) * 3 * u
  have hX : 0 < X := by dsimp [X]; omega
  have oddX : Odd X := by
    obtain ⟨l, hl⟩ : ∃ l : ℕ, m+t=l+1 := ⟨m+t-1, by omega⟩
    dsimp only [X]
    rw [hl, pow_succ]
    exact ⟨2^l * 3 * u, by ring⟩
  have unitX : ¬ 3 ∣ X := by
    intro ⟨v, hv⟩
    have h : X = 1 + 3*(2^(m+t)*u) := by dsimp only [X]; ring
    omega
  have src : (m+t)+2*1=K := by dsimp [t]; omega
  have dst : t+2*(1+j+o)=K+d := by dsimp [t]; omega
  have start := (mixed_grade hp (m+t) 1 u).symm
  rw [src, pow_one] at start
  have stop := mixed_grade hp t (1+j+o) u
  rw [dst] at stop
  have shape : 3^j * X = 3^j + 2^m * (2^t * 3^(j+1)*u) := by
    dsimp only [X]; rw [pow_add, pow_succ]; ring
  have endpoint : shortcutStep^[m] (3^j * X) = 1 + 2^t * 3^(1+j+o) * u := by
    rw [shape, shortcutIterate_add_pow, clock.1, clock.2]
    simp only [pow_add, pow_one]
    ring
  have path := iterate_label hp m (3^j*X)
  rw [endpoint] at path
  exact start.trans ((law X hX oddX unitX).symm.trans (path.trans stop))

omit hp

/-- Repeating a forward grade shift always stays above its lower bound. -/
private theorem repeat_edge {A : ℕ → Prop} {c d : ℕ}
    (edge : ∀ k, c ≤ k → (A k ↔ A (k+d))) (n k : ℕ) (hk : c ≤ k) :
    A k ↔ A (k+d*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact ih.trans (edge _ (by omega))

/-- If n*d is one more than a multiple of 18, two forward paths meet,
one from k and one from k+1. Raising both by 18*c clears the second cutoff. -/
private theorem connected {A : ℕ → Prop} {c d : ℕ}
    (base : ∀ k, 72 ≤ k → (A k ↔ A (k+18))) (edge : ∀ k, c ≤ k → (A k ↔ A (k+d)))
    (n l : ℕ) (identity : d*n = 18*l+1) (K : ℕ) (hK : 72 ≤ K) : A K ↔ A 72 := by
  have next : ∀ k, 72 ≤ k → (A k ↔ A (k+1)) := by
    intro k hk
    have raise := repeat_edge base c k hk
    have forward := repeat_edge edge n (k+18*c) (by omega)
    have meet := repeat_edge base (c+l) (k+1) (by omega)
    have same : k+18*c+d*n = k+1+18*(c+l) := by rw [identity]; omega
    rw [same] at forward
    exact raise.trans (forward.trans meet.symm)
  have path := repeat_edge next (K-72) 72 (by decide)
  rwa [one_mul, Nat.add_sub_of_le hK, iff_comm] at path

include hp

private theorem tail_from_anchor (N : ℕ) (hN : 35 ≤ N) (anchor : Scale P N)
    (conn : ∀ u K, 72 ≤ K → (grade P u K ↔ grade P u 72)) :
    ∀ j : ℕ, 35 ≤ j → Scale P j := by
  intro j hj u hu odd unit
  have left := (raw_grade hp j u odd).trans (conn u (2*(j+1)) (by omega))
  have right := (raw_grade hp N u odd).trans (conn u (2*(N+1)) (by omega))
  exact left.trans (right.symm.trans (anchor u hu odd unit))

/-- The two scaling laws at 19 and 35 imply every scaling law from 35 on. -/
theorem tail_of_19_35 (s19 : Scale P 19) (s35 : Scale P 35) :
    ∀ j : ℕ, 35 ≤ j → Scale P j := by
  apply tail_from_anchor hp 35 (by decide) s35
  intro u K hK
  exact connected
    (clock_edge hp (d:=18) clock19 (by decide) (by decide) s19 u)
    (clock_edge hp (d:=79) clock35 (by decide) (by decide) s35 u)
    13 57 (by decide) K hK

/-- Each N ≥ 35 gives a finite basis for the entire unit scaling premise. -/
theorem high_iff_finite (N : ℕ) (hN : 35 ≤ N) :
    (∀ j : ℕ, 10 ≤ j → Scale P j) ↔
      ((∀ j : ℕ, 10 ≤ j ∧ j ≤ 34 → Scale P j) ∧ Scale P N) := by
  constructor
  · intro high
    exact ⟨fun j hj => high j hj.1, high N (by omega)⟩
  · rintro ⟨lower, anchor⟩ j hj
    by_cases small : j ≤ 34
    · exact lower j ⟨hj, small⟩
    · apply tail_from_anchor hp N hN anchor _ j (by omega)
      intro u K hK
      exact connected
        (clock_edge hp (d:=18) clock19 (by decide) (by decide) (lower 19 (by decide)) u)
        (clock_edge hp (d:=23) clock10 (by decide) (by decide) (lower 10 (by decide)) u)
        11 14 (by decide) K hK

#print axioms tail_of_19_35
#print axioms high_iff_finite

end CollatzConjecture.TriplingFiniteHighScalingBasis
