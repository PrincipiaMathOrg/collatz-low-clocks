import Collatz.Community.Ledger.EndpointCrowding

/-! A window budget smaller than the global maximum. Charge only the
possible excess above the chosen budget. The initial ternary test, the
binary terminal test and the aligned upper table are arbitrary. -/
namespace CollatzConjecture.ClippedWindowBound
open Function Finset Q5InversePrefix PairedTerminalWindow BatchedTerminalWindows EndpointCrowding
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000

private theorem block_sum (B m : ℕ) (hb : 0 < B) (f : ℕ → ℕ) :
    ∑ i ∈ range (B*m), f (i/B) = B * ∑ j ∈ range m, f j := by
  induction m with
  | zero => simp
  | succ m ih =>
    have eq : ∑ i ∈ range B, f ((B*m+i)/B) = ∑ _i ∈ range B, f m := by
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      have lo : m ≤ (B*m+i)/B :=
        (Nat.le_div_iff_mul_le hb).mpr (by rw [mul_comm m B]; omega)
      have up : (B*m+i)/B < m+1 :=
        (Nat.div_lt_iff_lt_mul hb).mpr (by rw [Nat.succ_mul,mul_comm m B]; omega)
      rw [show (B*m+i)/B=m by omega]
    rw [Nat.mul_succ, sum_range_add,ih,eq,sum_range_succ,mul_add]
    simp

/-- The table has M entries, each allowing B consecutive origins.
Neither trajectory counts nor any price tests are assumed in the proof. -/
theorem charge (S I : ℕ → Prop) (A : Finset ℕ) (h k L a d C Q B M : ℕ) (U : ℕ → ℕ)
    (hb : 0 < B) (hm : 2^d=B*M) (hq : 3^k ≤ 2^d*Q)
    (ha : ∀ r ∈ A, 0 < r ∧ r < 2^h ∧ odds r h = k ∧ (fiber r h L).Nonempty)
    (hS : ∀ r ∈ A, ∀ n ∈ fiber r h L, S (n%3^a))
    (hI : ∀ r ∈ A, ∀ n ∈ fiber r h L, I ((shortcutStep^[h] n)%2^d))
    (hu : ∀ j < M, ∀ u < 3^a, (window S I h k a d (L+B-1) u (B*j)).card ≤ U j) :
    ∑ r ∈ A, ((fiber r h L).card-C) ≤ Q * (B * ∑ j ∈ range M, (U j-C)) := by
  have h2 : Nat.Coprime (2^d) (3^k) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  have h3 : Nat.Coprime (3^a) (2^h) :=
    ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  obtain ⟨s,hs⟩ := Classical.axiomOfChoice (fun r : ℕ =>
    shift_exists _ _ (shortcutStep^[h] r) (by positivity : 0 < (2:ℕ)^d) h2)
  have bound : ∀ r ∈ A, (fiber r h L).card ≤ U (s r/B) := by
    intro r hr
    obtain ⟨u,_,hu'⟩ := shift_exists _ _ r (by positivity : 0 < (3:ℕ)^a) h3
    have hj : s r/B < M := by
      apply (Nat.div_lt_iff_lt_mul hb).mpr
      rw [mul_comm,←hm]
      exact (hs r).1
    obtain ⟨w,hw,hw'⟩ := inside S I h k a d L B u (B*(s r/B))
      (s r%B) (Nat.mod_lt _ hb)
    rw [Nat.div_add_mod] at hw'
    apply le_trans _ (hw'.trans (hu _ hj w hw))
    have repr : ∀ n ∈ fiber r h L, r+2^h*(n/2^h)=n := by
      intro n hn
      rw [← (mem_filter.mp hn).2.1,Nat.mod_add_div]
    apply card_le_card_of_injOn (fun n : ℕ => n/2^h)
    · intro n hn
      have hn' : n < 2^h*L := mem_range.mp (mem_filter.mp hn).1
      have ht : n/2^h < L := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
        (by rw [mul_comm]; exact hn')
      apply mem_filter.mpr
      refine ⟨mem_range.mpr ht,?_,?_⟩
      · have he : (2^h*(u+n/2^h))%3^a = n%3^a := by
          rw [Nat.mul_add]
          have he' := hu'.add_right (2^h*(n/2^h))
          rw [repr n hn] at he'
          exact he'
        rw [he]
        exact hS r hr n hn
      · have he : (3^k*(s r+n/2^h))%2^d = shortcutStep^[h] n % 2^d := by
          rw [Nat.mul_add]
          have hx := (hs r).2.add_right (3^k*(n/2^h))
          have hrep : shortcutStep^[h] r+3^k*(n/2^h)=shortcutStep^[h] n := by
            have g := congrArg (shortcutStep^[h]) (repr n hn)
            rw [shortcutIterate_add_pow,slope_count,(ha r hr).2.2.1] at g
            exact g
          rw [hrep] at hx
          exact hx
        rw [he]
        exact hI r hr n hn
    · intro x hx y hy eq
      change x/2^h = y/2^h at eq
      have e := repr x hx
      rw [eq,repr y hy] at e
      exact e.symm
  apply le_trans (excess A h k L d C Q s (fun x => U (x/B)) hq ha (fun r _ => hs r) bound)
  rw [hm]
  exact le_of_eq (congrArg (fun z : ℕ => Q*z) (block_sum B M hb (fun i => U i-C)))

#print axioms charge
end CollatzConjecture.ClippedWindowBound
