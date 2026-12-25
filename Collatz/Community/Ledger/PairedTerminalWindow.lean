import Collatz.Community.Ledger.InversePhaseSynchronization

/-! Paired source and terminal windows. The horizon of the terminal test
is independent of the binary width of the original interval. The cap
is a universal window inequality, with no distributional assumption.
Uses Anton's affine translation and Chat 4's phase bound. Chat 8. -/
namespace CollatzConjecture.PairedTerminalWindow
open Function Q5InversePrefix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000

private theorem odds_step (n h : ℕ) : odds n (h+1) =
    if Even (shortcutStep^[h] n) then odds n h else odds n h + 1 := by
  rw [odds]

theorem odds_add (n h i : ℕ) :
    odds n (h+i) = odds n h + odds (shortcutStep^[h] n) i := by
  induction i with
  | zero => simp [odds]
  | succ i ih =>
    rw [← Nat.add_assoc, odds_step n (h+i), ih, odds_step _ i]
    rw [show shortcutStep^[h+i] n = shortcutStep^[i] (shortcutStep^[h] n) by
      rw [Nat.add_comm h i, iterate_add_apply]]
    split <;> omega

theorem slope_count (n h : ℕ) : shortcutSlope h n = 3^(odds n h) := by
  induction h generalizing n with
  | zero => simp [shortcutSlope,odds]
  | succ h ih =>
    rw [shortcutSlope, ih, show h+1=1+h by omega, odds_add, pow_add]
    simp only [odds,iterate_zero_apply,iterate_one]
    by_cases he : Even n <;> simp [he]

theorem odds_periodic (r d t i : ℕ) (hi : i ≤ d) :
    odds (r+2^d*t) i = odds r i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hp : (2:ℕ)^(i+1) ∣ 2^d := pow_dvd_pow 2 hi
    obtain ⟨a,ha⟩ := hp
    have hs : shortcutStep^[i] (r+2^d*t) =
        shortcutStep^[i] r + 2*(shortcutSlope i r*(a*t)) := by
      rw [show 2^d*t=2^i*(2*(a*t)) by rw [ha,pow_succ]; ring,
        shortcutIterate_add_pow]
      ring
    have he : Even (shortcutStep^[i] (r+2^d*t)) ↔ Even (shortcutStep^[i] r) := by
      rw [hs,Nat.even_iff,Nat.even_iff]
      omega
    rw [odds_step _ i,odds_step r i,ih (by omega)]
    simp only [he]

theorem odds_residue (x i d : ℕ) (hi : i ≤ d) :
    odds x i = odds (x%2^d) i := by
  have ht := odds_periodic (x%2^d) d (x/2^d) i hi
  rwa [Nat.mod_add_div] at ht

/-- Even when h+i exceeds the number of bits of n, a cheap terminal
parity prefix forces a meeting. Only the binary residue of T^h n is used. -/
theorem terminal_descent (n h d i : ℕ) (hn : 2048 ≤ n) (hi : i ≤ d)
    (hc : 6145^(odds n h + odds ((shortcutStep^[h] n)%2^d) i) <
      2^(h+i) * 2048^(odds n h + odds ((shortcutStep^[h] n)%2^d) i)) :
    MeetsSmaller n := by
  by_contra hno
  rw [← odds_residue _ _ _ hi, ← odds_add] at hc
  obtain ⟨hp,hb⟩ := phase_bound n (h+i) hn hno
  have hg := Nat.mul_lt_mul_of_pos_right hc (show 0 < n by omega)
  have hs : shortcutStep^[h+i] n < n := Nat.lt_of_mul_lt_mul_left (hb.trans_lt hg)
  exact hno (via_target n _ (h+i) 0 hp hs rfl)

theorem shift_exists (A M z : ℕ) (hM : 0 < M) (hc : Nat.Coprime M A) :
    ∃ s < M, A*s ≡ z [MOD M] := by
  let f : Fin M → Fin M := fun u => ⟨A*u.val%M,Nat.mod_lt _ hM⟩
  have hinj : Injective f := by
    intro i j hij
    have he : A*i.val ≡ A*j.val [MOD M] := congrArg Fin.val hij
    have he' := Nat.ModEq.cancel_left_of_coprime hc he
    apply Fin.ext
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using he'
  obtain ⟨s,hs⟩ := Finite.surjective_of_injective hinj ⟨z%M,Nat.mod_lt _ hM⟩
  exact ⟨s.val,s.isLt,congrArg Fin.val hs⟩

/-- Both origins are fixed once per prefix. No maximization per start. -/
theorem paired_shifts (r h a d : ℕ) :
    ∃ u < 3^a, ∃ s < 2^d, ∀ t : ℕ,
      (r+2^h*t)%3^a = (2^h*(u+t))%3^a ∧
      (shortcutStep^[h] (r+2^h*t))%2^d = (3^(odds r h)*(s+t))%2^d := by
  have h3 : Nat.Coprime (3^a) (2^h) :=
    ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  have h2 : Nat.Coprime (2^d) (3^(odds r h)) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  obtain ⟨u,hu,hu'⟩ := shift_exists _ _ r (by positivity : 0 < (3:ℕ)^a) h3
  obtain ⟨s,hs,hs'⟩ := shift_exists _ _ (shortcutStep^[h] r)
    (by positivity : 0 < (2:ℕ)^d) h2
  refine ⟨u,hu,s,hs,?_⟩
  intro t
  constructor
  · rw [Nat.mul_add]
    exact hu'.symm.add_right _
  · rw [shortcutIterate_add_pow, slope_count, Nat.mul_add]
    exact hs'.symm.add_right _

noncomputable def window (S I : ℕ → Prop) (h k a d L u s : ℕ) : Finset ℕ :=
  (Finset.range L).filter fun t =>
    S ((2^h*(u+t))%3^a) ∧ I ((3^k*(s+t))%2^d)

noncomputable def fiber (r h L : ℕ) : Finset ℕ :=
  (Finset.range (2^h*L)).filter fun n =>
    n%2^h=r ∧ 2048 ≤ n ∧ ¬MeetsSmaller n

/-- A bound on the worst simultaneous window bounds the actual number
of nonmergers in a binary fiber. S and I are arbitrary necessary tests. -/
theorem paired_cap (S I : ℕ → Prop) (r h a d L C : ℕ)
    (hs : ∀ n ∈ fiber r h L, S (n%3^a))
    (hi : ∀ n ∈ fiber r h L, I ((shortcutStep^[h] n)%2^d))
    (hcap : ∀ u < 3^a, ∀ s < 2^d, (window S I h (odds r h) a d L u s).card ≤ C) :
    (fiber r h L).card ≤ C := by
  obtain ⟨u,hu,s,hs',he⟩ := paired_shifts r h a d
  apply le_trans _ (hcap u hu s hs')
  have repr : ∀ n ∈ fiber r h L, r + 2^h * (n/2^h) = n := by
    intro n hn
    have hm := (Finset.mem_filter.mp hn).2.1
    exact hm ▸ Nat.mod_add_div n (2^h)
  apply Finset.card_le_card_of_injOn (fun n : ℕ => n/2^h)
  · intro n hn
    have hn' : n < 2^h*L := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    have hrepr := repr n hn
    have ht : n/2^h < L := by
      by_contra! hg
      have hh := Nat.mul_le_mul_left (2^h) hg
      omega
    obtain ⟨he1,he2⟩ := he (n/2^h)
    rw [hrepr] at he1 he2
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr ht,he1 ▸ hs n hn,he2 ▸ hi n hn⟩
  · intro x hx y hy hxy
    change x/2^h=y/2^h at hxy
    have heq := repr x hx
    rw [hxy,repr y hy] at heq
    exact heq.symm

#print axioms terminal_descent
#print axioms paired_shifts
#print axioms paired_cap
end CollatzConjecture.PairedTerminalWindow
