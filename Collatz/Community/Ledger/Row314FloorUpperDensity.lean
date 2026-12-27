import Collatz.Community.Ledger.Row314AdjacentDensity
import Collatz.Community.Ledger.Row314FloorTowerTransfer

namespace CollatzConjecture.Row314FloorUpperDensity

open Row314AdjacentMerger (Adjacent Sync after tower)
open Row314AdjacentDensity (badStarts)
open Row314SmallerTransfers (Meets)
open TriplingDensity (affineImage ZeroDensity)

private theorem sync_trans {a b c : ℕ} (ab : Sync a b) (bc : Sync b c) : Sync a c := by
  obtain ⟨i, ei⟩ := ab
  obtain ⟨j, ej⟩ := bc
  refine ⟨i+j, ?_⟩
  calc
    shortcutStep^[i+j] a = shortcutStep^[j] (shortcutStep^[i] a) := by
      rw [Nat.add_comm i j, Function.iterate_add_apply]
    _ = shortcutStep^[i+j] b := by
      rw [ei, Nat.add_comm i j, Function.iterate_add_apply]
    _ = shortcutStep^[i+j] c := by
      simp only [Function.iterate_add_apply, ej]

private theorem sync_upper (x : ℕ) (adj : Adjacent (4*x-1)) : Sync x (9*x-1) := by
  by_cases pos : 0 < x
  · exact (tower (g:=2) pos).mpr adj
  · have hz : x = 0 := by omega
    exact ⟨0, by simp [hz]⟩

/-- Two adjacent synchronizations give the upper contact for an arbitrary
lower contact, with the same clock gap as the lower contact. -/
theorem aligned_upper {b c m : ℕ} (lo : shortcutStep^[m] b = c)
    (ab : Adjacent (4*b-1)) (ac : Adjacent (4*c-1)) :
    ∃ j : ℕ, shortcutStep^[j+m] (9*b-1) = shortcutStep^[j] (9*c-1) := by
  have hb := (after m b (9*b-1)).mp (sync_upper b ab)
  rw [lo] at hb
  obtain ⟨j, eq⟩ := sync_trans (show Sync (shortcutStep^[m] (9*b-1)) c from
    let ⟨i,e⟩ := hb; ⟨i,e.symm⟩) (sync_upper c ac)
  exact ⟨j, by simpa only [Function.iterate_add_apply] using eq⟩

private theorem affine_preimage {E : Set ℕ} (zero : ZeroDensity E) (a d : ℕ) (hd : 0 < d) :
    ZeroDensity {q | a+d*q ∈ E} :=
  (zero.affine a d 0 1 hd).subset (fun q hq => ⟨q,hq,by simp⟩)

private theorem tower_failures {a d : ℕ} (bad : ZeroDensity badStarts)
    (ha : 0 < a) (hd : 0 < d) : ZeroDensity {q | ¬ Adjacent (4*(a+d*q)-1)} := by
  have zero := affine_preimage bad (4*a-1) (4*d) (by positivity)
  apply zero.subset
  intro q hq
  change ¬ Adjacent ((4*a-1)+(4*d)*q)
  change ¬ Adjacent (4*(a+d*q)-1) at hq
  rwa [Nat.mul_add, ← Nat.mul_assoc, Nat.sub_add_comm (by omega : 1 ≤ 4*a)] at hq

/-- The upper-contact failures for any positive affine lower contact have
zero density among its cofactors, conditional on adjacent density zero. -/
theorem affine_failures_zeroDensity (bad : ZeroDensity badStarts) {a d e f : ℕ}
    (ha : 0 < a) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (m : ℕ → ℕ)
    (lo : ∀ q, shortcutStep^[m q] (a+d*q) = e+f*q) :
    ZeroDensity {q | ¬ ∃ j : ℕ,
      shortcutStep^[j+m q] (9*(a+d*q)-1) = shortcutStep^[j] (9*(e+f*q)-1)} := by
  apply ((tower_failures bad ha hd).union (tower_failures bad he hf)).subset
  intro q hq
  change ¬ Adjacent (4*(a+d*q)-1) ∨ ¬ Adjacent (4*(e+f*q)-1)
  by_contra! good
  exact hq (aligned_upper (lo q) good.1 good.2)

private theorem shortcut_preimage {E : Set ℕ} (zero : ZeroDensity E) :
    ZeroDensity {n | shortcutStep n ∈ E} := by
  apply ((zero.affine 0 1 0 2 (by decide)).union (zero.affine 2 3 1 2 (by decide))).subset
  intro n hn
  change shortcutStep n ∈ E at hn
  rcases Nat.mod_two_eq_zero_or_one n with ev | od
  · have hs : shortcutStep n = n/2 := by simp [shortcutStep, Nat.even_iff, ev]
    exact Or.inl ⟨n/2, by simpa [hs] using hn, by omega⟩
  · have hs : shortcutStep n = 2+3*(n/2) := by
      simp [shortcutStep, Nat.even_iff, od]
      omega
    exact Or.inr ⟨n/2, by simpa [hs] using hn, by omega⟩

/-- Fixed shortcut iterates pull back zero-density exceptional sets to
zero-density sets, even when their values on a given ray are not affine. -/
theorem iterate_preimage {E : Set ℕ} (zero : ZeroDensity E) (m : ℕ) :
    ZeroDensity {n | shortcutStep^[m] n ∈ E} := by
  induction m with
  | zero => simpa using zero
  | succ m ih =>
      simpa only [Function.iterate_succ_apply, Set.mem_ofPred_eq] using shortcut_preimage ih

/-- On a positive affine source, a fixed lower clock already suffices for
the conditional density conclusion; no affine description of its outputs is needed. -/
theorem fixed_clock_failures_zeroDensity (bad : ZeroDensity badStarts) {a d : ℕ}
    (ha : 0 < a) (hd : 0 < d) (m : ℕ) :
    ZeroDensity {q | ¬ ∃ j : ℕ, shortcutStep^[j+m] (9*(a+d*q)-1) =
      shortcutStep^[j] (9*(shortcutStep^[m] (a+d*q))-1)} := by
  let E : Set ℕ := {x | ¬ Adjacent (4*x-1)}
  have ezero : ZeroDensity E := by
    have zp := (tower_failures bad (a:=1) (d:=1) (by decide) (by decide)).affine 0 1 1 1 (by decide)
    apply (zp.union (TriplingDensity.zeroDensity_singleton 0)).subset
    intro x hx
    change ¬ Adjacent (4*x-1) at hx
    by_cases hp : x = 0
    · exact Or.inr hp
    · refine Or.inl ⟨x-1, ?_, by omega⟩
      change ¬ Adjacent (4*(1+1*(0+1*(x-1)))-1)
      rwa [show 1+1*(0+1*(x-1)) = x by omega]
  have lowerZero := affine_preimage (iterate_preimage ezero m) a d hd
  apply ((tower_failures bad ha hd).union lowerZero).subset
  intro q hq
  change ¬ Adjacent (4*(a+d*q)-1) ∨ ¬ Adjacent (4*(shortcutStep^[m] (a+d*q))-1)
  by_contra! good
  exact hq (aligned_upper rfl good.1 good.2)

/-- On the dyadic cell supplied for each shell by the landed Floor theorem,
the actual Floor helper has upper contact at all but a zero-density set of
cofactors. The rank assumptions needed to use that helper remain separate. -/
theorem floor_shell (bad : ZeroDensity badStarts) (k : ℕ) (hk : 43 ≤ k) :
    ∃ u0 < 2^(k-4), ∃ w0 < 1024,
      let B := fun q : ℕ => 82 + 288*(2^k*(u0+2^(k-4)*(w0+1024*q))-1)
      let C := fun q : ℕ => shortcutStep^[2*k+1] (B q)
      (∀ q, 0 < C q ∧ 2*C q < B q ∧ C q % 9 = 1 ∧
        C q % 2304 = 2098 ∧ C q % 1024 = 818 ∧
        (∃ t' : ℕ, C q = 82+288*(127+288*t') ∧ t' % 3^11 = 95159) ∧
        ThreeRow224Price.Live (C q)) ∧
      (∀ M r3 : ℕ, r3 < 3^M → ∃ q : ℕ,
        (u0+2^(k-4)*(w0+1024*q)) % 3^M = r3) ∧
      ZeroDensity {q | ¬ ∃ j : ℕ, shortcutStep^[j+(2*k+1)] (9*B q-1) =
        shortcutStep^[j] (9*C q-1)} := by
  obtain ⟨u0, hu0, w0, hw0, helper, crt⟩ := Row314FloorTowerTransfer.uniform_floor_lower_helper k hk
  refine ⟨u0,hu0,w0,hw0,helper,crt,?_⟩
  let U := u0+2^(k-4)*w0
  let S : ℕ := 2^k*(2^(k-4)*1024)
  have hu : 0 < U := by
    by_contra h
    have hz : U = 0 := by omega
    have h0 := helper 0
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    change (let B := 82+288*(2^k*U-1); let C := shortcutStep^[2*k+1] B;
      0 < C ∧ 2*C < B ∧ C%9=1 ∧ C%2304=2098 ∧ _) at h0
    rw [hz] at h0
    obtain ⟨_,small,_,address,_⟩ := h0
    simp at small address
    omega
  have hpos : 1 ≤ 2^k*U := Nat.mul_pos (by positivity) hu
  have affine (q : ℕ) :
      82+288*(2^k*(u0+2^(k-4)*(w0+1024*q))-1) = 82+288*(2^k*U-1)+288*S*q := by
    rw [show 2^k*(u0+2^(k-4)*(w0+1024*q)) = 2^k*U+S*q by dsimp [U,S]; ring,
      show 2^k*U+S*q-1 = (2^k*U-1)+S*q by omega]
    ring
  simpa only [affine, Nat.mul_assoc] using
    (fixed_clock_failures_zeroDensity bad (a:=82+288*(2^k*U-1)) (d:=288*S)
      (by omega) (by dsimp [S]; positivity) (2*k+1))

/-- On the produced shell cell, the cofactors where the helper costs less
but the caller is still unpaid have density zero. -/
theorem floor_shell_paid (bad : ZeroDensity badStarts) (W : ℕ → ℕ) (k : ℕ) (hk : 43 ≤ k) :
    ∃ u0 < 2^(k-4), ∃ w0 < 1024,
      let h := fun q : ℕ => 2^k*(u0+2^(k-4)*(w0+1024*q))-1
      let B := fun q : ℕ => Row314CommonRank.parent (h q)
      let C := fun q : ℕ => shortcutStep^[2*k+1] (B q)
      ZeroDensity {q | W (C q) < W (B q) ∧ ¬ Row314CommonRank.Paid W (h q)} := by
  obtain ⟨u0,hu0,w0,hw0,helper,_,zero⟩ := floor_shell bad k hk
  refine ⟨u0,hu0,w0,hw0,zero.subset ?_⟩
  intro q hq contact
  obtain ⟨lo,miss⟩ := hq
  obtain ⟨pos,_,unit,_⟩ := helper q
  obtain ⟨j,upper⟩ := contact
  exact miss (Or.inr (Or.inr (Or.inl ⟨_,pos,unit,lo,⟨2*k+1,0,rfl⟩,⟨j+(2*k+1),j,upper⟩⟩)))

#print axioms affine_failures_zeroDensity
#print axioms fixed_clock_failures_zeroDensity
#print axioms floor_shell
#print axioms floor_shell_paid

end CollatzConjecture.Row314FloorUpperDensity
