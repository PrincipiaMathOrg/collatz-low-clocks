import Collatz.Ledger.HLScopeSpacing
import Collatz.Ledger.HLBlockRestart

/-!
# Packet tests at any reachable restart

The shared 2-adic test is invariant under an arbitrary finite prefix.
Every escaping marked orbit retaining all selected tests has no suffix
in HLScopeSpacing.Code. There is no upper bound on its score.
-/

namespace CollatzConjecture.HLScopeStable

open HLScopeFilter HLScopePadic HLScopeSpacing HLPriority HLRestartPrice
open HLScopeCommon (pos_shift unb_shift score_shift shift)

variable {x e y f P : Seq} {L : List Test} {d s r a b : ℕ}

theorem packet_prefix : Prefix packetTest := by
  rintro e ⟨q,c,h⟩ k
  exact ⟨q,c,field_prefix (div_ne_zero two_ne_zero c.ne) h k⟩

theorem stable_cons (h : Stable L) : Stable (packetTest :: L) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl|m
  · exact packet_prefix
  exact h t m

theorem stable : Stable [packetTest] := stable_cons stable_nil

theorem escape_gain {e x : Seq} (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (c : Code e P d s r) : 2^(r+d) ≤ 3^r := by
  have grow (k : ℕ) : (r+d)*k ≤ date e (r*k) := by
    have inc (i n : ℕ) : date e i+n ≤ date e (i+n) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [← Nat.add_assoc i n 1,date]
        have := hx.pos (i+n)
        omega
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,Nat.mul_succ]
      rcases c.either (r*k) with h|h
      · omega
      have : date e (r*k+s)+(r-s) ≤ date e (r*k+r) := by
        simpa only [Nat.add_assoc,Nat.add_sub_of_le c.lt.le] using inc (r*k+s) (r-s)
      have := c.lt
      omega
  by_contra! bad
  have h : (1:ℝ) < 2^(r+d)/3^r := by
    rw [one_lt_div (by positivity : 0 < (3:ℝ)^r)]
    exact_mod_cast bad
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (shortcutLimitScore (x 0)) h
  rw [div_pow,lt_div_iff₀ (by positivity),← pow_mul,← pow_mul,mul_comm] at hk
  have le : 1 ≤ shortcutLimitScore (x (r*k)) :=
    le_trans (by exact_mod_cast (show 1 ≤ x (r*k) from pos_shift hx _))
      (shortcutLimitScore_ge_start (pos_shift hx _) (unb_shift hx u _))
  rw [score_shift hx u,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul] at le
  exact (not_lt_of_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (grow k)).trans le)) hk

theorem no_kept_code (h : Compared L x e) (m : packetTest ∈ tests L)
    (hy : Marks y f) (u : HasUnboundedOrbit (y 0)) (k : keep (tests L) e f)
    (c : Code f P d s r) : False := by
  have v := c.schedule hy (escape_gain hy u c)
  have b := v.admissible (pos_shift hy 0) u
  have back := (h.compare b.output (b.unbounded u) (k.trans (keep_signed _ v))).1
  obtain ⟨q,t,z⟩ := c.root
  apply c.heavy hy u
  exact k _ m (back _ m ⟨q,t,HLScopeField.entry v c.bounded z⟩)

theorem no_reached_tail (h : Compared L x e) (m : packetTest ∈ tests L)
    (hy : Marks y f) (t : Reach L x e (y 0) a b) (i : ℕ) :
    ¬ Code (fun n => f (i+n)) P d s r :=
  no_kept_code h m (shift hy i) (unb_shift hy t.unb i)
    ((t.seen.of_odd hy).trans (keep_tail _ f i))

theorem discount (h : HLScopeSpacing.Remaining L x e) (st : Stable L) (p k : ℕ) :
    2^date e p*4^date (HLBlockRestart.discount e p) k ≤ 3^p :=
  HLBlockRestart.discount_bound h.prior.prior.first.compared (stable_cons st) p k

#print axioms packet_prefix
#print axioms stable_cons
#print axioms stable
#print axioms escape_gain
#print axioms no_kept_code
#print axioms no_reached_tail
#print axioms discount

end CollatzConjecture.HLScopeStable
